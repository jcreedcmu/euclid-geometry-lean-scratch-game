/**
 * LevelEvaluator — domain layer on top of LeanSessionManager.
 *
 * Owns the Lean preamble, assembles the full source from a "player
 * contribution", and translates LSP positions back to contribution
 * coordinates so callers never see preamble line numbers.
 *
 * Single entry point: `evaluate(contribution)` does the full round trip
 * and returns `{ diagnostics, leafGoals, hypKindMap, complete }`. The
 * trip itself is just two RPC calls — `updateFile` followed by
 * `Lean.Widget.getInteractiveDiagnostics`. There is no manual waiting
 * for processing or diagnostics, no version tracking, no race
 * management: the widget RPC call is request/response and the server
 * holds the response until elaboration is ready, so a single await
 * gives us the full state.
 *
 * `leafGoals` is shaped as a list of (position, goal) pairs. With
 * today's input — `workspaceToLean` emits `skip` for empty bodies —
 * each unsolved leaf in the proof tree produces its own diagnostic and
 * its own LeafGoal entry, automatically.
 */
import type {
  InteractiveGoal,
  InteractiveGoals,
  InteractiveDiagnostic,
  TaggedText,
  SubexprInfo,
  MsgEmbed,
} from '@leanprover/infoview-api';
import { studentFacingGeometryText } from './studentFacing';
import {
  LeanSessionManager,
  type Position,
  type Range,
} from './LeanSessionManager';
import { log, logError } from './log';

const TAG = 'LevelEvaluator';
const DEFAULT_URI = 'file:///blockly/Blockly.lean';
const CALC_FAILURE_PREFIX = "I couldn't prove that ";
const CALC_FAILURE_SUFFIX = ' from the information you gave me.';
const RFL_FAILURE_PREFIX = "The two terms on the two sides of ";
const RFL_FAILURE_SUFFIX = ' don\'t look identical to me.';
const RFL_NON_EQUALITY_START = '__BLOCKLY_RFL_NON_EQUALITY_START__';
const RFL_NON_EQUALITY_END = '__BLOCKLY_RFL_NON_EQUALITY_END__';
const APPLY_MISSING_FACT_MESSAGE = 'Put a named fact in the apply block.';
const APPLY_FAILURE_START = '__BLOCKLY_APPLY_FAILURE_START__';
const APPLY_FAILURE_END = '__BLOCKLY_APPLY_FAILURE_END__';

// In-memory prelude prepended to the player's contribution. The stable
// bits — `import Mathlib`, the per-goal info RPC, etc. — live in the
// on-disk `MathlibDemo.Preamble` module so they compile once into a
// `.olean` and never re-elaborate. Only level-specific definitions
// live here.
export const DEFAULT_PRELUDE = `import MathlibDemo.Preamble

open EuclidGeometry
open EuclidArithmetic
open Lean Meta Elab Tactic

-- Generated proofs include no-op skip anchors (gap markers); without this the
-- unused-tactic linter would flag every one.
set_option linter.unusedTactic false

-- Introductory levels can include a named assumption to teach the context
-- even when the shortest proof does not need it.
set_option linter.unusedVariables false

-- Some presentation-friendly blocks deliberately try symmetric alternatives
-- so their inputs may be supplied in either order. Once the first alternative
-- succeeds, Lean otherwise warns that the fallback was never executed.
set_option linter.unreachableTactic false

attribute [grind .] inv_lt_of_inv_lt₀
attribute [grind =] one_mul
attribute [grind =] Nat.cast_le._simp_1
attribute [grind =] Mathlib.Tactic.Qify.intCast_le._simp_1
attribute [grind =] Mathlib.Tactic.Rify.ratCast_le._simp_1
attribute [grind =] Int.cast_natCast
attribute [grind =] Rat.cast_natCast

elab "calc_failure" : tactic => do
  let target ← (← Lean.Elab.Tactic.getMainGoal).getType
  let goalText ← Lean.Meta.ppExpr target
  throwError m!"${CALC_FAILURE_PREFIX}{goalText}${CALC_FAILURE_SUFFIX}"

elab "rfl_failure" : tactic => do
  let target ← (← Lean.Elab.Tactic.getMainGoal).getType
  if target.isAppOf \`\`Eq then
    let goalText ← Lean.Meta.ppExpr target
    throwError m!"${RFL_FAILURE_PREFIX}{goalText}${RFL_FAILURE_SUFFIX}"
  else
    throwError m!"${RFL_NON_EQUALITY_START}Reflexivity failed; the goal is not an equality.${RFL_NON_EQUALITY_END}"

elab "apply_missing_fact" : tactic => do
  throwError "${APPLY_MISSING_FACT_MESSAGE}"

elab "apply_failure " t:term : tactic => do
  let target ← (← Lean.Elab.Tactic.getMainGoal).getType
  let goalText ← Lean.Meta.ppExpr target
  let factType? ← observing? <| withoutModifyingStateWithInfoAndMessages <| withMainContext do
    let proof ← Term.withoutErrToSorry <| elabTerm t none
    Term.synthesizeSyntheticMVarsNoPostponing
    let factType ← inferType (← instantiateMVars proof)
    return (← ppExpr factType).pretty
  let factText := factType?.getD (t.raw.reprint.getD "that fact")
  throwError m!"${APPLY_FAILURE_START}I wasn't able to apply {factText} to the goal {goalText}.${APPLY_FAILURE_END}"

macro "friendly_apply " t:term : tactic =>
  \`(tactic| first | geometry_apply $t | apply_failure $t)

macro "friendly_rfl" : tactic =>
  \`(tactic| first | rfl | rfl_failure)

macro "conclude" "[" t:term,* "]" : tactic => do
  \`(tactic| first
    | (first | fail $[| (solve | geometry_apply $t:term)]*)
    | (solve | ((try geometry_normalize); first
    | (solve | linarith only [$t,*])
    | iterate 5 (try (first
    | rel [$t,*]
    | (fail_if_no_progress simp [$[$t:term],*])
    | (fail_if_no_progress field_simp [$[$t:term],*])
    | ring_nf | norm_num | norm_cast
    | linarith only [$t,*] | nlinarith only [$t,*]
    | positivity | abel | omega))))
    | calc_failure)

def FunLimAt (f : ℝ → ℝ) (L : ℝ) (c : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ y ≠ c, |y - c| < δ → |f y - L| < ε

def FunCont (f : ℝ → ℝ) : Prop :=
  ∀ x, ∀ ε > 0, ∃ δ > 0, ∀ y, |y - x| < δ → |f y - f x| < ε

def SeqLim (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N, ∀ n > N, |a n - L| < ε

theorem ArchProp {ε : ℝ} (hε : ε > 0) : ∃ N > (0 : ℕ), 1 / (N : ℝ) < ε := by sorry

`;

// ── Public types ─────────────────────────────────────────────────────

/** A drag-and-drop affordance reported by Lean or adapted for the UI.
 * `fix` and `assume` present Lean's `intro` affordance for universal
 * and implication goals respectively; the
 * other kinds match the server's inductive `Affordance` constructors. Variants
 * can carry data — e.g. `choose` carries the binder name of the
 * existential as a suggested default variable. */
export type Affordance =
  | { kind: 'apply' }
  | { kind: 'rewrite' }
  | { kind: 'choose'; suggestedName: string }
  | { kind: 'use' }
  | { kind: 'intro'; suggestedName: string }
  | { kind: 'fix'; suggestedName: string }
  | { kind: 'assume'; suggestedName: string }
  | { kind: 'specialize' };

/** Per-hypothesis info extracted server-side from the Lean `Expr` AST.
 * `affordances` is the list of drag-and-drop affordances the Lean side
 * deems *potentially* applicable; the client intersects it with the
 * level's allowed-affordance set before rendering. */
export interface HypInfo {
  isAssumption: boolean;
  objectKind?: 'Point' | 'Line' | 'Circle';
  affordances: Affordance[];
}

/** Per-goal information from the server. `hyps` is keyed by fvarId,
 * `target.affordances` lists drag affordances for the goal target. */
export interface GoalInfo {
  mvarId: string;
  hyps: Map<string, HypInfo>;
  target: { affordances: Affordance[] };
}

/** mvarId → GoalInfo, for every leaf goal in the current evaluation. */
export type GoalInfoMap = Map<string, GoalInfo>;

export interface GeometryObject {
  id: string;
  name: string;
  kind: 'Point' | 'Line' | 'Circle';
}

export interface GeometryRelation {
  hypId: string;
  hypName: string;
  kind: 'Between' | 'OppSide' | 'SameSide' | 'OnLine' | 'OnCircle' | 'InCircle' | 'CenterCircle' | 'CirclesInter' | 'Distinct' | 'CentersLine' | 'OffLine';
  args: string[];
}

export interface GeometryState {
  objects: GeometryObject[];
  relations: GeometryRelation[];
}

export type GeometryStateMap = Map<string, GeometryState>;

export interface ContributionDiagnostic {
  range: Range; // contribution-relative
  severity?: number;
  message: string;
}

export interface LeafGoal {
  /** Position in the contribution where this goal applies. */
  position: Position;
  /** The interactive goal payload. */
  goal: InteractiveGoal;
}

export interface EvaluationResult {
  diagnostics: ContributionDiagnostic[];
  leafGoals: LeafGoal[];
  /** Names introduced by calc blocks whose justifications failed. Lean may
   * leave these declarations in later goal contexts despite the error. */
  failedCalcNames: string[];
  /** Server-extracted info about each leaf goal (hypothesis kinds and
   * target syntax), keyed by mvarId. */
  goalInfoMap: GoalInfoMap;
  /** SyntheticEuclid4 objects and relations, normalized server-side for diagrams. */
  geometryStateMap: GeometryStateMap;
  /** True iff there are no error diagnostics and no leaf goals. */
  complete: boolean;
}

// ── Internal helpers ────────────────────────────────────────────────

/**
 * Generic plain-text flatten for any TaggedText. Walks text/append/tag
 * uniformly, ignoring tag annotations entirely. Suitable for
 * `CodeWithInfos` (TaggedText<SubexprInfo>), where the embed payload
 * carries no display text and the tag content holds the rendering.
 */
// eslint-disable-next-line @typescript-eslint/no-explicit-any
function flattenAnyTaggedText(tt: any): string {
  if (!tt || typeof tt !== 'object') return '';
  if ('text' in tt)   return tt.text;
  if ('append' in tt) return tt.append.map(flattenAnyTaggedText).join('');
  if ('tag' in tt)    return flattenAnyTaggedText(tt.tag[1]);
  return '';
}

/** Render an InteractiveGoal as a compact plain-text block. */
// eslint-disable-next-line @typescript-eslint/no-explicit-any
function renderGoalAsText(goal: any): string {
  const lines: string[] = [];
  for (const h of goal.hyps ?? []) {
    const names = (h.names ?? []).join(' ');
    const typeStr = flattenAnyTaggedText(h.type);
    lines.push(`${names} : ${typeStr}`);
  }
  const goalPrefix = goal.goalPrefix ?? '⊢ ';
  lines.push(`${goalPrefix}${flattenAnyTaggedText(goal.type)}`);
  return lines.join('\n');
}

/**
 * Flatten an InteractiveDiagnostic message TaggedText to a plain
 * string. Unlike a naive recursive walk, this dispatches on the
 * embed type when it hits a `tag` node — for `expr` and `goal`
 * embeds, the actual display text lives in the *payload*, not in
 * the tag's content (which is typically a placeholder like `{text:""}`).
 */
function flattenInteractiveMessage(tt: TaggedText<MsgEmbed>): string {
  if ('text' in tt) return tt.text;
  if ('append' in tt) return tt.append.map(flattenInteractiveMessage).join('');
  if ('tag' in tt) {
    const [embed, content] = tt.tag;
    if ('expr' in embed) {
      return flattenAnyTaggedText(embed.expr);
    }
    if ('goal' in embed) {
      return renderGoalAsText(embed.goal);
    }
    if ('widget' in embed) {
      return flattenInteractiveMessage(embed.widget.alt);
    }
    if ('trace' in embed) {
      return flattenInteractiveMessage(embed.trace.msg);
    }
    // lazyTrace or anything else: fall back to the tag content.
    return flattenInteractiveMessage(content);
  }
  return '';
}

/**
 * Walk an InteractiveDiagnostic message tree and pull out every embedded
 * InteractiveGoal. Returns goals in document order.
 */
function extractGoalsFromTaggedText(tt: TaggedText<MsgEmbed>): InteractiveGoal[] {
  const goals: InteractiveGoal[] = [];
  function traverse(node: TaggedText<MsgEmbed>) {
    if ('text' in node) return;
    if ('append' in node) {
      node.append.forEach(traverse);
      return;
    }
    if ('tag' in node) {
      const [embed, content] = node.tag;
      if ('goal' in embed) goals.push(embed.goal);
      traverse(content);
    }
  }
  traverse(tt);
  return goals;
}

// ── LevelEvaluator ──────────────────────────────────────────────────

export interface LevelEvaluatorOptions {
  uri?: string;
  prelude?: string;
}

export class LevelEvaluator {
  private session: LeanSessionManager;
  private uri: string;
  private prelude: string;
  private preludeLineCount: number;

  constructor(session: LeanSessionManager, opts: LevelEvaluatorOptions = {}) {
    this.session = session;
    this.uri = opts.uri ?? DEFAULT_URI;
    this.prelude = opts.prelude ?? DEFAULT_PRELUDE;
    // The prelude ends in `\n`, so split('\n').length - 1 is the number
    // of lines it occupies and also the 0-indexed line where the
    // contribution starts.
    this.preludeLineCount = this.prelude.split('\n').length - 1;
  }

  /**
   * Assemble the full Lean source for `contribution`, but with the
   * `import MathlibDemo.Preamble` line replaced by a plain `import
   * Mathlib`. Useful for copying out of the game and pasting into a
   * standalone Lean editor (e.g. live.lean-lang.org), where the
   * `MathlibDemo` lake project doesn't exist but Mathlib is available.
   */
  assembleStandaloneSource(contribution: string): string {
    return (this.prelude + contribution).replace(
      /^import MathlibDemo\.Preamble$/m,
      'import Mathlib',
    );
  }

  /**
   * Run the player's contribution through Lean and return diagnostics +
   * leaf goals in contribution-relative coordinates. A single round
   * trip: updateFile (sends didChange), then getInteractiveDiagnostics
   * via widget RPC (which the server holds until elaboration is ready).
   */
  async evaluate(contribution: string): Promise<EvaluationResult | null> {
    const fullSource = this.prelude + contribution;
    const contributionLines = contribution.split('\n');
    const calcDeclarations: { name: string; start: number; end: number }[] = [];
    for (let start = 0; start < contributionLines.length; start++) {
      const match = contributionLines[start].match(/^\s*have\s+([^\s:]+)\s*:=\s*\(calc\s*$/);
      if (!match) continue;
      let end = start;
      while (end + 1 < contributionLines.length) {
        end++;
        if (/\bconclude\s*\[[^\n]*\]\)\s*$/.test(contributionLines[end])) break;
      }
      calcDeclarations.push({ name: match[1], start, end });
      start = end;
    }

    let interactiveDiagnostics: InteractiveDiagnostic[];
    try {
      await this.session.updateFile(this.uri, fullSource);
      // Lean's widget RPCs return data for the most recently elaborated
      // snapshot, NOT for the latest didChange — so we must wait for
      // processing to catch up before asking for diagnostics, or we'd
      // get stale results from the previous edit.
      await this.session.waitForProcessing(this.uri);
      log(TAG, 'Calling getInteractiveDiagnostics...');
      interactiveDiagnostics = await this.session.widgetRpcCall<InteractiveDiagnostic[]>(
        this.uri,
        'Lean.Widget.getInteractiveDiagnostics',
        { textDocument: { uri: this.uri } },
      );
    } catch (err) {
      logError(TAG, 'evaluate failed:', err);
      return null;
    }

    // Derive both plain diagnostics and leaf goals from the same single
    // server response — they are two views of the same data.
    const diagnostics: ContributionDiagnostic[] = [];
    const leafGoals: LeafGoal[] = [];
    const failedCalcNames = new Set<string>();
    for (const diag of interactiveDiagnostics) {
      // Skip anything entirely inside the preamble.
      if (diag.range.end.line < this.preludeLineCount) continue;

      // Suppress the Lean linter's "merge intros" suggestion
      // (severity 2 = Warning, message starts with "Try this: intro").
      // The diagnostic has no `code` or `tags` so we match by message.
      if (diag.severity === 2) {
        const flat = flattenInteractiveMessage(diag.message);
        if (/^Try this: intro/.test(flat)) continue;
      }

      const message = flattenInteractiveMessage(diag.message);
      const calcFailureStart = message.indexOf(CALC_FAILURE_PREFIX);
      const calcFailureEnd = message.indexOf(CALC_FAILURE_SUFFIX, calcFailureStart);
      const isCalcFailure = calcFailureStart >= 0 && calcFailureEnd >= 0;
      const rflFailureStart = message.indexOf(RFL_FAILURE_PREFIX);
      const rflFailureEnd = message.indexOf(RFL_FAILURE_SUFFIX, rflFailureStart);
      const isRflFailure = rflFailureStart >= 0 && rflFailureEnd >= 0;
      const rflNonEqualityStart = message.indexOf(RFL_NON_EQUALITY_START);
      const rflNonEqualityEnd = message.indexOf(RFL_NON_EQUALITY_END, rflNonEqualityStart);
      const isRflNonEquality = rflNonEqualityStart >= 0 && rflNonEqualityEnd >= 0;
      const isMissingApplyFact = message.includes(APPLY_MISSING_FACT_MESSAGE);
      const applyFailureStart = message.indexOf(APPLY_FAILURE_START);
      const applyFailureEnd = message.indexOf(APPLY_FAILURE_END, applyFailureStart);
      const isApplyFailure = applyFailureStart >= 0 && applyFailureEnd >= 0;
      const unknownIdentifier = message.match(/Unknown identifier\s+[`'‘]([^`'’]+)[`'’]/i)?.[1];
      const line = diag.range.start.line - this.preludeLineCount;
      const isCalcLine = calcDeclarations.some(d => d.start < line && line <= d.end);
      const isCalcSyntaxError = isCalcLine && /unexpected token/i.test(message);
      if (isCalcFailure) {
        const declaration = calcDeclarations.find(d => d.start <= line && line <= d.end);
        if (declaration) failedCalcNames.add(declaration.name);
      }
      diagnostics.push({
        range: this.translateRangeToContribution(diag.range),
        severity: diag.severity,
        message: isCalcFailure
          ? message.slice(calcFailureStart, calcFailureEnd + CALC_FAILURE_SUFFIX.length)
          : isRflFailure
          ? message.slice(rflFailureStart, rflFailureEnd + RFL_FAILURE_SUFFIX.length)
          : isRflNonEquality
          ? message.slice(rflNonEqualityStart + RFL_NON_EQUALITY_START.length, rflNonEqualityEnd)
          : isMissingApplyFact
          ? APPLY_MISSING_FACT_MESSAGE
          : isApplyFailure
          ? message.slice(applyFailureStart + APPLY_FAILURE_START.length, applyFailureEnd)
          : unknownIdentifier
          ? `I don't know what \`${unknownIdentifier}\` means here.`
          : isCalcSyntaxError
          ? "I don't understand this calc line yet. Check what you've entered."
          : studentFacingGeometryText(message),
      });

      // A failed calc justification is an error on that line, not a new
      // proof obligation for the player to solve elsewhere.
      const goals = isCalcFailure
        ? [] : extractGoalsFromTaggedText(diag.message);
      const position = this.translatePositionToContribution(diag.range.start);
      for (const goal of goals) {
        leafGoals.push({ position, goal });
      }
    }
    log(TAG, `Got ${diagnostics.length} diagnostic(s), ${leafGoals.length} leaf goal(s)`);

    // Extract per-goal server-side info (hypothesis kinds + target
    // syntax) via the in-memory-prelude `getGoalInfo` RPC. Position
    // must be after the prelude so the method is registered.
    const goalInfoMap: GoalInfoMap = new Map();
    const geometryStateMap: GeometryStateMap = new Map();
    for (const { goal } of leafGoals) {
      const info = await this.goalInfoForGoal(goal);
      if (info) goalInfoMap.set(info.mvarId, info);
      const geometry = await this.geometryStateForGoal(goal);
      if (geometry) geometryStateMap.set(goal.mvarId, geometry);
    }

    // `complete` must account for errors ANYWHERE in the file, not just
    // in the contribution. If the preamble fails to elaborate, its
    // errors are filtered out by the preludeLineCount check above — but
    // swallowing them would spuriously mark the proof as complete
    // (no filtered diagnostics, no leaf goals). Guard against that by
    // scanning the raw diagnostics too.
    const hasErrors = interactiveDiagnostics.some((d) => d.severity === 1);
    const complete = !hasErrors && leafGoals.length === 0;
    if (hasErrors && diagnostics.length === 0) {
      logError(TAG, 'errors present but all inside preamble — ' +
        'preamble likely broken; surfacing first error to the user.');
      const firstErr = interactiveDiagnostics.find(d => d.severity === 1)!;
      diagnostics.push({
        range: { start: { line: 0, character: 0 }, end: { line: 0, character: 0 } },
        severity: 1,
        message: `Preamble elaboration error (rebuild MathlibDemo?): ${
          studentFacingGeometryText(flattenInteractiveMessage(firstErr.message))}`,
      });
    }

    return { diagnostics, leafGoals, failedCalcNames: [...failedCalcNames],
      goalInfoMap, geometryStateMap, complete };
  }

  /**
   * Interactive goals at a contribution-relative position. The line is offset
   * by the prelude to form a document position, then queried via the server's
   * position-goal RPC. Returns null when there are no goals there.
   */
  async goalsAtContributionPosition(pos: Position): Promise<InteractiveGoals | null> {
    const docPos: Position = {
      line: pos.line + this.preludeLineCount,
      character: pos.character,
    };
    return this.session.getGoalsAtPosition(this.uri, docPos);
  }

  /**
   * Per-goal server-side info (hypothesis kinds + target/hyp affordances) via
   * the in-memory-prelude `getGoalInfo` RPC. The call position must be after
   * the prelude so the method is registered. Conv navigation targets are a
   * separate (heavier) RPC — see {@link convTargetsForGoal} — fetched only when
   * a goal is actually rendered as the draggable conv view.
   * Used both for leaf goals at evaluation time and for a goal queried at an
   * arbitrary (e.g. conv-mode pill) position. Returns null on missing context
   * or RPC failure.
   */
  async goalInfoForGoal(goal: InteractiveGoal): Promise<GoalInfo | null> {
    if (!goal.ctx || !goal.mvarId) return null;

    try {
      const callPos: Position = { line: this.preludeLineCount, character: 0 };
      const result = await this.session.widgetRpcCall<GoalInfoResult>(
        this.uri,
        'getGoalInfo',
        { ctx: goal.ctx, mvarId: goal.mvarId },
        callPos,
      );
      const hyps = new Map<string, HypInfo>();
      for (const h of result.hyps) {
        hyps.set(h.fvarId, {
          isAssumption: h.isAssumption,
          objectKind: h.objectKind ?? undefined,
          affordances: h.affordances,
        });
      }
      return {
        mvarId: result.mvarId,
        hyps,
        target: { affordances: result.target.affordances },
      };
    } catch (err) {
      logError(TAG, 'getGoalInfo failed:', err);
      return null;
    }
  }

  /** Normalized SyntheticEuclid4 context used by the Penrose diagram panel. */
  async geometryStateForGoal(goal: InteractiveGoal): Promise<GeometryState | null> {
    if (!goal.ctx || !goal.mvarId) return null;
    try {
      const callPos: Position = { line: this.preludeLineCount, character: 0 };
      return await this.session.widgetRpcCall<GeometryState>(
        this.uri,
        'getEuclideanState',
        { ctx: goal.ctx, mvarId: goal.mvarId },
        callPos,
      );
    } catch (err) {
      logError(TAG, 'getEuclideanState failed:', err);
      return null;
    }
  }

  /**
   * The `conv` navigation args (`enter` paths), keyed by subexprPos, for the
   * goal-target subexpressions of a single goal. Used both for leaf goals at
   * evaluation time and for a goal queried at an arbitrary (e.g. conv-mode)
   * position. Returns an empty map on missing context or RPC failure.
   */
  async convTargetsForGoal(goal: InteractiveGoal): Promise<Map<string, string[]>> {
    const convTargets = new Map<string, string[]>();
    if (!goal.ctx || !goal.mvarId) return convTargets;
    try {
      const positions = collectSubexprPositions(goal.type);
      if (positions.length > 0) {
        const callPos: Position = { line: this.preludeLineCount, character: 0 };
        const conv = await this.session.widgetRpcCall<ConvTargetsResult>(
          this.uri,
          'getConvTargets',
          { ctx: goal.ctx, mvarId: goal.mvarId, positions },
          callPos,
        );
        for (const t of conv.targets) convTargets.set(t.pos, t.enter);
      }
    } catch (err) {
      logError(TAG, 'getConvTargets failed:', err);
    }
    return convTargets;
  }

  // ── Coordinate translation ──────────────────────────────────────

  private translatePositionToContribution(p: Position): Position {
    return {
      line: Math.max(0, p.line - this.preludeLineCount),
      character: p.character,
    };
  }

  private translateRangeToContribution(r: Range): Range {
    return {
      start: this.translatePositionToContribution(r.start),
      end: this.translatePositionToContribution(r.end),
    };
  }
}

// ── HypKinds RPC payload type (internal to this module) ────────────

interface GoalInfoResult {
  mvarId: string;
  hyps: Array<{
    fvarId: string;
    isAssumption: boolean;
    objectKind: 'Point' | 'Line' | 'Circle' | null;
    affordances: Affordance[];
  }>;
  target: { affordances: Affordance[] };
}

// ── ConvTargets RPC payload type (internal to this module) ─────────

interface ConvTargetsResult {
  mvarId: string;
  targets: Array<{ pos: string; enter: string[] }>;
}

/** Collect every tagged subexpression position (`subexprPos`) in a
 * `CodeWithInfos`, in document order. These are exactly the positions the
 * `getConvTargets` RPC evaluates. */
function collectSubexprPositions(fmt: TaggedText<SubexprInfo>): string[] {
  const out: string[] = [];
  const walk = (tt: TaggedText<SubexprInfo>): void => {
    if ('append' in tt) {
      for (const child of tt.append) walk(child);
    } else if ('tag' in tt) {
      const pos = tt.tag[0].subexprPos;
      if (typeof pos === 'string') out.push(pos);
      walk(tt.tag[1]);
    }
  };
  walk(fmt);
  return out;
}
