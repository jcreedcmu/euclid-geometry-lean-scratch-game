import { useCallback, useEffect, useLayoutEffect, useMemo, useRef, useState } from 'react'
import * as React from 'react'

// Local imports
import { Blockly, BlocklyHandle, BlocklyState } from './Blockly.tsx';
import type { WorkspaceToLeanResult, SourceInfo, SerializedWorkspace } from './workspaceToLean';
import { workspaceToLean } from './workspaceToLean';
import { Goals } from './infoview';
import { log } from './log';
import './infoview/infoview.css';
import type { InteractiveGoals } from '@leanprover/infoview-api';
import { leanSession } from './LeanSession';
import { LevelEvaluator, type EvaluationResult } from './LevelEvaluator';
import { resolveProofStatuses, isGoalStateDiagnostic, locateDiagnostic, pillForPosition, failedTacticBlocks } from './proofStatusResolve';
import type { Pill } from './proofStatusResolve';
import type { ContributionDiagnostic, GoalInfo, GeometryState } from './LevelEvaluator';
import { resolveMarkerLocation, type MarkerLocation } from './markerResolve';

// A unified goal selection: either one of the unsolved-goal leaves (a
// "Main Goal"/"Goal N" tab) or a pill with no corresponding leaf (inspecting a
// position in an already-correct part of the proof). Tab- and pill-selection
// are two views of this single state.
type GoalSelection =
  | { kind: 'leaf'; index: number }
  | { kind: 'pill'; blockId: string; target: string };
import ReactMarkdown from 'react-markdown';
import { Tutorial } from './Tutorial';
import remarkGfm from 'remark-gfm';
import remarkMath from 'remark-math';
import rehypeKatex from 'rehype-katex';
import 'katex/dist/katex.min.css';
import { gameData, parseHash, navToHash, getAllowedBlocks, getAllowedAffordances, makeLevelState, getSolution, formatDisplay } from './gameData';
import type { NavigationState, LevelDefinition } from './gameData';
import { Modal } from './Modal';
import { useLevelTutorial } from './useLevelTutorial';
import { WorldOverview3D } from './WorldOverview3D';
import { GeometryDiagram } from './geometry/GeometryDiagram';

// CSS
import './css/App.css'


/** Build a workspace showing a solution's proof inside the level's canonical
 * lemma block. Takes the pristine outer block from {@link makeLevelState}
 * (correct name, label, declaration, and position) and grafts in only the
 * solution's proof-body inputs, so revealing a solution never disturbs the
 * theorem block itself. */
function graftSolutionBody(level: LevelDefinition, solution: BlocklyState): BlocklyState {
  const base = makeLevelState(level) as SerializedWorkspace;
  const baseRoot = base.blocks?.blocks?.[0];
  const solutionRoot = (solution as SerializedWorkspace).blocks?.blocks?.[0];
  if (baseRoot && solutionRoot?.inputs) {
    baseRoot.inputs = solutionRoot.inputs;
  }
  return base as BlocklyState;
}

function App() {
  // The single source of truth for "what does Lean say about the current proof".
  // null = not yet evaluated; otherwise the latest non-stale evaluation result.
  const [evaluation, setEvaluation] = useState<EvaluationResult | null>(null);
  // True while an evaluation is in flight (used to render the "Checking..." state).
  const [evaluating, setEvaluating] = useState(false);
  // True once the initial Lean round-trip has completed for the current level.
  const [leanReady, setLeanReady] = useState(false);
  // Whether the introduction-commentary popup is visible.
  const [showIntro, setShowIntro] = useState(false);
  // Track which levels have been visited so we can auto-show intro on first visit.
  const visitedLevelsRef = useRef<Set<string>>(new Set());
  // Transient feedback for clipboard and solution-authoring actions.
  const [toastMessage, setToastMessage] = useState<string | null>(null);
  const toastTimerRef = useRef<ReturnType<typeof setTimeout> | null>(null);
  // Debug toggle: when on, per-level permission gating is bypassed so every
  // tactic and affordance is available. This only neutralizes the permissions
  // input; downstream gating (e.g. conv-mode's rewrite-only restriction) still
  // applies. Persisted so it survives reloads.
  // Master switch for debugging-only behavior: bypasses per-level permission
  // gating so every tactic and affordance is available. Hidden from ordinary
  // users; toggled with Ctrl+Shift+D.
  const [debugMode, setDebugMode] = useState<boolean>(false);
  // A display-only debugging switch. Lean's goal diagnostics remain available
  // internally for proof status, goal tabs, and completion even when hidden.
  const [showUnsolvedGoalErrors, setShowUnsolvedGoalErrors] = useState<boolean>(
    () => localStorage.getItem('debugShowUnsolvedGoalErrors') === '1',
  );

  useEffect(() => {
    localStorage.setItem('debugShowUnsolvedGoalErrors', showUnsolvedGoalErrors ? '1' : '0');
  }, [showUnsolvedGoalErrors]);

  // The unified goal selection (null until the first evaluation). `pillGoals`
  // holds the goal queried for a 'pill' selection; `leafPills[i]` is the status
  // pill governing leaf goal i (so a tab selection highlights the right pill and
  // vice-versa). `markerSeqRef` drops stale async pill-goal queries.
  const [selection, setSelection] = useState<GoalSelection | null>(null);
  const [pillGoals, setPillGoals] = useState<InteractiveGoals | null>(null);
  // True while a pill's goal query is in flight: keep showing the previous goal
  // dimmed instead of blanking the panel.
  const [pillPending, setPillPending] = useState(false);
  // Conv `enter` targets for the displayed goal, set only when the selected
  // pill is on a conv block. Defined (even if empty) ⇒ render the draggable
  // subexpression view in place of the goal text; undefined ⇒ normal text.
  const [pillConvTargets, setPillConvTargets] = useState<Map<string, string[]> | undefined>(undefined);
  // Per-goal info (hypothesis kinds + affordances) for the queried pill goal,
  // fetched alongside it so pill/conv goals split hyps into OBJECTS/HYPOTHESES
  // just like leaf goals. Leaf goals read from `evaluation.goalInfoMap` instead.
  const [pillGoalInfo, setPillGoalInfo] = useState<GoalInfo | undefined>(undefined);
  const [pillGeometry, setPillGeometry] = useState<GeometryState | undefined>(undefined);
  const [completedGeometry, setCompletedGeometry] = useState<GeometryState | undefined>(undefined);
  const [leafPills, setLeafPills] = useState<(Pill | null)[]>([]);
  const markerSeqRef = useRef(0);
  // Mirror the current selection/mapping so runEvaluation (empty deps) can read
  // the latest values to preserve the selection across edits.
  const selectionRef = useRef(selection);
  selectionRef.current = selection;
  const leafPillsRef = useRef(leafPills);
  leafPillsRef.current = leafPills;

  const blocklyRef = useRef<BlocklyHandle>(null);
  const [goalsPanelWidth, setGoalsPanelWidth] = useState(430);
  // Resize whole layout on goals panel resize
  useLayoutEffect(() => {
    window.dispatchEvent(new Event('resize'));
  }, [goalsPanelWidth]);
  const [nav, setNav] = useState<NavigationState>(() => parseHash(location.hash));
  const navRef = useRef(nav);
  navRef.current = nav;
  const [levelStates, setLevelStates] = useState<Record<string, BlocklyState[]>>(
    () => Object.fromEntries(
      gameData.worlds.map(w => [w.id, w.levels.map(l => makeLevelState(l))])
    )
  );
  // Newly stored solutions are immediately available to "Show Solution" even
  // before Vite notices the changed JSON file and reloads its glob import.
  const [solutionOverrides, setSolutionOverrides] = useState<Record<string, BlocklyState>>({});

  // The evaluator is constructed lazily once the Lean session is ready.
  const evaluatorRef = useRef<LevelEvaluator | null>(null);

  // Cancel-in-flight: each evaluate() call gets a sequence number.
  // When it resolves, we drop the result if a newer call has been issued.
  const evalSeqRef = useRef(0);

  // Source info from the most recent workspace-to-Lean conversion.
  // Used to map evaluation diagnostics back to individual blocks.
  const latestSourceInfoRef = useRef<SourceInfo[]>([]);

  // Run an evaluation, guarding against stale completions.
  // sourceInfo is captured per-call so that the per-block status update
  // uses the source info that matches the contribution being evaluated.
  const runEvaluation = useCallback(async (
    contribution: string,
    sourceInfo: SourceInfo[],
  ) => {
    const evaluator = evaluatorRef.current;
    if (!evaluator) return;

    const seq = ++evalSeqRef.current;
    setEvaluating(true);
    blocklyRef.current?.clearProofStatuses();
    blocklyRef.current?.setTacticFailures([]);

    let result: EvaluationResult | null = null;
    let finishedScene: GeometryState | undefined;
    try {
      result = await evaluator.evaluate(contribution);
      if (result?.complete) {
        // The final successful tactic has a context even though there are no
        // remaining goals. Query it to keep the completed construction visible.
        const positions = [...sourceInfo].reverse().filter(s => !s.id.includes('::'));
        for (const s of positions) {
          const goals = await evaluator.goalsAtContributionPosition({ line: s.startLineCol[0], character: s.startLineCol[1] });
          const goal = goals?.goals[0];
          if (goal) {
            finishedScene = await evaluator.geometryStateForGoal(goal) ?? undefined;
            if (finishedScene) break;
          }
        }
      }
    } catch (err) {
      console.error('[App] evaluate threw:', err);
    }

    // Drop the result if a newer evaluation has been kicked off.
    if (seq !== evalSeqRef.current) {
      log('App', `Dropping stale evaluation result (seq ${seq} < ${evalSeqRef.current})`);
      return;
    }

    setEvaluating(false);
    setEvaluation(result);
    setCompletedGeometry(finishedScene);
    const workspaceForFailures = blocklyRef.current?.saveWorkspace();
    if (result && workspaceForFailures && blocklyRef.current) {
      const { blockRanges } = workspaceToLean(workspaceForFailures);
      blocklyRef.current.setTacticFailures(failedTacticBlocks(
        blockRanges, result.diagnostics, blockId => !!blocklyRef.current?.isTacticBlock(blockId),
      ));
    }

    // The pill the user had selected, by stable (blockId, target) identity, so
    // we can keep it selected across edits rather than snapping to the main goal.
    const sel = selectionRef.current;
    const prevKey: Pill | null =
      sel?.kind === 'pill' ? { blockId: sel.blockId, target: sel.target }
        : sel?.kind === 'leaf' ? (leafPillsRef.current[sel.index] ?? null)
          : null;

    // Recompute per-pill proof statuses and the leaf-goal → pill mapping.
    markerSeqRef.current++;
    setPillPending(false);
    const workspace = blocklyRef.current?.saveWorkspace() ?? null;
    let newLeafPills: (Pill | null)[] = [];
    let newPillStatuses: ReturnType<typeof resolveProofStatuses>['statuses'] = [];
    if (result && sourceInfo.length > 0 && workspace && blocklyRef.current) {
      const pills = blocklyRef.current.getProofStatusPills();
      const { statuses, unmatched } = resolveProofStatuses(
        workspace, sourceInfo, pills, result.diagnostics,
      );
      newPillStatuses = statuses;
      blocklyRef.current.updateProofStatuses(statuses);
      newLeafPills = result.leafGoals.map(
        lg => pillForPosition(workspace, sourceInfo, pills, lg.position),
      );

      // Debug: surface where goal-state diagnostics landed vs. how they were
      // attributed, so we can confirm the gap-anchor model empirically.
      const goalDiags = result.diagnostics.filter(isGoalStateDiagnostic);
      console.log('[proof-status] goal diags:', goalDiags.map(d => ({
        start: d.range.start, end: d.range.end, msg: d.message.slice(0, 48),
      })));
      console.log('[proof-status] statuses:', statuses);
      if (unmatched.length) {
        console.warn('[proof-status] unmatched goal diags:', unmatched.map(d => d.range.start));
      }
    }
    setLeafPills(newLeafPills);

    // Restore the selection by pill identity. If a selected leaf was genuinely
    // solved, advance to the current main goal. If it disappeared only because
    // elaboration failed inside its subproof, keep inspecting that subproof.
    // An explicitly selected pill is also preserved.
    const restoredLeaf = prevKey
      ? newLeafPills.findIndex(p => p?.blockId === prevKey.blockId && p?.target === prevKey.target)
      : -1;
    const prevStatus = prevKey
      ? newPillStatuses.find(
          s => s.blockId === prevKey.blockId && s.target === prevKey.target,
        )?.status
      : undefined;
    const preserveBarePosition =
      sel?.kind === 'pill' ||
      (sel?.kind === 'leaf' && prevStatus !== 'complete');
    const restoredLoc = (preserveBarePosition && prevKey && restoredLeaf < 0 && workspace)
      ? resolveMarkerLocation(workspace, sourceInfo, prevKey.blockId, prevKey.target)
      : undefined;
    if (restoredLeaf >= 0) {
      setSelection({ kind: 'leaf', index: restoredLeaf });
      setPillGoals(null);
      setPillConvTargets(undefined);
      setPillGoalInfo(undefined);
      blocklyRef.current?.setSelectedMarker(prevKey);
    } else if (prevKey && restoredLoc) {
      const isConv = blocklyRef.current?.getBlockType(prevKey.blockId) === 'tactic_conv';
      setSelection({ kind: 'pill', blockId: prevKey.blockId, target: prevKey.target });
      blocklyRef.current?.setSelectedMarker(prevKey);
      queryPillGoalAt(restoredLoc, isConv);
    } else {
      const hasLeaves = newLeafPills.length > 0;
      setSelection(hasLeaves ? { kind: 'leaf', index: 0 } : null);
      setPillGoals(null);
      setPillConvTargets(undefined);
      setPillGoalInfo(undefined);
      blocklyRef.current?.setSelectedMarker(hasLeaves ? (newLeafPills[0] ?? null) : null);
    }
  }, []);

  // Pending code to evaluate once the Lean session becomes ready.
  const pendingEvalRef = useRef<{ leanCode: string; sourceInfo: SourceInfo[] } | null>(null);

  // Send the initial code for a level and wait for the full round-trip.
  const sendInitialCode = useCallback(async (worldId: string, levelIndex: number) => {
    const initialState = levelStatesRef.current[worldId][levelIndex];
    const { leanCode, sourceInfo } = workspaceToLean(initialState);
    latestSourceInfoRef.current = sourceInfo;
    // If user has already edited blocks, use their latest code instead.
    const pending = pendingEvalRef.current;
    if (pending) {
      pendingEvalRef.current = null;
      await runEvaluation(pending.leanCode, pending.sourceInfo);
    } else {
      await runEvaluation(leanCode, sourceInfo);
    }
    log('App', 'Initial Lean round-trip complete');
    setLeanReady(true);
  }, [runEvaluation]);

  // Wire up the evaluator once the session is ready, and kick off the
  // initial round-trip (or warm up Mathlib if we're on the world overview).
  useEffect(() => {
    leanSession.whenReady().then(async (manager) => {
      if (!evaluatorRef.current) {
        evaluatorRef.current = new LevelEvaluator(manager);
      }
      const currentNav = navRef.current;
      if (currentNav.kind === 'playing') {
        log('App', 'Session ready, sending initial level code...');
        await sendInitialCode(currentNav.worldId, currentNav.levelIndex);
      } else {
        // Warm up: run an empty contribution so Mathlib starts importing.
        log('App', 'Session ready (world overview), warming up with empty contribution...');
        await evaluatorRef.current.evaluate('');
        log('App', 'Warm-up complete');
      }
    });
  }, [sendInitialCode]);

  const levelStatesRef = useRef(levelStates);
  levelStatesRef.current = levelStates;

  // Handle hash changes (browser back/forward, link navigation, programmatic)
  useEffect(() => {
    function onHashChange() {
      const newNav = parseHash(location.hash);
      const oldNav = navRef.current;

      // No-op if unchanged
      if (oldNav.kind === newNav.kind
        && (newNav.kind === 'worldOverview'
          || (oldNav.kind === 'playing' && newNav.kind === 'playing'
            && oldNav.worldId === newNav.worldId
            && oldNav.levelIndex === newNav.levelIndex))) return;

      // Save workspace if leaving a playing state
      if (oldNav.kind === 'playing') {
        const ws = blocklyRef.current?.saveWorkspace();
        if (ws) {
          const { worldId, levelIndex } = oldNav;
          setLevelStates(prev => {
            const states = [...prev[worldId]];
            states[levelIndex] = ws;
            return { ...prev, [worldId]: states };
          });
        }
      }

      // Load workspace if Blockly is already mounted (playing → playing)
      if (newNav.kind === 'playing' && oldNav.kind === 'playing') {
        blocklyRef.current?.loadWorkspace(
          levelStatesRef.current[newNav.worldId][newNav.levelIndex]
        );
      }

      // Clear stale evaluation state so the old level's goals/diagnostics
      // don't flash with the new level's permissions.
      setEvaluation(null);
      setEvaluating(false);

      setNav(newNav);
    }

    window.addEventListener('hashchange', onHashChange);
    return () => window.removeEventListener('hashchange', onHashChange);
  }, []);

  // Ctrl+Shift+D toggles debugging mode, which reveals debug-only affordances.
  // Off on every load; invisible until the combo is pressed.
  useEffect(() => {
    const onKeyDown = (e: KeyboardEvent) => {
      if (e.ctrlKey && e.shiftKey && (e.key === 'D' || e.key === 'd')) {
        e.preventDefault();
        setDebugMode((v) => !v);
      }
    };
    window.addEventListener('keydown', onKeyDown);
    return () => window.removeEventListener('keydown', onKeyDown);
  }, []);

  // Auto-show introduction on first visit to a level — unless the user
  // has opted out via the `noAutoInfo` localStorage flag (set it in
  // devtools to suppress the modal; the info button is still available).
  useEffect(() => {
    if (nav.kind !== 'playing') return;
    const key = `${nav.worldId}:${nav.levelIndex}`;
    if (visitedLevelsRef.current.has(key)) return;
    visitedLevelsRef.current.add(key);
    if (localStorage.getItem('noAutoInfo')) return;
    const world = gameData.worlds.find(w => w.id === nav.worldId);
    const level = world?.levels[nav.levelIndex];
    if (tutorial.hasSteps) return;
    if (level?.introduction) {
      setShowIntro(true);
    }
  }, [nav]);

  function enterLevel(worldId: string, levelIndex: number) {
    location.hash = navToHash({ kind: 'playing', worldId, levelIndex });

    // If the session is already ready (warmed up from world overview),
    // start checking the level's code immediately.
    if (evaluatorRef.current && !leanReady) {
      sendInitialCode(worldId, levelIndex);
    }
  }

  function goBack() {
    location.hash = navToHash({ kind: 'worldOverview' });
  }

  function resetCurrentLevel() {
    if (nav.kind !== 'playing') return;
    const { worldId, levelIndex } = nav;
    const world = gameData.worlds.find(w => w.id === worldId);
    if (!world) return;
    const initialState = makeLevelState(world.levels[levelIndex]);
    blocklyRef.current?.loadWorkspace(initialState);
    blocklyRef.current?.setTheoremDisplays(new Map([
      [world.levels[levelIndex].theoremName, formatDisplay(world.levels[levelIndex]) ?? null],
    ]));
    tutorial.resetWorkspace(initialState);
    setLevelStates(prev => {
      const worldStates = [...prev[worldId]];
      worldStates[levelIndex] = initialState;
      return { ...prev, [worldId]: worldStates };
    });
  }

  /** Load the authored block solution into the workspace (debug affordance).
   *
   * Solution files store a full workspace, but their outer lemma block was
   * saved without the display label (`THEOREM_BLOCK_LABEL`) or position, so
   * loading one wholesale would blank the theorem name and jump the block to
   * the origin. Instead we keep the level's canonical lemma block and graft in
   * only the solution's proof body. */
  function showSolution() {
    if (nav.kind !== 'playing') return;
    const { worldId, levelIndex } = nav;
    const world = gameData.worlds.find(w => w.id === worldId);
    const level = world?.levels[levelIndex];
    if (!level || level.levelNumber == null) return;
    const key = `${worldId}__${level.levelNumber}`;
    const solution = solutionOverrides[key] ?? getSolution(worldId, level.levelNumber);
    if (!solution) return;
    const solutionState = graftSolutionBody(level, solution);
    blocklyRef.current?.loadWorkspace(solutionState);
    blocklyRef.current?.setTheoremDisplays(new Map([
      [level.theoremName, formatDisplay(level) ?? null],
    ]));
    tutorial.resetWorkspace(solutionState);
    setLevelStates(prev => {
      const worldStates = [...prev[worldId]];
      worldStates[levelIndex] = solutionState;
      return { ...prev, [worldId]: worldStates };
    });
  }

  function showToast(message: string) {
    if (toastTimerRef.current) clearTimeout(toastTimerRef.current);
    setToastMessage(message);
    toastTimerRef.current = setTimeout(() => {
      setToastMessage(null);
      toastTimerRef.current = null;
    }, 1800);
  }

  async function storeSolution() {
    if (nav.kind !== 'playing') return;
    const level = gameData.worlds.find(w => w.id === nav.worldId)?.levels[nav.levelIndex];
    const workspace = blocklyRef.current?.saveWorkspace();
    if (!level || level.levelNumber == null || !workspace) return;

    if (solutionAvailable && !window.confirm(
      `Overwrite the stored solution for “${level.name}” with the current blocks?`
    )) return;

    try {
      const response = await fetch(`/api/solutions/${encodeURIComponent(nav.worldId)}/${level.levelNumber}`, {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify(workspace),
      });
      if (!response.ok) {
        const body = await response.json().catch(() => ({})) as { error?: string };
        throw new Error(body.error ?? `HTTP ${response.status}`);
      }
      setSolutionOverrides(previous => ({
        ...previous,
        [`${nav.worldId}__${level.levelNumber}`]: workspace,
      }));
      showToast('Solution stored!');
    } catch (error) {
      console.error('[App] storing solution failed:', error);
      showToast('Could not store solution');
    }
  }

  async function copyStandaloneSource() {
    const ws = blocklyRef.current?.saveWorkspace();
    if (!ws || !evaluatorRef.current) return;
    const { leanCode } = workspaceToLean(ws);
    const fullSource = evaluatorRef.current.assembleStandaloneSource(leanCode);
    try {
      await navigator.clipboard.writeText(fullSource);
      showToast('Copied!');
    } catch (err) {
      console.error('[App] clipboard write failed:', err);
    }
  }

  // Clicking a diagnostic flashes where it came from: the status pill it's
  // attributed to, or (fallback) the narrowest block containing its position.
  function onDiagnosticClick(d: ContributionDiagnostic) {
    const workspace = blocklyRef.current?.saveWorkspace();
    if (!workspace || !blocklyRef.current) return;
    const { sourceInfo, blockRanges } = workspaceToLean(workspace);
    const pills = blocklyRef.current.getProofStatusPills();
    const source = locateDiagnostic(workspace, sourceInfo, blockRanges, pills, d);
    if (source) blocklyRef.current.flashDiagnosticSource(source);
  }

  // The goal currently shown in the panel, as a self-consistent bundle (goal +
  // hyp-kind info + conv targets). Used to hold the current goal in place,
  // fully rendered, while a newly-selected pill's goal is fetched — so the panel
  // never shows a half-rendered intermediate state.
  type ContentView = {
    goals: InteractiveGoals | null;
    info: GoalInfo | undefined;
    conv: Map<string, string[]> | undefined;
  };
  function currentContentView(): ContentView {
    if (selection?.kind === 'leaf' && evaluation) {
      const g = evaluation.leafGoals[selection.index]?.goal;
      return {
        goals: g ? { goals: [g] } : null,
        info: g?.mvarId ? evaluation.goalInfoMap.get(g.mvarId) : undefined,
        conv: undefined,
      };
    }
    if (selection?.kind === 'pill') {
      return { goals: pillGoals, info: pillGoalInfo, conv: pillConvTargets };
    }
    return { goals: null, info: undefined, conv: undefined };
  }

  // Query the goal at a pill's position and show it. The panel keeps displaying
  // the currently-shown goal — fully rendered, NOT dimmed — until every piece of
  // the new goal (goal + hyp split + conv targets) has been fetched, then swaps
  // it in atomically. `seedView` freezes the current view in place for the
  // duration (pass it on a fresh click; omit on restore, where pill state is
  // already the thing to keep). `isConv` (pill on a conv block) additionally
  // fetches the conv `enter` targets for the draggable subexpression view.
  function queryPillGoalAt(location: MarkerLocation, isConv: boolean, seedView?: ContentView) {
    const seq = ++markerSeqRef.current;
    setPillPending(true);
    if (seedView) {
      setPillGoals(seedView.goals);
      setPillGoalInfo(seedView.info);
      setPillConvTargets(seedView.conv);
    }
    const ev = evaluatorRef.current;
    if (!ev) return;
    const pos = { line: location.startLineCol[0], character: location.startLineCol[1] };
    void (async () => {
      try {
        const goals = await ev.goalsAtContributionPosition(pos);
        if (markerSeqRef.current !== seq) return;
        const g = goals?.goals?.[0];
        // Fetch hyp kinds/affordances (for the OBJECTS/HYPOTHESES split) and,
        // only when the pill is on a conv block, the conv drag targets — in
        // parallel. Ordinary pills skip the (heavy) getConvTargets RPC entirely,
        // which keeps switching between pills fast.
        const [info, convTargets, geometry] = g
          ? await Promise.all([
            ev.goalInfoForGoal(g),
            isConv ? ev.convTargetsForGoal(g) : Promise.resolve(undefined),
            ev.geometryStateForGoal(g),
          ])
          : [null, undefined, undefined];
        if (markerSeqRef.current !== seq) return;
        // Commit all user-visible state together. React batches these into one
        // render (React 19 + createRoot batches inside async callbacks), so the
        // new goal appears fully formed — hyps split and conv view included —
        // in a single swap with no intermediate frame.
        setPillGoals(goals);
        setPillPending(false);
        setPillGoalInfo(info ?? undefined);
        setPillGeometry(geometry ?? undefined);
        setPillConvTargets(isConv ? (convTargets ?? new Map<string, string[]>()) : undefined);
      } catch (err) {
        if (markerSeqRef.current === seq) setPillPending(false);
        console.error('[marker] goal query failed', err);
      }
    })();
  }

  // Select leaf goal `i` — highlights its tab and the pill that governs it.
  function selectLeaf(index: number) {
    markerSeqRef.current++;
    setSelection({ kind: 'leaf', index });
    setPillPending(false);
    setPillGoals(null);
    setPillConvTargets(undefined);
    setPillGoalInfo(undefined);
    blocklyRef.current?.setSelectedMarker(leafPills[index] ?? null);
  }

  // Return to the default selection (the main goal, or nothing if the proof
  // has no unsolved goals).
  function applyDefaultSelection() {
    markerSeqRef.current++;
    const hasLeaves = (evaluation?.leafGoals.length ?? 0) > 0;
    setSelection(hasLeaves ? { kind: 'leaf', index: 0 } : null);
    setPillPending(false);
    setPillGoals(null);
    setPillConvTargets(undefined);
    setPillGoalInfo(undefined);
    blocklyRef.current?.setSelectedMarker(hasLeaves ? (leafPills[0] ?? null) : null);
  }

  // Clicking a goal-position pill. If it governs an unsolved-goal leaf, this
  // selects that goal's tab. Otherwise it shows the goal queried at the pill's
  // position with no tab active; re-clicking it returns to the default. A pill
  // on a conv block renders the goal as the draggable subexpression view.
  function onMarkerSelect(location: MarkerLocation | undefined, blockId: string, target: string) {
    const leafIndex = leafPills.findIndex(p => p?.blockId === blockId && p?.target === target);
    if (leafIndex >= 0) {
      selectLeaf(leafIndex);
      return;
    }
    const isSame = selection?.kind === 'pill'
      && selection.blockId === blockId && selection.target === target;
    if (isSame || !location) {
      applyDefaultSelection();
      return;
    }
    const isConv = blocklyRef.current?.getBlockType(blockId) === 'tactic_conv';
    // Capture the currently-shown goal BEFORE changing selection, so it stays
    // fully rendered in place until the newly-clicked pill's goal is ready.
    const seedView = currentContentView();
    setSelection({ kind: 'pill', blockId, target });
    blocklyRef.current?.setSelectedMarker({ blockId, target });
    queryPillGoalAt(location, isConv, seedView);
  }

  function onBlocklyChange(result: WorkspaceToLeanResult) {
    const { leanCode, sourceInfo } = result;
    latestSourceInfoRef.current = sourceInfo;
    if (!blocklyRef.current?.isDragging()) {
      const workspaceState = blocklyRef.current?.saveWorkspace();
      if (workspaceState) tutorial.updateWorkspace(workspaceState);
    }

    if (!leanCode.trim()) return;

    // If the Lean session isn't ready yet, queue the latest code so it
    // gets evaluated as soon as loading finishes.
    if (!evaluatorRef.current || !leanReady) {
      pendingEvalRef.current = { leanCode, sourceInfo };
      return;
    }

    runEvaluation(leanCode, sourceInfo);
  }

  function onRequestGoals(
    _blockId: string,
    leanCode: string,
    sourceInfo: SourceInfo[],
    _blockSourceInfo: SourceInfo | undefined
  ) {
    if (!evaluatorRef.current) return;
    runEvaluation(leanCode, sourceInfo);
  }

  function onDividerMouseDown(e: React.MouseEvent) {
    e.preventDefault();
    const startX = e.clientX;
    const startWidth = goalsPanelWidth;

    function onMouseMove(ev: MouseEvent) {
      const delta = startX - ev.clientX;
      const newWidth = Math.max(150, Math.min(800, startWidth + delta));
      setGoalsPanelWidth(newWidth);
    }

    function onMouseUp() {
      document.removeEventListener('mousemove', onMouseMove);
      document.removeEventListener('mouseup', onMouseUp);
    }

    document.addEventListener('mousemove', onMouseMove);
    document.addEventListener('mouseup', onMouseUp);
  }

  // Hooks must run unconditionally on every render, so resolve the
  // current level (which may be undefined on the world-overview page)
  // before the early return and compute `allowedBlocks` up here too.
  const currentWorld = nav.kind === 'playing'
    ? gameData.worlds.find(w => w.id === nav.worldId)
    : undefined;
  const currentLevel = nav.kind === 'playing'
    ? currentWorld?.levels[nav.levelIndex]
    : undefined;
  // Debug mode bypasses gating by pretending the level has no permission
  // restrictions; `getAllowedBlocks`/`getAllowedAffordances` both treat
  // undefined as "allow everything".
  const effectivePermissions = debugMode ? undefined : currentLevel?.permissions;
  const solutionAvailable =
    currentLevel?.levelNumber != null &&
    nav.kind === 'playing' &&
    !!(solutionOverrides[`${nav.worldId}__${currentLevel.levelNumber}`]
      ?? getSolution(nav.worldId, currentLevel.levelNumber));
  const allowedBlocks = useMemo(
    () => getAllowedBlocks(effectivePermissions),
    [effectivePermissions]
  );

  // proofComplete: null while checking, true on success, false otherwise.
  const proofComplete: boolean | null = evaluating
    ? null
    : evaluation?.complete ?? false;

  const tutorial = useLevelTutorial(nav, proofComplete);

  // Push the short claim onto the lemma block whenever
  // the current level changes. Clearing with null on transition ensures
  // an old level's display doesn't leak when the new level has none.
  useEffect(() => {
    if (!currentLevel) return;
    const displays = new Map<string, string | null>();
    displays.set(currentLevel.theoremName, formatDisplay(currentLevel) ?? null);
    blocklyRef.current?.setTheoremDisplays(displays);
  }, [currentLevel]);

  if (nav.kind === 'worldOverview' || !currentLevel) {
    return <div className="app-root">
      <WorldOverview3D worlds={gameData.worlds} onSelectWorld={enterLevel} />
    </div>;
  }

  // Derive view-friendly shapes from the single evaluation result.
  const goalsForView: InteractiveGoals | null = evaluation
    ? { goals: evaluation.leafGoals.map(lg => lg.goal) }
    : null;
  // The tabs come from the leaf goals; the active tab and any pill-override
  // goal come from the unified selection.
  const selectedTab = selection?.kind === 'leaf' ? selection.index : null;
  const overrideGoal = selection?.kind === 'pill' ? pillGoals : null;
  const goalInfoMap = evaluation?.goalInfoMap ?? new Map();
  const selectedGeometry = selection?.kind === 'leaf'
    ? evaluation?.geometryStateMap.get(evaluation.leafGoals[selection.index]?.goal.mvarId)
    : selection?.kind === 'pill' ? pillGeometry : evaluation?.complete ? completedGeometry : undefined;
  const availableDiagnostics = (evaluation?.diagnostics ?? []).filter(
    d => showUnsolvedGoalErrors || !isGoalStateDiagnostic(d),
  );
  // Show one actionable error at a time. Keep all diagnostics in `evaluation`
  // for proof status, red X badges, and the optional goal-error debugger.
  const firstError = availableDiagnostics.find(
    d => (d.severity ?? 1) === 1 && !isGoalStateDiagnostic(d),
  ) ?? availableDiagnostics.find(d => (d.severity ?? 1) === 1);
  const diagnostics = firstError ? [firstError] : availableDiagnostics;

  return <div className="app-root">
    <Tutorial
      {...tutorial.tutorialProps}
      onStepActive={(step) => {
        for (const action of step.actions ?? []) {
          if (action.kind === 'openToolboxCategory') {
            blocklyRef.current?.openToolboxCategory(action.category);
          }
        }
      }}
    />
    <div className="navbar">
      <div className="navbar-left">
        <button className="navbar-btn navbar-back-btn" onClick={goBack} title="Back to worlds">&#x25C0;</button>
        <button className="navbar-btn navbar-reset-btn" onClick={resetCurrentLevel} title="Reset level">&#x21BB;</button>
        <button
          className="navbar-btn navbar-info-btn"
          onClick={() => setShowIntro(true)}
          disabled={!currentLevel.introduction}
          title={currentLevel.introduction ? 'Show introduction' : 'No introduction for this level'}
        >&#x2139;</button>
        <button
          className="navbar-btn navbar-copy-lean-btn"
          onClick={copyStandaloneSource}
          title="Copy underlying Lean source to clipboard"
          aria-label="Copy underlying Lean source to clipboard"
        >&#x1F41B;</button>
        <button
          className="navbar-btn"
          onClick={showSolution}
          disabled={!solutionAvailable}
          title={solutionAvailable
            ? 'Replace the workspace with the stored solution'
            : 'No stored solution for this level'}
        >Show Solution</button>
        {import.meta.env.DEV && (
          <button
            className="navbar-btn"
            onClick={storeSolution}
            title={solutionAvailable
              ? 'Overwrite the stored solution with the current blocks'
              : 'Store the current blocks as this level’s solution'}
          >Store Solution</button>
        )}
        <label className="goal-diagnostics-toggle" title="Show Lean's unsolved-goals errors for debugging">
          <input
            type="checkbox"
            checked={showUnsolvedGoalErrors}
            onChange={e => setShowUnsolvedGoalErrors(e.target.checked)}
          />
          Debug: goal errors
        </label>
        <button
          className="navbar-btn navbar-tutorial-btn"
          onClick={() => tutorial.start()}
          disabled={!tutorial.hasSteps}
          title={tutorial.hasSteps ? 'Start tutorial' : 'No tutorial for this level'}
        >&#x2753;</button>
        <span className="navbar-level-label">
          {currentWorld.name} &mdash; {currentLevel.name} ({nav.levelIndex + 1}/{currentWorld.levels.length})
        </span>
      </div>
      <div className="navbar-right">
        <button
          className="navbar-btn navbar-prev-level-btn"
          disabled={nav.levelIndex === 0}
          onClick={() => enterLevel(nav.worldId, nav.levelIndex - 1)}
        >&#x2190;</button>
        <button
          className="navbar-btn navbar-next-level-btn"
          disabled={nav.levelIndex === currentWorld.levels.length - 1}
          onClick={() => enterLevel(nav.worldId, nav.levelIndex + 1)}
        >&#x2192;</button>
      </div>
    </div>
    <div className="game-area">
      <Blockly
        ref={blocklyRef}
        style={{ flexGrow: 1 }}
        onBlocklyChange={onBlocklyChange}
        onRequestGoals={onRequestGoals}
        onMarkerSelect={onMarkerSelect}
        initialData={levelStates[nav.worldId][nav.levelIndex]}
        allowedBlocks={allowedBlocks}
      />
      {/* Tiny anchor for the tutorial spotlight — targets a small region
          in the center of the workspace instead of the entire game-area. */}
      <div className="tutorial-workspace-anchor" />
      <div className="panel-divider" onMouseDown={onDividerMouseDown} />
      <div className="goals-panel" style={{ width: goalsPanelWidth }}>
        <div className="proof-status">
          {!leanReady ? (
            <span className="proof-checking">Loading Lean...</span>
          ) : proofComplete === null ? (
            <span className="proof-checking">Checking...</span>
          ) : proofComplete ? (
            <span className="proof-complete">Proof complete!</span>
          ) : (
            <span className="proof-incomplete">Proof incomplete</span>
          )}
        </div>
        {!leanReady ? (
          <div className="goals-loading">
            <div className="spinner" />
          </div>
        ) : evaluating && !evaluation ? (
          <div className="goals-loading">
            <div className="spinner" />
            <span>Loading goals...</span>
          </div>
        ) : (
          <>
            {!['FirstProofs', 'ParityPractice', 'CenterInside'].includes(nav.worldId) && <GeometryDiagram key={`${nav.worldId}/${nav.levelIndex}`}
              state={selectedGeometry} world={nav.worldId} level={currentLevel.levelNumber ?? nav.levelIndex + 1}
              workspace={blocklyRef.current?.saveWorkspace() as SerializedWorkspace | undefined}
              allowedBlocks={allowedBlocks} busy={evaluating || pillPending} complete={proofComplete === true}
              onBlockDrag={(block, e) => blocklyRef.current?.startGeometryDrag(block, e)} />}
            <Goals
              goals={goalsForView}
              hiddenHypothesisNames={evaluation?.failedCalcNames}
              selectedGoal={selectedTab}
              onSelectGoal={selectLeaf}
              overrideGoal={overrideGoal}
              overrideGoalInfo={pillGoalInfo}
              pending={pillPending}
              convGoalTargets={pillConvTargets}
              goalInfoMap={goalInfoMap}
              allowedAffordances={getAllowedAffordances(effectivePermissions)}
              onHypDragStart={(name, e, mode) => blocklyRef.current?.startHypDrag(name, e, mode)}
              onGoalDragStart={(e, affordance) => blocklyRef.current?.startGoalDrag(e, affordance)}
              onSubexprDrag={(enterArgs, e) => blocklyRef.current?.startEnterDrag(enterArgs, e)}
            />
          </>
        )}
        {diagnostics.length > 0 && (
          <div className="diagnostics">
            {diagnostics.map((d, i) => (
              <div
                key={i}
                className={`diagnostic severity-${d.severity ?? 1}`}
                onClick={() => onDiagnosticClick(d)}
                title="Click to locate in the workspace"
              >
                {d.message}
              </div>
            ))}
          </div>
        )}
      </div>
    </div>
    {toastMessage && (
      <div className="toast">{toastMessage}</div>
    )}
    {showIntro && currentLevel.introduction && (
      <Modal onClose={() => setShowIntro(false)} bodyClassName="markdown-body">
        <ReactMarkdown remarkPlugins={[remarkGfm, remarkMath]} rehypePlugins={[rehypeKatex]}>{currentLevel.introduction}</ReactMarkdown>
      </Modal>
    )}
  </div>;
}

export default App
