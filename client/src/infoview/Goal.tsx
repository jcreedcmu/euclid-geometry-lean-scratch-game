import * as React from 'react';
import type { InteractiveGoal, InteractiveHypothesisBundle } from '@leanprover/infoview-api';
import { Hyp, type HypInteractionProps } from './Hyp';
import { InteractiveCode } from './InteractiveCode';
import { SubexprTree } from './SubexprTree';
import type { Affordance, GoalInfo } from '../LevelEvaluator';
import { targetAffordancesForGoal } from './goalAffordances';

export interface GoalFilterState {
  /** If true, reverse the order of hypotheses. */
  reverse: boolean;
  /** If true, show hypotheses that have isType=true. */
  showType: boolean;
  /** If true, show hypotheses that have isInstance=true. */
  showInstance: boolean;
  /** If true, show hypotheses with inaccessible names (containing dagger). */
  showInaccessible: boolean;
  /** If true, show let-values. */
  showLetValue: boolean;
}

export const defaultGoalFilter: GoalFilterState = {
  reverse: false,
  showType: true,
  showInstance: false,
  showInaccessible: true,
  showLetValue: true,
};

export interface GoalProps extends HypInteractionProps {
  goal: InteractiveGoal;
  hiddenHypothesisNames?: string[];
  /** Server-extracted info about this specific goal. Absent when the
   * `getGoalInfo` RPC hasn't populated yet or failed for this mvarId. */
  goalInfo?: GoalInfo;
  /** Conv `enter` targets for a conv-mode goal. Defined (even if empty) ⇒
   * render the target as the draggable subexpression view instead of text. */
  convGoalTargets?: Map<string, string[]>;
  filter?: GoalFilterState;
}

function isInaccessibleName(name: string): boolean {
  return name.includes('\u271D');
}

// In conv mode the goal is a focused expression, not a `\u22A2` goal, so only
// `rw` is applicable \u2014 apply/choose/specialize (hyp-side) and use/intro
// and fix (goal-side) are tactic-mode tactics that don't exist in conv. We keep the
// bare hyp-name drag and subexpr `enter` drag, which aren't gated here.
const CONV_ALLOWED_AFFORDANCES = new Set(['rewrite']);

function filterHypotheses(
  hyps: InteractiveHypothesisBundle[],
  filter: GoalFilterState
): InteractiveHypothesisBundle[] {
  return hyps.reduce((acc: InteractiveHypothesisBundle[], h) => {
    if (h.isInstance && !filter.showInstance) return acc;
    if (h.isType && !filter.showType) return acc;

    const names = filter.showInaccessible
      ? h.names
      : h.names.filter((n) => !isInaccessibleName(n));

    if (names.length === 0) return acc;

    const filteredHyp: InteractiveHypothesisBundle = filter.showLetValue
      ? { ...h, names }
      : { ...h, names, val: undefined };

    acc.push(filteredHyp);
    return acc;
  }, []);
}

/** Check if a hypothesis bundle is an assumption (Prop-typed) using the goalInfo.hyps map. */
function isAssumption(h: InteractiveHypothesisBundle, goalInfo?: GoalInfo): boolean | undefined {
  if (!goalInfo || !h.fvarIds || h.fvarIds.length === 0) return undefined;
  // A bundle may have multiple fvarIds (e.g. "x y z : Nat"), check the first
  return goalInfo.hyps.get(h.fvarIds[0])?.isAssumption;
}

/** Look up the server-reported affordance list for a bundle's first fvarId. */
function hypAffordances(
  h: InteractiveHypothesisBundle,
  goalInfo?: GoalInfo,
): Affordance[] | undefined {
  if (!goalInfo || !h.fvarIds || h.fvarIds.length === 0) return undefined;
  return goalInfo.hyps.get(h.fvarIds[0])?.affordances;
}

/** Student-facing geometry type supplied by Lean's formal context adapter. */
function hypObjectKind(
  h: InteractiveHypothesisBundle,
  goalInfo?: GoalInfo,
): 'Point' | 'Line' | 'Circle' | undefined {
  if (!goalInfo || !h.fvarIds || h.fvarIds.length === 0) return undefined;
  return goalInfo.hyps.get(h.fvarIds[0])?.objectKind;
}

function codeText(code: InteractiveHypothesisBundle['type']): string {
  if ('text' in code) return code.text;
  if ('append' in code) return code.append.map(codeText).join('');
  return codeText(code.tag[1]);
}

function renderHypGroup(
  title: string,
  hyps: InteractiveHypothesisBundle[],
  props: HypInteractionProps,
  goalInfo: GoalInfo | undefined,
  functionNames: string[],
): React.ReactElement | null {
  if (hyps.length === 0) return null;
  return (
    <div className="hyp-group">
      <div className="hyp-group-title">{title}</div>
      <div className="goal-hyps">
        {hyps.map((h, i) => (
          <Hyp
            key={i}
            hyp={h}
            displayType={hypObjectKind(h, goalInfo)}
            affordances={hypAffordances(h, goalInfo)}
            functionNames={functionNames}
            {...props}
          />
        ))}
      </div>
    </div>
  );
}

/**
 * Renders a single goal with its hypotheses and target type.
 */
export function Goal({
  goal,
  hiddenHypothesisNames = [],
  goalInfo,
  convGoalTargets,
  filter = defaultGoalFilter,
  ...rawInteractionProps
}: GoalProps): React.ReactElement {
  if (!goal) {
    return <></>;
  }

  // In conv mode, restrict hypothesis affordances to those valid in conv
  // (intersect the level's allowed set with `rewrite`). Outside conv, pass the
  // props through unchanged.
  const isConv = convGoalTargets !== undefined;
  const interactionProps: HypInteractionProps = isConv
    ? {
        ...rawInteractionProps,
        allowedAffordances: rawInteractionProps.allowedAffordances
          ? new Set([...rawInteractionProps.allowedAffordances]
              .filter((k) => CONV_ALLOWED_AFFORDANCES.has(k)))
          : CONV_ALLOWED_AFFORDANCES,
      }
    : rawInteractionProps;

  const hiddenNames = new Set(hiddenHypothesisNames);
  const filteredHyps = filterHypotheses(goal.hyps, filter)
    .map(h => {
      const kept = h.names.map((name, i) => i).filter(i => !hiddenNames.has(h.names[i]));
      return {
        ...h,
        names: kept.map(i => h.names[i]),
        fvarIds: h.fvarIds ? kept.map(i => h.fvarIds![i]) : undefined,
      };
    })
    .filter(h => h.names.length > 0);
  // Split multi-name bundles so each hypothesis gets its own row
  const splitHyps = filteredHyps.flatMap((h) =>
    h.names.map((name, nameIdx) => ({
      ...h,
      names: [name],
      // Preserve the correct fvarId for this specific name
      fvarIds: h.fvarIds ? [h.fvarIds[nameIdx]] : undefined,
    }))
  );
  const hyps = filter.reverse ? [...splitHyps].reverse() : splitHyps;
  const functionNames = hyps
    .filter(h => codeText(h.type).includes('→'))
    .flatMap(h => h.names);

  // Split into objects vs hypotheses if we have goalInfo for this goal
  const hasKindData = !!goalInfo && goalInfo.hyps.size > 0;
  const objectHyps = hasKindData ? hyps.filter(h => isAssumption(h, goalInfo) !== true) : hyps;
  const assumptionHyps = hasKindData ? hyps.filter(h => isAssumption(h, goalInfo) === true) : [];
  const targetAffordances = targetAffordancesForGoal(
    goal.type, goalInfo, interactionProps.allowedAffordances);

  return (
    <div className="goal">
      {hasKindData ? (
        <>
          {renderHypGroup('Objects', objectHyps, interactionProps, goalInfo, functionNames)}
          {renderHypGroup('Hypotheses', assumptionHyps, interactionProps, goalInfo, functionNames)}
        </>
      ) : (
        hyps.length > 0 && (
          <div className="goal-hyps">
            {hyps.map((h, i) => (
              <Hyp
                key={i}
                hyp={h}
                functionNames={functionNames}
                {...interactionProps}
              />
            ))}
          </div>
        )
      )}

      <div className="hyp-group goal-target">
        <div className="hyp-group-title">Goal</div>
        <div>
          {convGoalTargets !== undefined ? (
            // Conv-mode goal: the target is the draggable subexpression view —
            // dragging a subexpression spawns a bare `enter` block.
            <span className="goal-type">
              <SubexprTree
                fmt={goal.type}
                functionNames={functionNames}
                convTargets={convGoalTargets}
                onSubexprDrag={interactionProps.onSubexprDrag}
              />
            </span>
          ) : (
            <>
              <span className="goal-type">
                <InteractiveCode fmt={goal.type} onSubexprClick={interactionProps.onSubexprClick} onDefinitionDragStart={interactionProps.onHypDragStart} functionNames={functionNames} />
              </span>
              {interactionProps.onGoalDragStart && targetAffordances.map((a) => {
                if (a.kind !== 'use' && a.kind !== 'intro' && a.kind !== 'fix' && a.kind !== 'assume') return null;
                if (interactionProps.allowedAffordances &&
                    !interactionProps.allowedAffordances.has(a.kind)) return null;
                return (
                  <span
                    key={a.kind}
                    className={`goal-action goal-action-${a.kind}`}
                    onMouseDown={(e) => interactionProps.onGoalDragStart!(e, a)}
                  >
                    {a.kind}
                  </span>
                );
              })}
            </>
          )}
        </div>
      </div>
    </div>
  );
}
