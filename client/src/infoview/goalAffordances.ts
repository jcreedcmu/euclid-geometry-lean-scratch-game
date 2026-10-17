import type { InteractiveGoal } from '@leanprover/infoview-api';
import type { Affordance, GoalInfo } from '../LevelEvaluator';

function flattenGoalType(type: InteractiveGoal['type']): string {
  if ('text' in type) return type.text;
  if ('append' in type) return type.append.map(flattenGoalType).join('');
  if ('tag' in type) return flattenGoalType(type.tag[1]);
  return '';
}

function hasTopLevelImplication(text: string): boolean {
  let depth = 0;
  for (const char of text) {
    if ('([{'.includes(char)) depth++;
    else if (')]}'.includes(char)) depth = Math.max(0, depth - 1);
    else if (char === '→' && depth === 0) return true;
  }
  return false;
}

/** Keep the existential `use` hint available even while goal-info RPC data is
 * absent or stale. Lean remains the primary source for all other affordances. */
export function targetAffordancesForGoal(
  type: InteractiveGoal['type'],
  goalInfo?: GoalInfo,
  allowedAffordances?: Set<string>,
): Affordance[] {
  const text = flattenGoalType(type);
  let affordances = goalInfo?.target.affordances ?? [];
  const isExistential = /^\s*(?:∃|Exists\b)/u.test(text);
  if (isExistential && !affordances.some(a => a.kind === 'use'))
    affordances = [...affordances, { kind: 'use' }];

  // Level 6 presents the universal-introduction helper as `fix`. Keep the
  // binder name suggested by Lean, with a display-text fallback while its
  // goal-info RPC is still loading.
  if (allowedAffordances?.has('fix') && /^\s*∀/u.test(text)) {
    const intro = affordances.find(a => a.kind === 'intro');
    const suggestedName = intro?.kind === 'intro'
      ? intro.suggestedName
      : text.match(/^\s*∀\s*[({]?\s*([^\s:,)}]+)/u)?.[1] ?? 'n';
    return [...affordances.filter(a => a.kind !== 'intro'), { kind: 'fix', suggestedName }];
  }
  if ((!allowedAffordances || allowedAffordances.has('assume')) && hasTopLevelImplication(text)
      && !/^\s*∀/u.test(text)) {
    return [...affordances.filter(a => a.kind !== 'intro'),
      { kind: 'assume', suggestedName: 'h' }];
  }
  return affordances;
}
