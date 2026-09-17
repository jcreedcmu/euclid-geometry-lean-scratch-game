import type { InteractiveGoal } from '@leanprover/infoview-api';
import type { Affordance, GoalInfo } from '../LevelEvaluator';

function flattenGoalType(type: InteractiveGoal['type']): string {
  if ('text' in type) return type.text;
  if ('append' in type) return type.append.map(flattenGoalType).join('');
  if ('tag' in type) return flattenGoalType(type.tag[1]);
  return '';
}

/** Keep the existential `use` hint available even while goal-info RPC data is
 * absent or stale. Lean remains the primary source for all other affordances. */
export function targetAffordancesForGoal(
  type: InteractiveGoal['type'],
  goalInfo?: GoalInfo,
): Affordance[] {
  const affordances = goalInfo?.target.affordances ?? [];
  const isExistential = /^\s*(?:∃|Exists\b)/u.test(flattenGoalType(type));
  if (!isExistential || affordances.some(a => a.kind === 'use')) return affordances;
  return [...affordances, { kind: 'use' }];
}
