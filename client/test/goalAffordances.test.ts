import type { InteractiveGoal } from '@leanprover/infoview-api';

import { targetAffordancesForGoal } from '../src/infoview/goalAffordances';

describe('goal affordance fallbacks', () => {
  test('offers use for an existential goal without RPC goal info', () => {
    const target = { text: '∃ C, Equilateral A B C' } as InteractiveGoal['type'];
    expect(targetAffordancesForGoal(target)).toEqual([{ kind: 'use' }]);
  });

  test('does not duplicate use when Lean already reports it', () => {
    const target = { text: '∃ C, Equilateral A B C' } as InteractiveGoal['type'];
    const info = {
      mvarId: 'goal',
      hyps: new Map(),
      target: { affordances: [{ kind: 'use' as const }] },
    };
    expect(targetAffordancesForGoal(target, info)).toEqual([{ kind: 'use' }]);
  });
});
