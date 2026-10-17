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

  test('offers assume for an implication and fix for a universal goal', () => {
    const allowed = new Set(['assume', 'fix']);
    const implication = { text: 'IsEven n → IsOdd (n - 1)' } as InteractiveGoal['type'];
    const universal = { text: '∀ n : ℤ, 2 * n = 2 * n' } as InteractiveGoal['type'];
    expect(targetAffordancesForGoal(implication, undefined, allowed))
      .toEqual([{ kind: 'assume', suggestedName: 'h' }]);
    expect(targetAffordancesForGoal(implication))
      .toEqual([{ kind: 'assume', suggestedName: 'h' }]);
    expect(targetAffordancesForGoal(universal, undefined, allowed))
      .toEqual([{ kind: 'fix', suggestedName: 'n' }]);
  });

  test('keeps assume off goals without a top-level implication', () => {
    const allowed = new Set(['assume']);
    const goal = { text: 'IsEven (f (n → n))' } as InteractiveGoal['type'];
    expect(targetAffordancesForGoal(goal, undefined, allowed)).toEqual([]);
  });
});
