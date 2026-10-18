import type { TutorialStep } from '../../gameData';

export const worldId = 'FirstProofs';
export const levelIndex = 0;

const tutorial: TutorialStep[] = [
  {
    target: '.goals-panel',
    title: 'Objects, hypotheses, and a goal',
    content: 'n : ℤ is an object: an integer you are given. hn : IsEven n is a hypothesis: a fact saying n is even. The goal is 3 * n + 1 = 3 * n + 1. Both sides match, so you can prove it without using hn.',
    placement: 'left',
  },
  {
    target: '.blocklyToolbox',
    title: 'Open Tactics',
    content: 'Open the Tactics category and drag out rfl. Snap it into the theorem block. Reflexivity proves an equality when both sides are the same.',
    placement: 'right',
    conditions: [{ kind: 'workspaceHasBlock', block: { type: 'tactic_refl' }, location: 'theoremProof' }],
  },
  {
    target: '.proof-status',
    title: 'Lean checks your proof',
    content: 'Lean checks the code produced by your block. Once the status says Proof complete, continue to the next level.',
    placement: 'left',
    conditions: [{ kind: 'proofComplete' }],
  },
];

export default tutorial;
