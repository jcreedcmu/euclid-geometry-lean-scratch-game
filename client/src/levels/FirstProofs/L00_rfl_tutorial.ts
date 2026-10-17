import type { TutorialStep } from '../../gameData';

export const worldId = 'FirstProofs';
export const levelIndex = 0;

const tutorial: TutorialStep[] = [
  {
    target: '.goals-panel',
    title: 'Your first goal',
    content: 'The goal is 6 = 6. A proof explains why this statement is true. Here both sides are identical, so reflexivity, written rfl, is enough.',
    placement: 'left',
  },
  {
    target: '.blocklyToolbox',
    title: 'Open Proof',
    content: 'Open the Proof category and drag out rfl. Snap it into the open proof slot inside the theorem block.',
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
