import type { TutorialStep } from '../../gameData';

export const worldId = 'Foundations';
export const levelIndex = 0;

const prop = (name: string) => ({
  type: 'prop',
  fields: { PROP_NAME: name },
});

const tutorial: TutorialStep[] = [
  {
    target: '.geometry-panel',
    title: 'A sample realization',
    content: 'This picture is one possible realization of the information you were given: points `A` and `B` both lie on line `l`. The picture helps us see the geometry, while Lean checks the proof.',
    placement: 'left',
    targetWaitTimeout: 15000,
  },
  {
    target: '.goals-panel',
    title: 'Read the Infoview',
    content: 'The Infoview lists the objects `A`, `B`, and `l`, the assumptions `hAl` and `hBl`, and the goal. The goal asks you to provide a line together with proofs that both points lie on it.',
    placement: 'left',
  },
  {
    target: '.blocklyToolbox',
    title: 'One tactic is enough',
    content: 'The toolbox is deliberately tiny in this level. There are no Geometry constructions or Definitions yet—only the `use` tactic you need.',
    placement: 'right',
  },
  {
    target: '.tutorial-tactics-category-label',
    title: 'Open the toolbox',
    content: 'Click **Tactics** to open the toolbox. The tutorial will wait here until it is open.',
    placement: 'right',
    conditions: [{
      kind: 'elementExists',
      selector: '.blocklyFlyout [data-id="tutorial-toolbox-use"]',
      visible: true,
    }],
    advanceDelayMs: 0,
  },
  {
    target: '.tutorial-workspace-anchor',
    spotlightTarget: '.blocklySvg',
    title: 'Draw out `use`',
    content: 'Drag the `use` block out of the toolbox and place it in the open workspace. Do not connect it to the theorem yet—we will fill it first.',
    placement: 'bottom',
    conditions: [{
      kind: 'workspaceHasBlock',
      location: 'topLevel',
      block: { type: 'tactic_use' },
    }],
    advanceDelayMs: 0,
  },
  {
    target: '.tutorial-workspace-anchor',
    spotlightTarget: '.blocklySvg',
    title: 'Make three inputs',
    content: '`use` begins with one input. This goal needs three: the line and two facts. Click the **+** button twice so the block has three round input slots.',
    placement: 'bottom',
    conditions: [{
      kind: 'workspaceHasBlock',
      location: 'topLevel',
      block: {
        type: 'tactic_use',
        inputs: { ARG2: prop('h') },
      },
    }],
    advanceDelayMs: 0,
  },
  {
    target: '.tutorial-hyp-l',
    title: 'Choose the line',
    content: 'Drag `l` from the **Objects** section into the first input of `use`. This tells Lean which line will witness the “there exists a line” part of the goal.',
    placement: 'left',
    conditions: [{
      kind: 'workspaceHasBlock',
      location: 'topLevel',
      block: {
        type: 'tactic_use',
        inputs: { ARG: prop('l') },
      },
    }],
    advanceDelayMs: 0,
  },
  {
    target: '.tutorial-hyp-hAl',
    title: 'Supply the first fact',
    content: 'Drag `hAl` from **Assumptions** into the second input. It proves that `A` lies on `l`.',
    placement: 'left',
    conditions: [{
      kind: 'workspaceHasBlock',
      location: 'topLevel',
      block: {
        type: 'tactic_use',
        inputs: { ARG1: prop('hAl') },
      },
    }],
    advanceDelayMs: 0,
  },
  {
    target: '.tutorial-hyp-hBl',
    title: 'Supply the second fact',
    content: 'Drag `hBl` into the third input. It proves that `B` lies on `l`. For facts like these, the game can match `hAl` and `hBl` by their types even if you reverse their order.',
    placement: 'left',
    conditions: [{
      kind: 'workspaceHasBlock',
      location: 'topLevel',
      block: {
        type: 'tactic_use',
        inputs: { ARG2: prop('hBl') },
      },
    }],
    advanceDelayMs: 0,
  },
  {
    target: '.tutorial-workspace-anchor',
    spotlightTarget: '.blocklySvg',
    title: 'Complete the proof',
    content: 'Now snap the completed `use l, hAl, hBl` block into the theorem’s **Proof** slot.',
    placement: 'bottom',
    conditions: [{
      kind: 'proofComplete',
    }],
    advanceDelayMs: 0,
  },
  {
    target: '.proof-status',
    title: 'Proof complete',
    content: 'Lean accepted exactly the line and facts you supplied. In the next level you will construct those objects and facts yourself.',
    placement: 'left',
  },
];

export default tutorial;
