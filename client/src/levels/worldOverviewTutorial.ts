import type { TutorialStep } from '../gameData';

const tutorial: TutorialStep[] = [
  {
    target: '.world-3d-container',
    title: 'Welcome to The Integer Game!',
    content: 'This tutorial will show you around.',
    placement: 'center',
  },
  {
    target: '.world-3d-why-btn',
    content: 'Discover why a proof explains more than a collection of examples.',
    placement: 'bottom',
  },
  {
    target: '.world-3d-reset-btn',
    content: 'If you want to reset the browser and start all over, click this reset button.',
    placement: 'left',
  },
  {
    target: '.world-3d-help-btn',
    content: 'And if you want to see this tutorial again, click on this Question Mark.',
    placement: 'left',
  },
  {
    target: '.world-3d-first-world-anchor',
    content: 'Click Your First Proofs for twelve puzzles, from a simple equality to proving that every even integer minus one is odd. Parity World follows.',
    placement: 'bottom',
  },
];

export default tutorial;
