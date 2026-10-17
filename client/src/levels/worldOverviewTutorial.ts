import type { TutorialStep } from '../gameData';

const tutorial: TutorialStep[] = [
  {
    target: '.world-3d-container',
    title: 'Welcome to Euclid Geometry, The Game!',
    content: 'This tutorial will show you around.',
    placement: 'center',
  },
  {
    target: '.world-3d-why-btn',
    content: 'Learn why the game keeps formal proof separate from the sample diagram.',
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
    content: 'When you are ready, click Your First Proofs to learn the proof blocks with integers before moving on to geometry.',
    placement: 'bottom',
  },
];

export default tutorial;
