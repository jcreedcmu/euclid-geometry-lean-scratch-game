import type { GeometryState } from '../LevelEvaluator';
import type { SerializedBlock } from '../workspaceToLean';
import { circleRequest } from './scene';

/** Add a theorem-backed construction here to expose it when its block unlocks.
 * Geometry tools only prepare proof blocks; Lean acceptance creates objects. */
export interface GeometryTool {
  id: string;
  label: string;
  blockType: string;
  prompts: string[];
  available: (state: GeometryState) => boolean;
  eligible?: (points: string[], candidate: string, state: GeometryState) => boolean;
  prepare: (points: string[], state: GeometryState) => { block: SerializedBlock; label: string } | string;
}
const prop = (name: string) => ({ block: { type: 'prop', fields: { PROP_NAME: name } } });
const freshName = (state: GeometryState, base: string) => {
  const used = new Set([...state.objects.map(o => o.name), ...state.relations.map(r => r.hypName)]);
  let name = base, i = 1;
  while (used.has(name)) name = `${base}${i++}`;
  return name;
};

/** Find the checked circle facts witnessing two radii with the selected center. */
export function equalRadiiFacts(state: GeometryState, center: string, first: string, second: string) {
  for (const centerFact of state.relations.filter(r => r.kind === 'CenterCircle' && r.args[0] === center)) {
    const circle = centerFact.args[1];
    const firstFact = state.relations.find(r => r.kind === 'OnCircle' && r.args[0] === first && r.args[1] === circle);
    const secondFact = state.relations.find(r => r.kind === 'OnCircle' && r.args[0] === second && r.args[1] === circle);
    if (firstFact && secondFact) return { circle, centerFact, firstFact, secondFact };
  }
  return undefined;
}

export const geometryTools: GeometryTool[] = [
  {
    id: 'circle', label: 'Circle', blockType: 'euclid_construct_circle',
    prompts: ['Choose the center.', 'Choose a point on the circle.'],
    available: state => state.relations.some(r => r.kind === 'Distinct'),
    prepare: ([a, b], state) => {
      const r = circleRequest(state, a, b);
      if (!r) return `First prove ${a} ≠ ${b}.`;
      return {
        label: `Construct circle ${r.circle}: center ${a}, through ${b}`,
        block: {
          type: 'euclid_construct_circle',
          fields: { CIRCLE: r.circle, CENTER_FACT: r.centerFact, POINT_FACT: r.onFact },
          inputs: { CENTER: prop(a), POINT: prop(b), NE: prop(r.proof) },
        },
      };
    },
  },
  {
    id: 'intersection', label: 'Circle intersection', blockType: 'euclid_circle_intersection',
    prompts: ['Choose the first circle.', 'Choose the second circle.', 'Choose the first point.', 'Choose the second point.'],
    available: state => state.objects.filter(o => o.kind === 'Circle').length >= 2,
    eligible: (chosen, candidate, state) => {
      const object = state.objects.find(o => o.name === candidate);
      if (chosen.length < 2) return object?.kind === 'Circle' && !chosen.includes(candidate);
      return object?.kind === 'Point' && !chosen.slice(2).includes(candidate);
    },
    prepare: ([circle1, circle2, point1, point2], state) => {
      const fact = freshName(state, `h${circle1}${circle2}`);
      return {
        label: `Have ${fact}: circles ${circle1} and ${circle2} intersect`,
        block: {
          type: 'euclid_circle_intersection',
          fields: { FACT: fact },
          inputs: {
            CIRCLE1: prop(circle1),
            CIRCLE2: prop(circle2),
            POINT1: prop(point1),
            POINT2: prop(point2),
          },
        },
      };
    },
  },
  {
    id: 'radii', label: 'Equal radii', blockType: 'euclid_equal_radii',
    prompts: ['Choose the center.', 'Choose the first point on the circle.', 'Choose the second point on the same circle.'],
    available: state => state.relations.some(r => r.kind === 'CenterCircle'),
    eligible: (chosen, candidate, state) => {
      if (chosen.length === 0) return state.relations.some(r => r.kind === 'CenterCircle' && r.args[0] === candidate);
      const circles = state.relations.filter(r => r.kind === 'CenterCircle' && r.args[0] === chosen[0]).map(r => r.args[1]);
      if (chosen.length === 1) return state.relations.some(r => r.kind === 'OnCircle' && r.args[0] === candidate && circles.includes(r.args[1]));
      return !!equalRadiiFacts(state, chosen[0], chosen[1], candidate);
    },
    prepare: ([center, first, second], state) => {
      const facts = equalRadiiFacts(state, center, first, second);
      if (!facts) return `First prove that ${center} is the center and that ${first} and ${second} lie on the same circle.`;
      const fact = freshName(state, `h${center}${first}${center}${second}`);
      return {
        label: `Have ${fact}: ${center}${first} = ${center}${second}`,
        block: {
          type: 'euclid_equal_radii',
          fields: {
            FACT: fact,
            LEFT: `distance {${center}, ${first}}ᵤ`,
            RIGHT: `distance {${center}, ${second}}ᵤ`,
          },
          inputs: {
            CENTER_FACT: prop(facts.centerFact.hypName),
            POINT1_FACT: prop(facts.firstFact.hypName),
            POINT2_FACT: prop(facts.secondFact.hypName),
          },
        },
      };
    },
  },
  {
    id: 'line', label: 'Line', blockType: 'euclid_construct_line',
    prompts: ['Choose the first point.', 'Choose the second point.'],
    available: state => state.objects.some(o => o.kind === 'Point'),
    prepare: ([a, b], state) => {
      const used = new Set([...state.objects.map(o => o.name), ...state.relations.map(r => r.hypName)]);
      const fresh = (base: string) => {
        let n = base, i = 1;
        while (used.has(n)) n = `${base}${i++}`;
        used.add(n);
        return n;
      };
      const l = fresh('l');
      return { label: `Construct line ${l} through ${a} and ${b}`, block: {
        type: 'euclid_construct_line',
        fields: { LINE: l, POINT1: a, POINT2: b, POINT1_FACT: fresh(`h${a}${l}`), POINT2_FACT: fresh(`h${b}${l}`) },
      } };
    },
  },
];
