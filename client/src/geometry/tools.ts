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
  prepare: (points: string[], state: GeometryState) => { block: SerializedBlock; label: string } | string;
}
const prop = (name: string) => ({ block: { type: 'prop', fields: { PROP_NAME: name } } });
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
