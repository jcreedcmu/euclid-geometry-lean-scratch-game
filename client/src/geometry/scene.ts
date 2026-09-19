import type { GeometryState } from '../LevelEvaluator';
import type { SerializedBlock, SerializedWorkspace } from '../workspaceToLean';

export type SceneNode = { name: string; hidden?: boolean } & (
  | { kind: 'free'; xy: [number, number] }
  | { kind: 'line'; parents: [string, string] }
  | { kind: 'circle'; parents: [string, string] }
  | { kind: 'intersection'; parents: [string, string]; branch: number; side?: [string, string] }
  | { kind: 'oncircle'; parents: [string]; xy: [number, number] }
  | { kind: 'side'; parents: [string, string]; opposite: boolean }
  | { kind: 'inside'; parents: [string, string] }
);
export type CircleRequest = { center: string; through: string; proof: string; circle: string; centerFact: string; onFact: string };
const point = (name: string, x: number, y: number, hidden = false): SceneNode => ({ name, kind: 'free', xy: [x, y], hidden });
const circle = (name: string, a: string, b: string): SceneNode => ({ name, kind: 'circle', parents: [a, b] });
const line = (name: string, a: string, b: string): SceneNode => ({ name, kind: 'line', parents: [a, b] });

/** Authored construction seeds, independent of coordinates inferred from Lean. */
export function levelSeed(world: string, level: number): SceneNode[] {
  const ab = [point('A', -2, 0), point('B', 2, 0)];
  const baseline = [point('$left', -2, 0, true), point('$right', 2, 0, true), line('L', '$left', '$right')];
  const pair = [...baseline, circle('α', '$left', '$right'), circle('β', '$right', '$left')];
  if (world === 'CenterInside') return [];
  if (world === 'EuclidI1') {
    switch (level) {
      case 1: return [...ab, circle('α', 'A', 'B')];
      case 2: return ab;
      // This level assumes only B ∈ α, A ∈ β, A inside α, and B inside β.
      // A and B are not the centers: hidden seed points carry that purely
      // diagrammatic dependency while the visible points determine the radii.
      case 3: return [
        ...ab,
        point('$αCenter', -1, 1, true),
        point('$βCenter', 1, -1, true),
        circle('α', '$αCenter', 'B'),
        circle('β', '$βCenter', 'A'),
      ];
      case 4: return pair;
      case 5: return [...ab, circle('α', 'A', 'B'), { name: 'C', kind: 'oncircle', parents: ['α'], xy: [-2, 4] }];
      case 6: return [...ab, point('C', 0, 2)];
      case 7: return ab;
    }
  }
  if (world === 'Sidedness') {
    switch (level) {
      case 1: case 2: return ab;
      case 3: return [...ab, point('$aRadius', -2, 3, true), point('$bRadius', 2, 3, true), circle('α', 'A', '$aRadius'), circle('β', 'B', '$bRadius')];
      case 4: case 5: return [...baseline, point('P', -1, 2), { name: 'Q', kind: 'side', parents: ['L', 'P'], opposite: false }];
      case 6: return baseline;
      case 7: return [...pair, point('P', 0, 2)];
      case 8: return [...baseline, point('P', -1, 2), { name: 'Q', kind: 'side', parents: ['L', 'P'], opposite: true }];
      case 9: return [...baseline, point('P', -1, 2)];
      case 10: return [...baseline, point('P', -1, 2), { name: 'Q', kind: 'side', parents: ['L', 'P'], opposite: true }, { name: 'R', kind: 'side', parents: ['L', 'Q'], opposite: false }];
      case 11: return pair;
    }
  }
  return [];
}

export function distinctProof(state: GeometryState, a: string, b: string): string | undefined {
  if (a === b) return undefined;
  return state.relations.find(r => r.kind === 'Distinct' &&
    ((r.args[0] === a && r.args[1] === b) || (r.args[0] === b && r.args[1] === a)))?.hypName;
}

export function circleRequest(state: GeometryState, a: string, b: string): CircleRequest | undefined {
  const proof = distinctProof(state, a, b);
  if (!proof) return undefined;
  const used = new Set([...state.objects.map(o => o.name), ...state.relations.map(r => r.hypName)]);
  const fresh = (base: string) => {
    let name = base, i = 1;
    while (used.has(name)) name = `${base}${i++}`;
    used.add(name);
    return name;
  };
  const name = ['α', 'β', 'γ', 'δ'].find(n => !used.has(n)) ?? fresh('α');
  return { center: a, through: b, proof, circle: name, centerFact: fresh(`h${a}${name}`), onFact: fresh(`h${b}${name}`) };
}

/** Only the attached proof contributes construction provenance. Lean context
 * membership then removes future, undone, or rejected constructions. */
export function buildScene(world: string, level: number, state: GeometryState, workspace?: SerializedWorkspace): SceneNode[] {
  const names = new Set(state.objects.map(o => o.name));
  const nodes = new Map(levelSeed(world, level).filter(n => n.hidden || names.has(n.name)).map(n => [n.name, n]));
  const read = (b: SerializedBlock, key: string, fallback = '') => {
    const input = b.inputs?.[key];
    return (input?.block ?? input?.shadow)?.fields?.PROP_NAME ?? fallback;
  };
  const add = (n: SceneNode) => { if (names.has(n.name)) nodes.set(n.name, n); };
  const visit = (b?: SerializedBlock) => {
    if (!b) return;
    const f = b.fields ?? {};
    if (b.type === 'euclid_construct_circle') add(circle(f.CIRCLE ?? 'α', read(b, 'CENTER', 'A'), read(b, 'POINT', 'B')));
    if (b.type === 'euclid_construct_line') add(line(f.LINE ?? 'l', f.POINT1 ?? 'A', f.POINT2 ?? 'B'));
    for (const input of Object.values(b.inputs ?? {})) visit(input.block);
    visit(b.next?.block);
  };
  for (const root of workspace?.blocks?.blocks ?? []) if (root.type === 'lemma') visit(root.inputs?.LEMMA_PROOF?.block);
  // Checked incidence facts also cover generic choose blocks and supplied facts.
  for (const o of state.objects) {
    if (nodes.has(o.name)) continue;
    if (o.kind === 'Circle') {
      const center = state.relations.find(r => r.kind === 'CenterCircle' && r.args[1] === o.name)?.args[0];
      const on = state.relations.find(r => r.kind === 'OnCircle' && r.args[1] === o.name)?.args[0];
      if (center && on) add(circle(o.name, center, on));
    } else if (o.kind === 'Line') {
      const pts = state.relations.filter(r => r.kind === 'OnLine' && r.args[1] === o.name).map(r => r.args[0]);
      if (pts.length >= 2) add(line(o.name, pts[0], pts[1]));
    } else {
      const on = state.relations.filter(r => r.kind === 'OnCircle' && r.args[0] === o.name).map(r => r.args[1]);
      const side = state.relations.find(r => r.kind === 'SameSide' && r.args[1] === o.name);
      const opposite = state.relations.find(r => r.kind === 'OppSide' && r.args[2] === o.name);
      if (on.length >= 2) add({ name: o.name, kind: 'intersection', parents: [on[0], on[1]], branch: 0, side: side ? [side.args[0], side.args[2]] : undefined });
      else if (opposite) add({ name: o.name, kind: 'side', parents: [opposite.args[0], opposite.args[1]], opposite: true });
      else if (side) add({ name: o.name, kind: 'side', parents: [side.args[0], side.args[2]], opposite: false });
      else if (state.relations.some(r => r.kind === 'OffLine' && r.args[0] === o.name)) {
        const l = state.relations.find(r => r.kind === 'OffLine' && r.args[0] === o.name)!.args[1];
        const helper = `$off:${o.name}`;
        nodes.set(helper, point(helper, 0, 2, true));
        add({ name: o.name, kind: 'side', parents: [l, helper], opposite: false });
      }
    }
  }
  return [...nodes.values()];
}
