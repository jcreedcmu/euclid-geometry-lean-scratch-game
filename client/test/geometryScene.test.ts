import { buildScene, circleRequest, distinctProof, levelSeed } from '../src/geometry/scene';
import { equalRadiiFacts, geometryTools } from '../src/geometry/tools';
import type { GeometryState } from '../src/LevelEvaluator';

const state: GeometryState = {
  objects: ['A', 'B'].map(name => ({ id: name, name, kind: 'Point' })),
  relations: [{ hypId: 'h', hypName: 'hBA', kind: 'Distinct', args: ['B', 'A'] }],
};
describe('geometry construction bridge', () => {
  test('circle requires a formal inequality and accepts either orientation', () => {
    expect(distinctProof(state, 'A', 'B')).toBe('hBA');
    expect(circleRequest(state, 'A', 'B')?.proof).toBe('hBA');
    expect(circleRequest({ ...state, relations: [] }, 'A', 'B')).toBeUndefined();
    expect(circleRequest(state, 'A', 'A')).toBeUndefined();
    expect(geometryTools[0].prepare(['A', 'A'], state)).toBe('First prove A ≠ A.');
  });
  test('line construction does not invent a distinctness requirement', () => {
    const result = geometryTools.find(t => t.id === 'line')!.prepare(['A', 'B'], { ...state, relations: [] });
    expect(typeof result).toBe('object');
    if (typeof result !== 'string') expect(result.block.type).toBe('euclid_construct_line');
  });
  test('equal-radii tool requires one checked circle and prepares its proof block', () => {
    const s: GeometryState = {
      objects: [...state.objects, { id: 'C', name: 'C', kind: 'Point' }, { id: 'alpha', name: 'α', kind: 'Circle' }],
      relations: [
        ...state.relations,
        { hypId: 'ca', hypName: 'hAα', kind: 'CenterCircle', args: ['A', 'α'] },
        { hypId: 'ba', hypName: 'hBα', kind: 'OnCircle', args: ['B', 'α'] },
        { hypId: 'cc', hypName: 'hCα', kind: 'OnCircle', args: ['C', 'α'] },
      ],
    };
    expect(equalRadiiFacts(s, 'A', 'B', 'C')?.circle).toBe('α');
    expect(equalRadiiFacts(s, 'B', 'A', 'C')).toBeUndefined();
    const tool = geometryTools.find(t => t.id === 'radii')!;
    expect(tool.eligible?.([], 'A', s)).toBe(true);
    expect(tool.eligible?.(['A'], 'C', s)).toBe(true);
    expect(tool.eligible?.(['A', 'C'], 'B', s)).toBe(true);
    const result = tool.prepare(['A', 'C', 'B'], s);
    expect(typeof result).toBe('object');
    if (typeof result !== 'string') {
      expect(result.block.type).toBe('euclid_equal_radii');
      expect(result.block.fields).toMatchObject({ LEFT: 'distance {A, C}ᵤ', RIGHT: 'distance {A, B}ᵤ' });
      expect(result.block.inputs?.CENTER_FACT.block?.fields?.PROP_NAME).toBe('hAα');
      expect(result.block.inputs?.POINT1_FACT.block?.fields?.PROP_NAME).toBe('hCα');
      expect(result.block.inputs?.POINT2_FACT.block?.fields?.PROP_NAME).toBe('hBα');
    }
  });
  test('circle-intersection tool fills geometry but leaves proof sockets to the player', () => {
    const s: GeometryState = {
      objects: [
        ...state.objects,
        { id: 'alpha', name: 'α', kind: 'Circle' },
        { id: 'beta', name: 'β', kind: 'Circle' },
      ],
      relations: state.relations,
    };
    const tool = geometryTools.find(t => t.id === 'intersection')!;
    expect(tool.available(s)).toBe(true);
    expect(tool.eligible?.([], 'α', s)).toBe(true);
    expect(tool.eligible?.(['α'], 'α', s)).toBe(true);
    expect(tool.eligible?.(['α'], 'β', s)).toBe(true);
    expect(tool.eligible?.(['α', 'β'], 'A', s)).toBe(true);
    expect(tool.eligible?.(['α', 'β', 'A'], 'A', s)).toBe(true);
    const result = tool.prepare(['α', 'β', 'A', 'B'], s);
    expect(typeof result).toBe('object');
    if (typeof result !== 'string') {
      expect(result.block.type).toBe('euclid_circle_intersection');
      expect(Object.keys(result.block.inputs ?? {}).sort()).toEqual(['CIRCLE1', 'CIRCLE2', 'POINT1', 'POINT2']);
      expect(result.block.inputs?.CIRCLE1.block?.fields?.PROP_NAME).toBe('α');
      expect(result.block.inputs?.POINT2.block?.fields?.PROP_NAME).toBe('B');
    }
  });
  test('circle names avoid names already in the context', () => {
    const s: GeometryState = { ...state, objects: [...state.objects, { id: 'c', name: 'α', kind: 'Circle' }] };
    expect(circleRequest(s, 'A', 'B')?.circle).toBe('β');
  });
  test('every redesigned level has an authored dependency seed', () => {
    for (let n = 1; n <= 7; n++) expect(levelSeed('CenterInside', n)).toEqual([]);
    for (let n = 1; n <= 7; n++) expect(levelSeed('EuclidI1', n).length).toBeGreaterThan(0);
    for (let n = 1; n <= 11; n++) expect(levelSeed('Sidedness', n).length).toBeGreaterThan(0);
  });
  test('intersection lesson does not depict A or B as a circle center', () => {
    const seed = levelSeed('EuclidI1', 3);
    expect(seed).toContainEqual({ name: 'α', kind: 'circle', parents: ['$αCenter', 'B'] });
    expect(seed).toContainEqual({ name: 'β', kind: 'circle', parents: ['$βCenter', 'A'] });
    expect(seed).toContainEqual({ name: '$αCenter', kind: 'free', xy: [-1, 1], hidden: true });
    expect(seed).toContainEqual({ name: '$βCenter', kind: 'free', xy: [1, -1], hidden: true });
  });
  test('equal-radii lesson constrains C to alpha', () => {
    expect(levelSeed('EuclidI1', 5)).toContainEqual({
      name: 'C', kind: 'oncircle', parents: ['α'], xy: [-2, 4],
    });
  });
  test('detached and future blocks cannot create scene objects', () => {
    const circle = { type: 'euclid_construct_circle', fields: { CIRCLE: 'γ' } };
    expect(buildScene('EuclidI1', 1, state, { blocks: { blocks: [circle] } }).some(n => n.name === 'γ')).toBe(false);
    expect(buildScene('EuclidI1', 1, state, { blocks: { blocks: [{ type: 'lemma', inputs: { LEMMA_PROOF: { block: circle } } }] } }).some(n => n.name === 'γ')).toBe(false);
  });
  test('checked circles and intersections form a dependency graph and undo removes them', () => {
    const s: GeometryState = { objects: [...state.objects, { id: 'c', name: 'C', kind: 'Point' }, ...['α', 'β'].map(name => ({ id: name, name, kind: 'Circle' as const }))], relations: [
      ...state.relations,
      ...[['A', 'α'], ['B', 'β']].map(args => ({ hypId: args.join(''), hypName: args.join(''), kind: 'CenterCircle' as const, args })),
      ...[['B', 'α'], ['A', 'β'], ['C', 'α'], ['C', 'β']].map(args => ({ hypId: args.join(''), hypName: args.join(''), kind: 'OnCircle' as const, args })),
    ] };
    expect(buildScene('EuclidI1', 1, s)).toContainEqual({ name: 'C', kind: 'intersection', parents: ['α', 'β'], branch: 0, side: undefined });
    expect(buildScene('EuclidI1', 1, state).map(n => n.name)).toEqual(['A', 'B']);
  });
});
