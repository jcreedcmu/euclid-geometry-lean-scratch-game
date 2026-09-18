import { filterToolbox } from '../src/toolbox';

type Category = { name: string; contents: Array<{ type: string }> };
const categories = (allowed: string[]) =>
  ((filterToolbox(allowed) as { contents: unknown[] }).contents ?? []) as Category[];

describe('topic toolbox organization', () => {
  test('groups proof language separately from mathematical topics', () => {
    const result = categories([
      'tactic_apply', 'euclid_distance', 'euclid_dist_pos',
      'euclid_construct_circle', 'euclid_construct_line',
      'euclid_intersection_rule', 'euclid_same_side',
      'euclid_finish_equilateral',
    ]);
    expect(result.map(category => category.name)).toEqual([
      'Proof', 'Distance', 'Circles', 'Lines',
      'Intersections', 'Sidedness', 'Triangles',
    ]);
    expect(result.find(category => category.name === 'Distance')?.contents.map(block => block.type))
      .toEqual(['euclid_distance', 'euclid_dist_pos']);
  });

  test('does not display topics before one of their blocks is unlocked', () => {
    expect(categories(['tactic_apply']).map(category => category.name)).toEqual(['Proof']);
    expect(categories(['euclid_dist_self']).map(category => category.name)).toEqual(['Distance']);
  });
});
