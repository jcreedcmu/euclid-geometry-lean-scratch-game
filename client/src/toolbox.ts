import * as blockly from 'blockly';
import { noArgTactics } from './tacticData';

/*
Adapted from https://github.com/aneilmac/blockly-plugin-lean under the Apache 2.0 license
*/

type ShadowBlock = {
  type: string;
  fields?: Record<string, string>;
};

type BlockItem = {
  kind: 'block';
  type: string;
  id?: string;
  fields?: Record<string, string>;
  inputs?: Record<string, { shadow?: ShadowBlock; block?: ShadowBlock }>;
};
type CategoryItem = {
  kind: 'category';
  name: string;
  contents: BlockItem[];
  cssconfig?: {
    row?: string;
    label?: string;
  };
};

const LeanTacticsCategory: CategoryItem = {
  kind: 'category',
  name: 'Proof',
  cssconfig: {
    row: 'blocklyToolboxCategory tutorial-tactics-category-row',
    label: 'blocklyToolboxCategoryLabel tutorial-tactics-category-label',
  },
  contents: [
    {
      kind: 'block',
      type: 'tactic_unfold',
      inputs: { ARG: { shadow: { type: 'prop', fields: { PROP_NAME: 'h' } } } },
    },
    {
      kind: 'block',
      type: 'tactic_calc',
    },
    {
      kind: 'block',
      type: 'tactic_intro',
    },
    {
      kind: 'block',
      type: 'tactic_fix',
    },
    {
      kind: 'block',
      type: 'tactic_assume',
    },
    {
      kind: 'block',
      type: 'tactic_use',
      id: 'tutorial-toolbox-use',
    },
    {
      kind: 'block',
      type: 'tactic_rewrite',
    },
    {
      kind: 'block',
      type: 'tactic_apply',
      id: 'tutorial-toolbox-apply',
    },
    {
      kind: 'block',
      type: 'tactic_specialize',
    },
    {
      kind: 'block',
      type: 'tactic_choose',
    },
    {
      kind: 'block',
      type: 'tactic_at',
    },
    {
      kind: 'block',
      type: 'tactic_constructor',
    },
    {
      kind: 'block',
      type: 'tactic_have',
    },
    {
      kind: 'block',
      type: 'tactic_show',
    },
    {
      kind: 'block',
      type: 'tactic_conv',
    },
    {
      kind: 'block',
      type: 'tactic_sorry',
    },
    {
      kind: 'block',
      type: 'tactic_other',
    },
    // Blocks added on the clean branch that the curated order above did
    // not yet account for. They stay registered so levels that use them
    // (e.g. refl/ring_nf in the tutorial world) keep working.
    {
      kind: 'block',
      type: 'tactic_refl',
    },
    {
      kind: 'block',
      type: 'tactic_ring_step',
    },
    {
      kind: 'block',
      type: 'tactic_ring_nf',
    },
    {
      kind: 'block',
      type: 'tactic_simp',
    },
    {
      kind: 'block',
      type: 'tactic_conclude',
    },
    {
      kind: 'block',
      type: 'tactic_rewrite_at',
    },
    {
      kind: 'block',
      type: 'tactic_transform',
    },
    {
      kind: 'block',
      type: 'tactic_exact',
    },
    // Corpus-coverage tactic vocabulary (see TOOLBOX_COVERAGE.md).
    {
      kind: 'block',
      type: 'tactic_change',
      inputs: { ARG: { shadow: { type: 'prop', fields: { PROP_NAME: 'h' } } } },
    },
    {
      kind: 'block',
      type: 'tactic_exact_mod_cast',
      inputs: { ARG: { shadow: { type: 'prop', fields: { PROP_NAME: 'h' } } } },
    },
    {
      kind: 'block',
      type: 'tactic_by_cases',
      inputs: { PROP: { shadow: { type: 'prop', fields: { PROP_NAME: 'P' } } } },
    },
    {
      kind: 'block',
      type: 'tactic_by_contra',
    },
    {
      kind: 'block',
      type: 'tactic_let',
      inputs: { VALUE: { shadow: { type: 'prop', fields: { PROP_NAME: 'e' } } } },
    },
    {
      kind: 'block',
      type: 'tactic_set',
      inputs: { VALUE: { shadow: { type: 'prop', fields: { PROP_NAME: 'e' } } } },
    },
    {
      kind: 'block',
      type: 'tactic_clear',
    },
    // No-arg family (literal closers + plain no-arg), generated from the same list.
    ...noArgTactics.map((t) => ({ kind: 'block' as const, type: `tactic_${t.name}` })),
  ],
};

const EuclidDistanceCategory: CategoryItem = {
  kind: 'category',
  name: 'Distance',
  contents: [
    { kind: 'block', type: 'euclid_distance' },
    { kind: 'block', type: 'euclid_dist_self' },
    { kind: 'block', type: 'euclid_dist_pos', inputs: {
      DISTANCE: { block: { type: 'euclid_distance' } },
    } },
  ],
};

const EuclidCirclesCategory: CategoryItem = {
  kind: 'category',
  name: 'Circles',
  contents: [
    { kind: 'block', type: 'euclid_construct_circle' },
    { kind: 'block', type: 'euclid_center_inside' },
    { kind: 'block', type: 'euclid_equal_radii' },
    { kind: 'block', type: 'euclid_inside_dist' },
    { kind: 'block', type: 'euclid_radius_pos', inputs: {
      DISTANCE: { block: { type: 'euclid_distance' } },
    } },
  ],
};

const EuclidLinesCategory: CategoryItem = {
  kind: 'category',
  name: 'Lines',
  contents: [
    { kind: 'block', type: 'euclid_construct_line' },
    { kind: 'block', type: 'euclid_centers_line' },
  ],
};

const EuclidIntersectionsCategory: CategoryItem = {
  kind: 'category',
  name: 'Intersections',
  contents: [
    { kind: 'block', type: 'euclid_circle_intersection' },
    { kind: 'block', type: 'euclid_circles_intersect' },
    { kind: 'block', type: 'euclid_intersection_rule' },
    { kind: 'block', type: 'euclid_choose_triangle_vertex' },
    { kind: 'block', type: 'euclid_intersection_same_side' },
  ],
};

const EuclidSidednessCategory: CategoryItem = {
  kind: 'category',
  name: 'Sidedness',
  contents: [
    { kind: 'block', type: 'euclid_same_side' },
    { kind: 'block', type: 'euclid_off_line_same_side' },
    { kind: 'block', type: 'euclid_point_off_line' },
    { kind: 'block', type: 'euclid_opposite_sides' },
    { kind: 'block', type: 'euclid_point_opposite_side' },
    { kind: 'block', type: 'euclid_opposite_same_side' },
  ],
};

const EuclidTrianglesCategory: CategoryItem = {
  kind: 'category',
  name: 'Triangles',
  contents: [{ kind: 'block', type: 'euclid_finish_equilateral' }],
};

const LeanVariableCategory: CategoryItem = {
  kind: 'category',
  name: 'Variables',
  contents: [
    {
      kind: 'block',
      type: 'prop_declaration',
    },
  ]
};

const LeanValueCategory: CategoryItem = {
  kind: 'category',
  name: 'Values',
  contents: [
    {
      kind: 'block',
      type: 'term_zero',
    },
    {
      kind: 'block',
      type: 'prop',
    },
  ],
};

const LeanDefinitionsCategory: CategoryItem = {
  kind: 'category',
  name: 'Definitions',
  contents: [
    { kind: 'block', type: 'prop', fields: { PROP_NAME: 'FunLimAt' } },
    { kind: 'block', type: 'prop', fields: { PROP_NAME: 'FunCont' } },
    { kind: 'block', type: 'prop', fields: { PROP_NAME: 'SeqLim' } },
  ],
};

const LeanTheoremsCategory: CategoryItem = {
  kind: 'category',
  name: 'Theorems',
  contents: [
    { kind: 'block', type: 'term_even_neg' },
    { kind: 'block', type: 'term_odd_neg' },
    { kind: 'block', type: 'term_odd_plus_even' },
    { kind: 'block', type: 'term_odd_plus_odd' },
    { kind: 'block', type: 'term_even_mul' },
    {
      kind: 'block',
      type: 'term_archprop',
    },
  ],
};

const allCategories: CategoryItem[] = [
  LeanTacticsCategory,
  EuclidDistanceCategory,
  EuclidCirclesCategory,
  EuclidLinesCategory,
  EuclidIntersectionsCategory,
  EuclidSidednessCategory,
  EuclidTrianglesCategory,
  LeanTheoremsCategory,
  LeanDefinitionsCategory,
  LeanVariableCategory,
  LeanValueCategory,
];

export const toolbox: blockly.utils.toolbox.ToolboxDefinition = {
  kind: 'categoryToolbox',
  contents: allCategories,
};

/**
 * Create a filtered toolbox containing only the specified block types.
 * Categories with no matching blocks are omitted.
 */
export function filterToolbox(allowedBlocks: string[]): blockly.utils.toolbox.ToolboxDefinition {
  const allowedSet = new Set(allowedBlocks);

  // Named definition presets reuse the generic `prop` block type. Granting
  // Values must not also reveal unrelated definitions such as FunLimAt.
  const filteredCategories = allCategories
    .map(category => ({
      ...category,
      contents: category.contents.filter(block =>
        category !== LeanDefinitionsCategory && allowedSet.has(block.type))
    }))
    .filter(category => category.contents.length > 0);

  return {
    kind: 'categoryToolbox',
    contents: filteredCategories,
  };
}
