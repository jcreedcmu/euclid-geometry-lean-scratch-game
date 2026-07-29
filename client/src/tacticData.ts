/**
 * Data-driven definitions for the many near-identical **no-arg** tactic blocks
 * (literal closers plus plain no-argument tactics). One entry here drives all
 * three layers with no per-tactic boilerplate:
 *   - `blocks.ts` maps each entry to a block definition,
 *   - `toolbox.ts` maps each entry to a palette entry,
 *   - `workspaceToLean.ts` emits the bare tactic name for any `tactic_<name>`
 *     whose type is in {@link noArgTacticTypes}.
 *
 * The block `type` is always `tactic_<name>` and the emitted Lean is `<name>`,
 * so adding a no-arg tactic is a single line below. Kept free of any `blockly`
 * import so `workspaceToLean` (and its tests) can depend on it.
 */
export type NoArgTactic = {
  /** Lean tactic name; also the block-type suffix (`tactic_<name>`). */
  name: string;
  /** Display label; defaults to `name`. */
  msg?: string;
  tooltip: string;
};

export const noArgTactics: NoArgTactic[] = [
  // Literal closers (kept alongside the `conclude` block; see TOOLBOX_COVERAGE.md).
  { name: 'bound', tooltip: 'bound closes routine inequalities.' },
  { name: 'linarith', tooltip: 'linarith closes goals by linear arithmetic over ordered fields.' },
  { name: 'ring', tooltip: 'ring proves equalities in commutative (semi)rings.' },
  { name: 'field_simp', tooltip: 'field_simp clears denominators.' },
  { name: 'norm_num', tooltip: 'norm_num evaluates and closes numeric goals.' },
  { name: 'norm_cast', tooltip: 'norm_cast normalizes coercions between number types.' },
  { name: 'positivity', tooltip: 'positivity proves positivity and nonnegativity goals.' },
  // Plain no-arg tactics.
  { name: 'split_ands', tooltip: 'split_ands splits a conjunction goal into one goal per conjunct.' },
  { name: 'push_neg', tooltip: 'push_neg pushes negations inward.' },
  { name: 'push_cast', tooltip: 'push_cast pushes coercions toward the leaves.' },
  { name: 'contradiction', tooltip: 'contradiction closes a goal from contradictory hypotheses.' },
  { name: 'exfalso', tooltip: 'exfalso replaces the goal with False.' },
  { name: 'congr', tooltip: 'congr reduces an equality goal to congruence subgoals.' },
  { name: 'left', tooltip: 'left proves the left disjunct of an `∨` goal.' },
  { name: 'right', tooltip: 'right proves the right disjunct of an `∨` goal.' },
];

/** Block types handled by the shared no-arg codegen path. */
export const noArgTacticTypes = new Set(noArgTactics.map((t) => `tactic_${t.name}`));
