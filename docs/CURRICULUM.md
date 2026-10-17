# Curriculum

## Implemented vertical slice

### Your First Proofs (opening world)

1. **Six equals six** — drag `rfl` into the proof of `(6 : ℤ) = 6`.
2. **Calculate, then finish** — normalize `2 * 3 = 6` with `ring`, then `rfl`.
3. **Supply a witness** — prove `∃ k : ℤ, 2 * k = 6` using `3`.
4. **Six is even** — unfold `IsEven n := ∃ k : ℤ, 2 * k = n`.
5. **Use a named fact** — apply a hypothesis that matches the goal.
6. **Introduce an arbitrary integer** — prove `∀ n : ℤ, 2 * n = 2 * n`
   with `intro n` followed by `rfl`.
7. **Specialize a general fact** — instantiate a universal hypothesis at `3`.
8. **Unpack an evenness witness** — choose `k` and its named fact `hk` from `h`.
9. **Build an oddness witness** — unfold `IsOdd m := ∃ k : ℤ, 2 * k + 1 = m`,
   supply a given witness, and rewrite with its equation.
10. **Even plus one is odd** — use `intro` also for an implication, then combine witness extraction, use,
    and rewriting to prove `∀ n : ℤ, IsEven n → IsOdd (n + 1)`.

This world precedes The Center Is Inside, Euclid I.1, and Lines and Sidedness.
It has no diagram. Blocks unlock cumulatively; the boss introduces no new blocks.
`IsEven` and `IsOdd` are shared definitions in `EuclidArithmetic`, available to
both the authored Lean levels and the live player session.

The opening world's `ring` block emits `ring_step`, a checked conversion using
`ring_nf` on the equality's left side that deliberately retains the resulting
goal. Standard `ring_nf` closes the numerical example automatically. The lesson
also acknowledges that `rfl` alone can compute this particular product.
Existing `ring` blocks elsewhere retain their original `ring_nf` semantics.

### Straightedge and Compass

1. **Construct a circle** — an existence theorem introduces one object and two
   explicitly named facts.
2. **Equal radii** — a named deduction is obtained from a named center fact and
   two named incidence facts.

### Euclid I.1

1. **Big Boss: Euclid's Proposition I.1** — construct two circles, establish their
   intersection, choose a common point, prove `AC = AB` and `BC = BA` from
   equal radii, and conclude that `ABC` is equilateral.

## Recommended next worlds

1. **Logic workshop** — focused levels for witnesses, conjunctions, cases, and
   rewriting using geometric statements.
2. **Segments and extension** — line through two points, betweenness, and
   extending a segment, culminating in Euclid I.2 and I.3.
3. **Congruent triangles** — expose SAS and SSS first as friendly blocks, then
   reveal their Lean theorem names; use I.4 and I.8 as boss levels.
4. **Angles and isosceles triangles** — vertical angles and I.5/I.6.
5. **Parallel constructions** — propositions leading to I.27–I.31.

Each concept should progress through three representations:

```text
friendly geometry phrase → explicit geometry theorem → ordinary Lean apply
```

## Authoring rule

Every new object and every reusable fact gets a visible, editable name. Defaults
should be generated from the participating objects (`hCα`, `hACAB`, and so on).
Levels should reward arguments from hypotheses, and diagrams should sometimes
permit alternate layouts so students cannot safely infer facts from appearance.

Points use capital Roman letters, lines lower-case Roman letters, and circles
lower-case Greek letters. Symmetric relations use unordered point pairs, so a
level must never teach endpoint-swapping lemmas as proof bureaucracy.

## Interaction roadmap

- Hover synchronization among a block, Lean hypothesis, and diagram objects.
- Click a diagram object to inspect all named known facts about it.
- Use selected objects to filter applicable construction and theorem blocks.
- Optional redraw/random seed control to demonstrate underdetermined pictures.
- Expandable advanced outputs on construction blocks.
- A gradual toggle from friendly block captions to generated Lean source.
