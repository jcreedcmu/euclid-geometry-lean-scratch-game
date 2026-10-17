# Curriculum

## Implemented vertical slice

### Your First Proofs (opening world)

1. **Six equals six** — drag `rfl` into the proof of `(6 : ℤ) = 6`.
2. **Use a named fact** — apply `h : 2 * 3 = n` to the matching goal.
3. **Calculate, then apply** — use `hn : n = 3` in `calc` to prove `2 * n = 6`, then apply the named fact.
4. **Supply a witness** — prove `∃ k : ℤ, 2 * k = 6` using `3`, `calc`, and `apply`.
5. **Six is even** — unfold `IsEven n := ∃ k : ℤ, 2 * k = n`, then use the witness and calculation.
6. **Introduce an arbitrary integer** — prove `∀ n : ℤ, 2 * n = 2 * n`
   with the `fix n` block followed by `rfl`.
7. **Specialize a general fact** — use `hf : ∀ x : ℤ, f x = x²` at `3`
   to prove `f 3 = 3²` for an unknown function `f`.
8. **Unpack an existence hypothesis** — given `h : ∃ l : ℤ, 2 * l = n`, choose `l` and its named fact `hl`, then use `l + 1` and `calc` to prove `∃ k : ℤ, 2 * k = n + 2`.
9. **Build an oddness witness** — given integers `n` and `l` with `hl : 2 * l = n`,
   unfold `IsOdd (n + 1)`, supply `l` as its witness, and use `calc` with `hl`.
10. **Even plus one is odd** — given `n : ℤ` and `hn : IsEven n`, combine witness extraction,
    `use`, and `calc` to prove `IsOdd (n + 1)`.

This world precedes The Center Is Inside, Euclid I.1, and Lines and Sidedness.
It has no diagram. Blocks unlock cumulatively; the boss introduces no new blocks.
`IsEven` and `IsOdd` are shared definitions in `EuclidArithmetic`, available to
both the authored Lean levels and the live player session.

This world introduces `calc` in Level 3 and reuses it for the arithmetic in
later witness proofs. The `ring` block is not available in this world.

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
