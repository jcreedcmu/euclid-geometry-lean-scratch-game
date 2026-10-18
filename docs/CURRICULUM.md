# The Integer Game curriculum

## Implemented worlds

### First Proofs (12 levels)

1. **Applying the reflexive property of equality** — given the object `n : ℤ` and assumption `hn : IsEven n`, use `rfl` to prove `3 * n + 1 = 3 * n + 1`.
2. **When a hypothesis matches the goal, `apply` it** — apply a hypothesis matching the goal.
3. **Calculate, then apply** — prove `2 * n = 6` from `n = 3` with `calc`.
4. **Existential generalization: For an existential quantifier in the goal, say which witness to `use`** — prove `∃ k : ℤ, 2 * k = 6` with `use 3`.
5. **Unfold a definition** — unfold `IsEven`, then provide witness `3`.
6. **Universal generalization: For a universal quantifier in the goal, `fix` (and name) an arbitrary  term** — use `fix n` to prove `∀ n : ℤ, 2 * n = 2 * n`.
7. **Existential instantiation: When a hypothesis starts with an existential quantifier, `choose` a witness** — use `choose` and adapt a witness for `n + 2`.
8. **Universal instantiation: for a universal quantifier in a hypothesis, `specialize` to a particular term** — use a rule about every integer at `3`.
9. **New definition: `IsOdd`** — from `2 * l = n`, prove `IsOdd (n - 3)` with witness `l - 2`.
10. **Even minus one is odd** — from `hn : IsEven n`, unfold at `hn`, choose its witness, and prove `IsOdd (n - 1)`.
11. **Implication introduction: If the goal is P→Q, then `assume` P (and give a name to this hypothesis), and the goal will become Q** — given `n : ℤ`, introduce the assumption in `IsEven n → IsOdd (n - 1)` with the new `assume` block.
12. **Big Boss: Every even integer minus one is odd** — prove `∀ n : ℤ, IsEven n → IsOdd (n - 1)` using `fix`, `assume`, `unfold` at the assumption, `choose`, `use`, and `calc`.

### Parity World (12 levels)

1. **Odd plus three** — `∀ n, IsOdd n → IsEven (n + 3)`; the earlier boss is now a warmup.
2. **An even number's opposite** — build a negated witness; `EvenNeg` becomes a curated theorem card afterward.
3. **An odd number's opposite** — correct the negated witness by one; `OddNeg` becomes a card afterward.
4. **Two evens make an even** — introduce two variables and assumptions, then choose two witnesses; `EvensSum` is selected as a theorem card.
5. **Odd plus even** — adapt the two-witness proof; `OddPlusEven` is selected for later use.
6. **Two odds make an even** — handle the two extra ones; `OddPlusOdd` is selected for later use.
7. **Recover the missing odd** — reason backwards from an even sum and one odd summand.
8. **A useful intermediate fact** — introduce the `Have` block to name an even sum, then combine `OddPlusOdd` and `OddPlusEven`.
9. **Odd minus odd** — choose two oddness witnesses and use their difference as an evenness witness.
10. **Even times anything** — prove the absorbing product rule; `EvenMul` becomes a card afterward.
11. **An odd square, minus one** — find a direct witness and verify the expansion with `Calc`.
12. **Big Boss: Odd times odd** — choose witnesses and build the product witness.

The first world ends with a proof about every even integer. Parity World
practices negative integers, general rules, and parity of sums and products.
Finishing a level never automatically adds a theorem card; each card above is
an explicit curriculum choice. The opening worlds do not expose a Rewrite block.
All arithmetic uses integers; induction over natural indices is planned for a later world.
Every level has a saved Blockly solution checked against the live Lean prelude.
The geometry worlds follow Parity World.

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
