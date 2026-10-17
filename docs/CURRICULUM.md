# The Integer Game curriculum

## Implemented worlds

### Your First Proofs (12 levels)

1. **Six equals six** — use `rfl` to prove `(6 : ℤ) = 6`.
2. **Use a named fact** — apply a hypothesis matching the goal.
3. **Calculate, then apply** — prove `2 * n = 6` from `n = 3` with `calc`.
4. **Supply a witness** — prove `∃ k : ℤ, 2 * k = 6` with `use 3`.
5. **Six is even** — unfold `IsEven`, then provide witness `3`.
6. **Introduce an arbitrary integer** — use `fix n` to prove `∀ n : ℤ, 2 * n = 2 * n`.
7. **Specialize a general fact** — use a rule about every integer at `3`.
8. **Unpack an existence hypothesis** — use `choose` and adapt a witness for `n + 2`.
9. **Build an oddness witness** — from `2 * l = n`, prove `IsOdd (n - 3)` with witness `l - 2`.
10. **Even minus one is odd** — from `hn : IsEven n`, unfold at `hn`, choose its witness, and prove `IsOdd (n - 1)`.
11. **Assume an even number** — given `n : ℤ`, introduce the assumption in `IsEven n → IsOdd (n - 1)` with the new `assume` block.
12. **Big Boss: Every even integer minus one is odd** — prove `∀ n : ℤ, IsEven n → IsOdd (n - 1)` using `fix`, `assume`, `unfold` at the assumption, `choose`, `use`, and `calc`.

### Parity Practice (19 levels)

1. **An odd negative number** — `IsOdd (-1)`.
2. **Double anything** — `∀ n : ℤ, IsEven (2 * n)`.
3. **One beyond a double** — `∀ n : ℤ, IsOdd (2 * n + 1)`.
4. **One before a double** — `∀ n : ℤ, IsOdd (2 * n - 1)`.
5. **The machine at minus three** — specialize a square rule at `-3`.
6. **Move the input** — fix `n` and specialize a square rule at `n + 1`.
7. **A machine with even outputs** — specialize an existential rule at `5` and choose a witness.
8. **Any input you like** — combine `fix`, `specialize`, `choose`, and `use`.
9. **An even number's opposite** — `IsEven n → IsEven (-n)`.
10. **An odd number takes two steps** — `IsOdd n → IsOdd (n + 2)`.
11. **Even plus even** — `IsEven m → IsEven n → IsEven (m + n)`.
12. **Odd plus even** — `IsOdd m → IsEven n → IsOdd (m + n)`.
13. **Two odds make an even** — `IsOdd m → IsOdd n → IsEven (m + n)`.
14. **Even times anything** — an even factor makes the product even.
15. **Even times even, with a shortcut** — reuse the theorem from level 14.
16. **Even times odd** — reuse the same theorem.
17. **An odd number's opposite** — `IsOdd n → IsOdd (-n)`.
18. **Decode the odd product** — calculate the expansion of two odd factors.
19. **Big Boss: Odd times odd** — choose witnesses and prove their product is odd.

The first world ends with a proof about every even integer. The second world
practices negative integers, general rules, and parity of sums and products.
The even-product theorem unlocks as a reusable block in Parity Practice level 15.
All arithmetic uses integers; induction over natural indices is planned for a later world.
Every level has a saved Blockly solution checked against the live Lean prelude.
The geometry worlds follow Parity Practice.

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
