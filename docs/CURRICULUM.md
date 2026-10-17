# The Integer Game curriculum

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
   unfold `IsOdd (n - 3)`, supply `l - 2` as its witness, and use `calc` with `hl`.
10. **Even minus one is odd** — given `n : ℤ` and `hn : IsEven n`, use the new `At` block
    to unfold `IsEven` in `hn`, then combine witness extraction, `use`, and `calc`
    to prove `IsOdd (n - 1)` using witness `k - 1` when `2 * k = n`.

11. **Assume an even number** — given `n : ℤ`, prove `IsEven n → IsOdd (n - 1)` by introducing the assumption with the new `assume h` block, then choosing and adapting its witness.
12. **An odd negative number** — `IsOdd (-1)`.
13. **Double anything** — `∀ n : ℤ, IsEven (2 * n)`.
14. **One beyond a double** — `∀ n : ℤ, IsOdd (2 * n + 1)`.
15. **One before a double** — `∀ n : ℤ, IsOdd (2 * n - 1)`.
16. **The machine at minus three** — `(f : ℤ → ℤ) (hf : ∀ x : ℤ, f x = x ^ 2) : f (-3) = 9`.
17. **Move the input** — `(f : ℤ → ℤ) (hf : ∀ x : ℤ, f x = x ^ 2) : ∀ n : ℤ, f (n + 1) = (n + 1) ^ 2`.
18. **A machine with even outputs** — `(f : ℤ → ℤ) (h : ∀ x : ℤ, ∃ a : ℤ, 2 * a = f x) : IsEven (f 5)`.
19. **Any input you like** — `(f : ℤ → ℤ) (h : ∀ x : ℤ, ∃ a : ℤ, 2 * a = f x) : ∀ n : ℤ, IsEven (f (n - 1))`.
20. **An even number's opposite** — `(n : ℤ) (hn : IsEven n) : IsEven (-n)`.
21. **An odd number takes two steps** — `(n : ℤ) (hn : IsOdd n) : IsOdd (n + 2)`.
22. **Even plus even** — `(m n : ℤ) (hm : IsEven m) (hn : IsEven n) : IsEven (m + n)`.
23. **Odd plus even** — `(m n : ℤ) (hm : IsOdd m) (hn : IsEven n) : IsOdd (m + n)`.
24. **Two odds make an even** — `(m n : ℤ) (hm : IsOdd m) (hn : IsOdd n) : IsEven (m + n)`.
25. **Even times anything** — `(m n : ℤ) (hm : IsEven m) : IsEven (m * n)`.
26. **Even times even, with a shortcut** — `(m n : ℤ) (hm : IsEven m) (hn : IsEven n) : IsEven (m * n)`.
27. **Even times odd** — `(m n : ℤ) (hm : IsEven m) (hn : IsOdd n) : IsEven (m * n)`.
28. **An odd number's opposite** — `(n : ℤ) (hn : IsOdd n) : IsOdd (-n)`.
29. **Decode the odd product** — `∀ a b : ℤ, 2 * (2 * a * b + a + b) + 1 = (2 * a + 1) * (2 * b + 1)`.
30. **Big Boss: Odd times odd** — `(m n : ℤ) (hm : IsOdd m) (hn : IsOdd n) : IsOdd (m * n)`.

Levels 1–10 retain their identifiers and progress. Level 10 is now a checkpoint;
level 30 is the final boss. Level 11 introduces assumptions; levels 12–15 explore negative integers and arbitrary
witnesses, 16–19 combine specialization with fix, choose, and use, and 20–30
build the parity rules. The even-product theorem unlocks at level 26, after the
student proves it in level 25. Levels 26–27 contain an unnecessary second parity
hypothesis so students can discover how a general theorem saves work.

All arithmetic remains over integers, including subtraction at zero and below.
Later challenges offer mathematical clues rather than a complete witness.
Every level has a saved solution. Validation uses the same Lean prelude as the
live client, including the calc justification tactic.

Induction is planned for a later world: nonnegative integers, using a natural
index internally and retaining integer arithmetic. No induction levels are
implemented in this expansion.

The existing geometry worlds remain available after this world.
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
