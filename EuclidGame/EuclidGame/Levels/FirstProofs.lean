import EuclidGame.Metadata
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Use

open EuclidArithmetic

World "FirstProofs"
Title "Your First Proofs"

Introduction "Learn the proof blocks with integers before using them to construct geometry. Every block produces Lean code, and every fact you introduce has a name."

Level 1
Title "Six equals six"
Introduction "The goal says that 6 equals itself. Open Proof and drag the `rfl` block into the theorem. Reflexivity proves an equality whose two sides are the same."
Statement : (6 : ℤ) = 6 := by
  rfl

Level 2
Title "Use a named fact"
Introduction "You are given an integer n and a named fact h : 2 * 3 = n. This fact is exactly the goal. Put h in the `apply` block. A fact is evidence you can reuse."
Statement (n : ℤ) (h : 2 * 3 = n) : 2 * 3 = n := by
  apply h

Level 3
Title "Calculate, then apply"
Introduction "You know hn : n = 3 and need to prove 2 * n = 6. Use `calc` to record the goal as a named fact h, then `apply h`. Work out which fact from the context justifies the calculation."
Statement (n : ℤ) (hn : n = 3) : 2 * n = 6 := by
  have h : 2 * n = 6 := by
    calc
      2 * n = 2 * 3 := by rw [hn]
      _ = 6 := by norm_num
  apply h

Level 4
Title "Supply a witness"
Introduction "The symbol ∃ means ‘there exists’. To prove ∃ k : ℤ, 2 * k = 6, provide an integer witness. Drag a term from Values, change it to `3`, and plug it into `use`. Then use `calc` to establish 2 * 3 = 6 and apply the named fact."
Statement : ∃ k : ℤ, 2 * k = 6 := by
  use 3
  have h : (2 : ℤ) * 3 = 6 := by norm_num
  apply h

Level 5
Title "Six is even"
Introduction "We define `IsEven n` to mean ∃ k : ℤ, 2 * k = n. Prove `IsEven 6`. Use `unfold` to reveal the definition, supply witness `3`, then use `calc` and `apply` as before."
Statement : IsEven 6 := by
  unfold IsEven
  use 3
  have h : (2 : ℤ) * 3 = 6 := by norm_num
  apply h

Level 6
Title "Introduce an arbitrary integer"
Introduction "The goal begins with ∀ n : ℤ, meaning you must prove the statement for every integer. Use `fix n` to name an arbitrary integer. The remaining goal is 2 * n = 2 * n, so finish with `rfl`."
Statement : ∀ n : ℤ, 2 * n = 2 * n := by
  intro n
  rfl

Level 7
Title "Specialize a general fact"
Introduction "The function f is unknown, but hf tells you that f x = x² for every integer x. Put hf and 3 into the two `specialize` inputs, then apply the resulting fact to prove f 3 = 3²."
Statement (f : ℤ → ℤ) (hf : ∀ x : ℤ, f x = x ^ 2) : f 3 = 3 ^ 2 := by
  specialize hf 3
  apply hf

Level 8
Title "Unpack an existence hypothesis"
Introduction "The hypothesis h says that some integer l satisfies 2 * l = n. Use `choose` on h to name that witness l and its equation hl. Supply l + 1 with `use`. In `calc`, show 2 * (l + 1) = 2 * l + 2, then n + 2 using hl. Apply the resulting fact."
Statement (n : ℤ) (h : ∃ l : ℤ, 2 * l = n) : ∃ k : ℤ, 2 * k = n + 2 := by
  choose l hl using h
  use l + 1
  have hcalc : 2 * (l + 1) = n + 2 := by
    calc
      2 * (l + 1) = 2 * l + 2 := by ring
      _ = n + 2 := by rw [hl]
  apply hcalc

Level 9
Title "Build an oddness witness"
Introduction "We define `IsOdd m` to mean ∃ k : ℤ, 2 * k + 1 = m. Here n and l are integers, and hl says 2 * l = n. The k in the definition is a bound placeholder, not a given integer; use l as its witness. Unfold IsOdd, use l, then use `calc` with hl to establish 2 * l + 1 = n + 1. Apply the named calculation."
Statement (n l : ℤ) (hl : 2 * l = n) : IsOdd (n + 1) := by
  unfold IsOdd
  use l
  have hcalc := (calc
    2 * l + 1 = n + 1 := by simpa only [hl])
  apply hcalc

Level 10
Title "Big Boss: Even plus one is odd"
Introduction "You are given an integer n and hn : IsEven n. Because IsEven n means an evenness witness exists, `choose` can unpack hn directly into k and hk. Unfold IsOdd and supply k. Use `calc` with hk to establish 2 * k + 1 = n + 1, then apply the named calculation. No new block is needed."
Statement (n : ℤ) (hn : IsEven n) : IsOdd (n + 1) := by
  choose k hk using hn
  unfold IsOdd
  use k
  have hcalc := (calc
    2 * k + 1 = n + 1 := by simpa only [hk])
  apply hcalc

Conclusion "An evenness witness n = 2k is also an oddness witness for n + 1 = 2k + 1. These same proof moves will let you construct geometric objects, unpack constructions, and reuse named facts."
