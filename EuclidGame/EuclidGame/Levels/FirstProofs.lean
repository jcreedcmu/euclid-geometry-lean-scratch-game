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
Introduction "You are given an integer n and a named fact h : 2 * 3 = n. This fact is exactly the goal. Drag h from the context into the `apply` block. A fact is evidence you can reuse."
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
Introduction "The goal begins ∀ n : ℤ: prove the statement for every integer. Use `fix n` to name an arbitrary integer. The remaining goal is 2 * n = 2 * n, so finish with `rfl`."
Statement : ∀ n : ℤ, 2 * n = 2 * n := by
  intro n
  rfl

Level 7
Title "Specialize a general fact"
Introduction "The function f is unknown, but hf tells you that f x = x² for every integer x. Specialize hf at 3, then apply the resulting fact to prove f 3 = 3². Arithmetic alone cannot determine the value of f."
Statement (f : ℤ → ℤ) (hf : ∀ x : ℤ, f x = x ^ 2) : f 3 = 3 ^ 2 := by
  specialize hf 3
  apply hf

Level 8
Title "Unpack an evenness witness"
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
Introduction "We define `IsOdd m` to mean ∃ k : ℤ, 2 * k + 1 = m. Here k and hk : 2 * k = n are already given. Unfold IsOdd and use k. The remaining goal is 2 * k + 1 = n + 1. Rewrite with hk from left to right, replacing 2 * k by n, then finish with rfl."
Statement (n k : ℤ) (hk : 2 * k = n) : IsOdd (n + 1) := by
  unfold IsOdd
  use k
  rewrite [hk]
  rfl

Level 10
Title "Big Boss: Even plus one is odd"
Introduction "Prove that for every integer n, if n is even then n + 1 is odd. Use `intro n` for the arbitrary integer. Intro also handles an implication: `intro h` names the assumption that n is even. Extract k and hk from h with choose, unfold IsOdd, and supply the same witness k. Rewrite with hk and finish. No new block is needed."
Statement : ∀ n : ℤ, IsEven n → IsOdd (n + 1) := by
  intro n
  intro h
  choose k hk using h
  unfold IsOdd
  use k
  rewrite [hk]
  rfl

Conclusion "An evenness witness n = 2k is also an oddness witness for n + 1 = 2k + 1. These same proof moves will let you introduce geometric objects, unpack constructions, and reuse named facts."
