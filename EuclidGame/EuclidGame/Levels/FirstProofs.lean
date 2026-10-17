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
Title "Calculate, then finish"
Introduction "Prove that 2 × 3 = 6. Add `ring`, then `rfl`. In this world, the `ring` block normalizes the left side and leaves the equality for you to finish. Its Lean code is `ring_step`; ordinary Lean `ring` also finishes equalities automatically. On this particular example, Lean can also compute the multiplication with `rfl` alone."
Statement : (2 : ℤ) * 3 = 6 := by
  ring_step
  rfl

Level 3
Title "Supply a witness"
Introduction "The symbol ∃ means ‘there exists’. To prove ∃ k : ℤ, 2 * k = 6, provide an integer witness. Drag a term from Values, change it to `3`, and plug it into `use`. The remaining goal is 2 * 3 = 6; finish with `ring` and `rfl`."
Statement : ∃ k : ℤ, 2 * k = 6 := by
  use 3
  ring_step
  rfl

Level 4
Title "Six is even"
Introduction "We define `IsEven n` to mean ∃ k : ℤ, 2 * k = n. Prove `IsEven 6`. Use `unfold` with a term containing `IsEven` to reveal the definition, then supply witness `3` and finish as before."
Statement : IsEven 6 := by
  unfold IsEven
  use 3
  ring_step
  rfl

Level 5
Title "Use a named fact"
Introduction "You are given an integer n and a named fact h : 2 * 3 = n. This fact is exactly the goal. Drag h from the context into the `apply` block. A fact is evidence you can reuse."
Statement (n : ℤ) (h : 2 * 3 = n) : 2 * 3 = n := by
  apply h

Level 6
Title "Introduce an arbitrary integer"
Introduction "The goal begins ∀ n : ℤ: prove the statement for every integer. Use `intro n` to name an arbitrary integer. The remaining goal is 2 * n = 2 * n, so finish with `rfl`."
Statement : ∀ n : ℤ, 2 * n = 2 * n := by
  intro n
  rfl

Level 7
Title "Specialize a general fact"
Introduction "The fact h works for every integer k. Use `specialize` with h and argument `3` to replace it with its instance at 3. Then `apply h`. Compare the directions: intro names an arbitrary object in a universal goal; specialize supplies a particular object to a universal hypothesis."
Statement (h : ∀ k : ℤ, 2 * k = k * 2) : (2 : ℤ) * 3 = 3 * 2 := by
  specialize h 3
  apply h

Level 8
Title "Unpack an evenness witness"
Introduction "Knowing h : IsEven n means some integer k satisfies 2 * k = n. Use `choose`, fill its two name fields with `k` and `hk`, and put h in its ‘using’ socket. This exposes k and hk : 2 * k = n. Supply k with `use`, then `apply hk`. Use supplies a witness to a goal; choose extracts a witness and its named fact from a hypothesis."
Statement (n : ℤ) (h : IsEven n) : ∃ k : ℤ, 2 * k = n := by
  choose k hk using h
  use k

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
