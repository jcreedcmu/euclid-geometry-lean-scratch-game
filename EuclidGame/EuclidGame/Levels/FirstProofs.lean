import EuclidGame.Metadata
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Use

open EuclidArithmetic

set_option linter.unusedVariables false

World "FirstProofs"
Title "First Proofs"

Introduction "Twelve puzzles lead from a simple equality to a proof about every even integer. Learn to fix a variable, assume a fact, choose a witness, and calculate with it."

Level 1
Title "Applying the reflexive property of equality"
Introduction "The object n is an integer. The assumption hn says n is even. Your goal is 3 * n + 1 = 3 * n + 1. Both sides are identical, so drag `rfl` into Proof. You do not need to use every assumption."
Statement (n : ℤ) (hn : IsEven n) : 3 * n + 1 = 3 * n + 1 := by
  rfl

Level 2
Title "When a hypothesis matches the goal, `apply` it"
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
Title "Existential generalization: For an existential quantifier in the goal, say which witness to `use`"
Introduction "The symbol ∃ means ‘there exists’. To prove ∃ k : ℤ, 2 * k = 6, provide an integer witness. Drag a term from Values, change it to `3`, and plug it into `use`. Then use `calc` to establish 2 * 3 = 6 and apply the named fact."
Statement : ∃ k : ℤ, 2 * k = 6 := by
  use 3
  have h : (2 : ℤ) * 3 = 6 := by norm_num
  apply h

Level 5
Title "Unfold a definition"
Introduction "We define `IsEven n` to mean ∃ k : ℤ, 2 * k = n. Prove `IsEven 6`. Use `unfold` to reveal the definition, supply witness `3`, then use `calc` and `apply` as before."
Statement : IsEven 6 := by
  unfold IsEven
  use 3
  have h : (2 : ℤ) * 3 = 6 := by norm_num
  apply h

Level 6
Title "Universal generalization: For a universal quantifier in the goal, `fix` (and name) an arbitrary  term"
Introduction "The goal begins with ∀ n : ℤ, meaning you must prove the statement for every integer. Use `fix n` to name an arbitrary integer. The remaining goal is 2 * n = 2 * n, so finish with `rfl`."
Statement : ∀ n : ℤ, 2 * n = 2 * n := by
  intro n
  rfl

Level 7
Title "Existential instantiation: When a hypothesis starts with an existential quantifier, `choose` a witness"
Introduction "The hypothesis h says that some integer l satisfies 2 * l = n. Use `choose` on h to name that witness l and its equation hl. Supply l + 1 with `use`. In `calc`, show 2 * (l + 1) = 2 * l + 2, then n + 2 using hl. Apply the resulting fact."
Statement (n : ℤ) (h : ∃ l : ℤ, 2 * l = n) : ∃ k : ℤ, 2 * k = n + 2 := by
  choose l hl using h
  use l + 1
  have hcalc : 2 * (l + 1) = n + 2 := by
    calc
      2 * (l + 1) = 2 * l + 2 := by ring
      _ = n + 2 := by rw [hl]
  apply hcalc

Level 8
Title "Universal instantiation: for a universal quantifier in a hypothesis, `specialize` to a particular term"
Introduction "The function f is unknown, but hf tells you that f x = x² for every integer x. Put hf and 3 into the two `specialize` inputs, then apply the resulting fact to prove f 3 = 3²."
Statement (f : ℤ → ℤ) (hf : ∀ x : ℤ, f x = x ^ 2) : f 3 = 3 ^ 2 := by
  specialize hf 3
  apply hf

Level 9
Title "New definition: `IsOdd`"
Introduction "We define `IsOdd m` to mean ∃ k : ℤ, 2 * k + 1 = m. Here n and l are integers, and hl says 2 * l = n. To prove that n - 3 is odd, find a witness two less than l. Unfold IsOdd, use l - 2, then use `calc` with hl to establish 2 * (l - 2) + 1 = n - 3. Apply the named calculation."
Statement (n l : ℤ) (hl : 2 * l = n) : IsOdd (n - 3) := by
  unfold IsOdd
  use l - 2
  have hcalc := (calc
    2 * (l - 2) + 1 = n - 3 := by rw [← hl]; ring)
  apply hcalc

Level 10
Title "Taking action `at` a hypothesis (such as `unfolding` a definition)"
Introduction "You are given an integer n and hn : IsEven n. Put `unfold IsEven` inside the new `At` block and set its hypothesis to hn. This reveals hn : ∃ k : ℤ, 2 * k = n. Use `choose` to name k and hk, unfold IsOdd in the goal, and supply k - 1. Use `calc` with hk to establish 2 * (k - 1) + 1 = n - 1, then apply the named calculation."
Statement (n : ℤ) (hn : IsEven n) : IsOdd (n - 1) := by
  unfold IsEven at hn
  choose k hk using hn
  unfold IsOdd
  use k - 1
  have hcalc := (calc
    2 * (k - 1) + 1 = n - 1 := by rw [← hk]; ring)
  apply hcalc

Conclusion "Subtracting one from an evenness witness for n gives an oddness witness for n - 1. The next two challenges add `assume` and `fix`."

Level 11
Title "Implication introduction: If the goal is P→Q, then `assume` P (and give a name to this hypothesis), and the goal will become Q"
Introduction "You are given an integer n. To prove IsEven n → IsOdd (n - 1), drag the new `assume` hint from the goal and name the assumption h. Then choose its evenness witness and build an oddness witness for n - 1."
Statement (n : ℤ) : IsEven n → IsOdd (n - 1) := by
  intro h
  choose k hk using h
  unfold IsOdd
  use k - 1
  have hcalc := (calc
    2 * (k - 1) + 1 = n - 1 := by rw [← hk]; ring)
  apply hcalc

Level 12
Title "Big Boss: Every even integer minus one is odd"
Introduction "Prove the statement for every integer n. Fix n, assume h : IsEven n, unfold IsEven at h, choose k and hk, unfold IsOdd, use k - 1, then calculate with hk and apply the result."
Statement : ∀ n : ℤ, IsEven n → IsOdd (n - 1) := by
  intro n
  intro h
  unfold IsEven at h
  choose k hk using h
  unfold IsOdd
  use k - 1
  have hcalc := (calc
    2 * (k - 1) + 1 = n - 1 := by rw [← hk]; ring)
  apply hcalc

Conclusion "For any even integer n, subtracting one gives an odd integer. You have combined fix, assume, unfold at, choose, use, calc, and apply."
