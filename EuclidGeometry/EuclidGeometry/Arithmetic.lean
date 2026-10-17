import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Use

namespace EuclidArithmetic

/-- An integer is even when it is twice an integer witness. -/
def IsEven (n : ℤ) : Prop := ∃ k : ℤ, 2 * k = n

/-- An integer is odd when it is one more than twice an integer witness. -/
def IsOdd (n : ℤ) : Prop := ∃ k : ℤ, 2 * k + 1 = n

/-- Negating an even integer preserves evenness. -/
theorem EvenNeg {n : ℤ} (hn : IsEven n) : IsEven (-n) := by
  choose a ha using hn
  unfold IsEven
  use -a <;> (rw [← ha]; ring)

/-- Negating an odd integer preserves oddness. -/
theorem OddNeg {n : ℤ} (hn : IsOdd n) : IsOdd (-n) := by
  choose a ha using hn
  unfold IsOdd
  use -a - 1 <;> (rw [← ha]; ring)

/-- The sum of two even integers is even. -/
theorem EvensSum {m n : ℤ} (hm : IsEven m) (hn : IsEven n) : IsEven (m + n) := by
  choose a ha using hm
  choose b hb using hn
  unfold IsEven
  use a + b <;> (rw [← ha, ← hb]; ring)

/-- An odd integer plus an even integer is odd. -/
theorem OddPlusEven {m n : ℤ} (hm : IsOdd m) (hn : IsEven n) : IsOdd (m + n) := by
  choose a ha using hm
  choose b hb using hn
  unfold IsOdd
  use a + b <;> (rw [← ha, ← hb]; ring)

/-- Two odd integers have an even sum. -/
theorem OddPlusOdd {m n : ℤ} (hm : IsOdd m) (hn : IsOdd n) : IsEven (m + n) := by
  choose a ha using hm
  choose b hb using hn
  unfold IsEven
  use a + b + 1 <;> (rw [← ha, ← hb]; ring)

/-- An even integer times any integer is even. -/
theorem even_mul {m n : ℤ} (hm : IsEven m) : IsEven (m * n) := by
  choose a ha using hm
  unfold IsEven
  use a * n <;> (rw [← ha]; ring)

open Lean Elab Tactic in
/-- Normalize the left side of an equality, retaining the goal for an explicit
`rfl` step. Ordinary `ring_nf` and `conv` also try to close the goal. -/
elab "ring_step" : tactic => withMainContext do
  let (target, proof) ← Conv.convert (← getMainTarget) do
    evalTactic (← `(conv| lhs))
    evalTactic (← `(conv| ring_nf))
  liftMetaTactic1 fun goal => goal.replaceTargetEq target proof

end EuclidArithmetic
