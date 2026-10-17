import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Use

namespace EuclidArithmetic

/-- An integer is even when it is twice an integer witness. -/
def IsEven (n : ℤ) : Prop := ∃ k : ℤ, 2 * k = n

/-- An integer is odd when it is one more than twice an integer witness. -/
def IsOdd (n : ℤ) : Prop := ∃ k : ℤ, 2 * k + 1 = n

/-- The rule earned in Integer Game level 25, available in the toolbox from 26. -/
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
