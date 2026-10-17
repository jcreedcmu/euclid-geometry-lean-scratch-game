import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

namespace EuclidArithmetic

/-- An integer is even when it is twice an integer witness. -/
def IsEven (n : ℤ) : Prop := ∃ k : ℤ, 2 * k = n

/-- An integer is odd when it is one more than twice an integer witness. -/
def IsOdd (n : ℤ) : Prop := ∃ k : ℤ, 2 * k + 1 = n

open Lean Elab Tactic in
/-- Normalize the left side of an equality, retaining the goal for an explicit
`rfl` step. Ordinary `ring_nf` and `conv` also try to close the goal. -/
elab "ring_step" : tactic => withMainContext do
  let (target, proof) ← Conv.convert (← getMainTarget) do
    evalTactic (← `(conv| lhs))
    evalTactic (← `(conv| ring_nf))
  liftMetaTactic1 fun goal => goal.replaceTargetEq target proof

end EuclidArithmetic
