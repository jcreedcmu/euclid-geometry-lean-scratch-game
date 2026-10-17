import EuclidGeometry

/-!
Hidden matching for the geometry game's `apply` and `calc` blocks.

Inspired by Vladimir Sedlacek's `perm` / `length_nf` in
SyntheticEuclid4/tactics.lean (Apache-2.0), which sorts free-variable names.
Here Lean's ordered simplifier provides a consistent expression order, also
for compound point terms and binders. The geometric normalization uses only
the explicitly listed symmetries. If applying a fact still fails, the public
tactic also tries `exact_mod_cast` to bridge numeric types. Existing local
facts and the student's block expressions are not rewritten.
-/

namespace EuclidGameTactic
open Lean Meta Elab Tactic

private def applyModuloGeometry (goal : MVarId) (proof : Expr) : MetaM (List MVarId) := do
  let saved ← saveState
  try
    return ← goal.apply proof
  catch originalError =>
    saved.restore
    try
      let rules : List Name := [``EuclidGeometry.pointPair_comm,
        ``EuclidGeometry.distance_comm, ``IncidenceGeometry.length_symm]
      let ctx ← Simp.mkContext
        (config := { zeta := false, zetaDelta := false })
        (simpTheorems := #[← rules.foldlM (·.addConst ·) {}])
        (congrTheorems := ← getSimpCongrTheorems)
      let type ← inferType proof
      let (normalized, _) ← simp type ctx
      let some (proof', _) ← applySimpResult goal proof type normalized (mayCloseGoal := false)
        | throw originalError
      let (some goal', _) ← simpTarget goal ctx (mayCloseGoal := false)
        | throw originalError
      goal'.apply proof'
    catch _ =>
      saved.restore
      throw originalError

/-- Ordinary apply first; retry modulo proved unordered-endpoint symmetries. -/
elab "geometry_apply_core " t:term : tactic =>
  evalApplyLikeTactic applyModuloGeometry t

/-- If applying a fact fails, also accept its numerically cast equivalent. -/
macro "geometry_apply " t:term : tactic =>
  `(tactic| first | geometry_apply_core $t | exact_mod_cast $t)

/-- Used only inside a calc justification's local proof context. -/
macro "geometry_normalize" : tactic =>
  `(tactic| simp only [EuclidGeometry.pointPair_comm,
    EuclidGeometry.distance_comm, IncidenceGeometry.length_symm] at *)

end EuclidGameTactic
