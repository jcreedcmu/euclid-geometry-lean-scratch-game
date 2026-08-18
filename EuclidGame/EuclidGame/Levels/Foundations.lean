import EuclidGame.Metadata

open EuclidGeometry

World "Foundations"
Title "Straightedge and Compass"

Introduction "
Learn how constructions add both a new object and named facts about it to the
Lean context.
"

Level 1
Title "Construct a circle"
Introduction "Construct a circle centered at A and passing through B."
Statement [IncidenceGeometry] (A B : Point) (hAB : A ≠ B) :
    ∃ α, CenterCircle A α ∧ OnCircle B α := by
  exact circle_of_ne hAB

Level 2
Title "Equal radii"
Introduction "Points on the same circle have equal distance from its center."
Statement [IncidenceGeometry] (A B C : Point) (α : Circle)
    (hAα : CenterCircle A α) (hBα : OnCircle B α) (hCα : OnCircle C α) :
    distance {A, B}ᵤ = distance {A, C}ᵤ := by
  exact distance_eq_of_oncircle hAα hBα hCα
