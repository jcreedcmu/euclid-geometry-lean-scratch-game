import EuclidGame.Metadata

open EuclidGeometry

World "Foundations"
Title "Straightedge and Compass"

Introduction "
Learn how constructions add both a new object and named facts about it to the
Lean context.
"

Level 1
Title "Use what you know"
Introduction "The line and both incidence facts are already known. Use them explicitly to supply the object and facts requested by the goal."
Statement [IncidenceGeometry] (A B : Point) (l : Line)
    (hAl : OnLine A l) (hBl : OnLine B l) :
    ∃ l, OnLine A l ∧ OnLine B l := by
  exact ⟨l, hAl, hBl⟩

Level 2
Title "Draw a line"
Introduction "Draw a line through A and B, name each incidence fact, then finish using those facts by name."
Statement [IncidenceGeometry] (A B : Point) :
    ∃ l, OnLine A l ∧ OnLine B l := by
  exact line_of_pts A B

Level 3
Title "Construct a circle"
Introduction "Construct a circle centered at A and passing through B."
Statement [IncidenceGeometry] (A B : Point) (hAB : A ≠ B) :
    ∃ α, CenterCircle A α ∧ OnCircle B α := by
  exact circle_of_ne hAB

Level 4
Title "Equal radii"
Introduction "Points on the same circle have equal distance from its center."
Statement [IncidenceGeometry] (A B C : Point) (α : Circle)
    (hAα : CenterCircle A α) (hBα : OnCircle B α) (hCα : OnCircle C α) :
    distance {A, B}ᵤ = distance {A, C}ᵤ := by
  exact distance_eq_of_oncircle hAα hBα hCα

Level 5
Title "Make two circles intersect"
Introduction "A is inside α and on β, while B is on α and inside β. Use these reciprocal witnesses to show that the circles intersect."
Statement [IncidenceGeometry] (A B : Point) (α β : Circle)
    (hAinα : InCircle A α) (hAβ : OnCircle A β)
    (hBα : OnCircle B α) (hBinβ : InCircle B β) :
    CirclesInter α β := by
  exact circlesinter_of_inside_on_circle hBα hAβ hAinα hBinβ
