import EuclidGame.Metadata

open IncidenceGeometry

World "EuclidI1"
Title "Euclid I.1"

Introduction "
Construct an equilateral triangle on a given segment. Each construction names
the object it creates and every fact it adds to the context.
"

Level 1
Title "Two circles"
Statement [IncidenceGeometry] (A B : Point) (hAB : A ≠ B) :
    ∃ α β, CenterCircle A α ∧ OnCircle B α ∧ CenterCircle B β ∧ OnCircle A β := by
  rcases circle_of_ne hAB with ⟨α, hAα, hBα⟩
  rcases circle_of_ne hAB.symm with ⟨β, hBβ, hAβ⟩
  exact ⟨α, β, hAα, hBα, hBβ, hAβ⟩

Level 2
Title "Boss: construct an equilateral triangle"
Introduction "
Use two circles and their intersection to construct the point C. Deduce the
equal sides from the named circle facts, then finish Euclid's first proposition.
"
Statement [IncidenceGeometry] (A B : Point) (hAB : A ≠ B) : ∃ C, eq_tri A B C := by
  rcases circle_of_ne hAB with ⟨α, hAα, hBα⟩
  rcases circle_of_ne hAB.symm with ⟨β, hBβ, hAβ⟩
  have hαβ : CirclesInter α β := circlesinter_of_inside_on_circle hBα hAβ
    (inside_circle_of_center hAα) (inside_circle_of_center hBβ)
  rcases diffside_of_circlesinter hAα hBβ hαβ with
    ⟨C, D, L, hAL, hBL, hCα, hCβ, hDα, hDβ, hCDL⟩
  have hABAC : length A B = length A C := length_eq_of_oncircle hAα hBα hCα
  have hBCBA : length B C = length B A := length_eq_of_oncircle hBβ hCβ hAβ
  exact ⟨C, eq_tri_of_length_online hAB hAL hBL hCDL.1 hABAC hBCBA⟩

Conclusion "
The construction is complete. The picture illustrated one realization; the
named hypotheses and Lean proof establish that the triangle is equilateral.
"
