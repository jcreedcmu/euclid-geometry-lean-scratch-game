import EuclidGame.Metadata

open EuclidGeometry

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
Statement [IncidenceGeometry] (A B : Point) (hAB : A ≠ B) : ∃ C, Equilateral A B C := by
  rcases circle_of_ne hAB with ⟨α, hAα, hBα⟩
  rcases circle_of_ne hAB.symm with ⟨β, hBβ, hAβ⟩
  have hαβ : CirclesInter α β := circlesinter_of_inside_on_circle hBα hAβ
    (inside_circle_of_center hAα) (inside_circle_of_center hBβ)
  rcases oppside_of_circlesinter hAα hBβ hαβ with
    ⟨C, D, l, hAl, hBl, hCα, hCβ, hDα, hDβ, hCDl⟩
  have hABAC : distance {A, B}ᵤ = distance {A, C}ᵤ :=
    distance_eq_of_oncircle hAα hBα hCα
  have hBCBA : distance {B, C}ᵤ = distance {B, A}ᵤ :=
    distance_eq_of_oncircle hBβ hCβ hAβ
  exact ⟨C, eq_tri_of_distance_online hAB hAl hBl hCDl hABAC hBCBA⟩

Conclusion "
The construction is complete. The picture illustrated one realization; the
named hypotheses and Lean proof establish that the triangle is equilateral.
"
