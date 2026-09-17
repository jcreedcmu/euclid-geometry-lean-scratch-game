import EuclidGame.Metadata

open EuclidGeometry

World "EuclidI1"
Title "Euclid I.1"

Introduction "
Given distinct points A and B, construct an equilateral triangle ABC using two
circles. Each construction names the object it creates and every fact it adds
to the context.
"

Level 1
Title "Boss: Euclid's Proposition I.1"
Introduction "
Construct the circle centered at A through B and the circle centered at B
through A. Their centers lie inside them, so prove that the circles intersect
and choose a common point C. Prove AC = AB and BC = AB from the radii, then
conclude that ABC is equilateral.
"
Statement [IncidenceGeometry] (A B : Point) (hAB : A ≠ B) : ∃ C, Equilateral A B C := by
  choose α hAα hBα using circle_of_ne (A := A) (B := B) (by
    first
    | apply hAB
    | apply Ne.symm hAB)
  choose β hBβ hAβ using circle_of_ne (A := B) (B := A) (by
    first
    | apply hAB
    | apply Ne.symm hAB)
  have hAinα : InCircle A α := inside_circle_of_center hAα
  have hBinβ : InCircle B β := inside_circle_of_center hBβ
  have hαβ : CirclesInter α β := circlesinter_of_inside_on_circle hBα hAβ
    hAinα hBinβ
  choose C hCα hCβ using point_of_circlesinter hαβ
  have hACAB : distance {A, C}ᵤ = distance {A, B}ᵤ := by
    simpa only [distance_comm] using distance_eq_of_oncircle hAα hCα hBα
  have hBCAB : distance {B, C}ᵤ = distance {A, B}ᵤ := by
    simpa only [distance_comm] using distance_eq_of_oncircle hBβ hCβ hAβ
  use C
  apply And.intro hACAB hBCAB

Conclusion "
The common point C lies on both circles. Their radii give AC = AB and BC = AB,
so ABC is equilateral.
"
