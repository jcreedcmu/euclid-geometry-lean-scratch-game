import EuclidGame.Metadata

open EuclidGeometry

World "EuclidI1"
Title "Euclid I.1"

Introduction "
Develop only the circle constructions and facts needed to construct an
equilateral triangle on a given segment.
"

Level 1
Title "Use a given circle"
Introduction "When the object requested by an existence goal is already in the context, choose it with `use`."
Statement [IncidenceGeometry] (A B : Point) (α : Circle)
    (hAα : CenterCircle A α) (hBα : OnCircle B α) :
    ∃ β, CenterCircle A β ∧ OnCircle B β := by
  apply Exists.intro α
  apply And.intro hAα hBα

Level 2
Title "Construct a circle"
Introduction "Two distinct points determine a circle centered at the first and passing through the second."
Statement [IncidenceGeometry] (A B : Point) (hAB : A ≠ B) :
    ∃ α, CenterCircle A α ∧ OnCircle B α := by
  apply circle_of_ne hAB

Level 3
Title "Recognize circle intersection"
Introduction "Reciprocal inside/on-circle witnesses show that two circles intersect."
Statement [IncidenceGeometry] (A B : Point) (α β : Circle)
    (hBα : OnCircle B α) (hAβ : OnCircle A β)
    (hAin : InCircle A α) (hBin : InCircle B β) : CirclesInter α β := by
  apply circlesInter_of_inside_on hBα hAβ hAin hBin

Level 4
Title "Choose a common point"
Introduction "Intersecting circles have a point lying on both circles."
Statement [IncidenceGeometry] (α β : Circle) (hαβ : CirclesInter α β) :
    ∃ C, OnCircle C α ∧ OnCircle C β := by
  apply point_of_circlesinter hαβ

Level 5
Title "Radii of one circle are equal"
Introduction "Two points on a circle are equally distant from its center."
Statement [IncidenceGeometry] (A B C : Point) (α : Circle)
    (hAα : CenterCircle A α) (hBα : OnCircle B α) (hCα : OnCircle C α) :
    distance {A, C}ᵤ = distance {A, B}ᵤ := by
  apply distance_eq_of_oncircle hAα hCα hBα

Level 6
Title "Recognize an equilateral triangle"
Introduction "Two equal-side facts are exactly what is needed to conclude that a triangle is equilateral."
Statement [IncidenceGeometry] (A B C : Point)
    (hACAB : distance {A, C}ᵤ = distance {A, B}ᵤ)
    (hBCBA : distance {B, C}ᵤ = distance {B, A}ᵤ) : Equilateral A B C := by
  apply And.intro hACAB hBCBA

Level 7
Title "Big Boss: Euclid's Proposition I.1"
Introduction "
Construct the two circles, prove that they intersect, choose a common point C,
prove AC = AB and BC = BA from the radii, and conclude that ABC is equilateral.
"
Statement [IncidenceGeometry] (A B : Point) (hAB : A ≠ B) : ∃ C, Equilateral A B C := by
  choose α hAα hBα using circle_of_ne (A := A) (B := B) hAB
  choose β hBβ hAβ using circle_of_ne (A := B) (B := A) hAB.symm
  have hαβ : CirclesInter α β := circlesInter_of_inside_on hBα hAβ
    (center_inside hAα hBα) (center_inside hBβ hAβ)
  choose C hCα hCβ using point_of_circlesinter hαβ
  have hACAB : distance {A, C}ᵤ = distance {A, B}ᵤ := by
    simpa only [distance_comm] using distance_eq_of_oncircle hAα hCα hBα
  have hBCBA : distance {B, C}ᵤ = distance {B, A}ᵤ := by
    simpa only [distance_comm] using distance_eq_of_oncircle hBβ hCβ hAβ
  use C
  apply And.intro hACAB hBCBA

Conclusion "The common point C lies on both circles; equal radii make ABC equilateral."
