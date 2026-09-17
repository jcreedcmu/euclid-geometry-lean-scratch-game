import EuclidGame.Metadata

open EuclidGeometry

World "CenterInside"
Title "The Center Is Inside"

Introduction "
Construct circles, learn how distance describes their interiors, and prove
that the center of every genuine circle lies inside it.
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
Introduction "Two distinct points determine a circle centered at the first and passing through the second. Distinctness is needed because a circle has positive radius."
Statement [IncidenceGeometry] (A B : Point) (hAB : A ≠ B) :
    ∃ α, CenterCircle A α ∧ OnCircle B α := by
  apply circle_of_ne hAB

Level 3
Title "Distance to oneself"
Introduction "The distance from a point to itself is zero."
Statement [IncidenceGeometry] (P : Point) : distance {P, P}ᵤ = 0 := by
  apply dist_self P

Level 4
Title "Distinct points have positive distance"
Introduction "Distinct points are separated by a positive distance."
Statement [IncidenceGeometry] (P Q : Point) (hPQ : P ≠ Q) :
    0 < distance {P, Q}ᵤ := by
  apply dist_pos_of_ne hPQ

Level 5
Title "Compare two distances"
Introduction "Rewrite a familiar expression into a simpler one: distance(A,A) = 0 < distance(A,B)."
Statement [IncidenceGeometry] (A B : Point) (hAB : A ≠ B) :
    distance {A, A}ᵤ < distance {A, B}ᵤ := by
  rw [dist_self]
  apply dist_pos_of_ne hAB

Level 6
Title "Closer than the radius"
Introduction "A point closer to the center than a point on the circle lies inside the circle."
Statement [IncidenceGeometry] (A B C : Point) (α : Circle)
    (hAα : CenterCircle A α) (hBα : OnCircle B α)
    (hC : distance {A, C}ᵤ < distance {A, B}ᵤ) : InCircle C α := by
  apply inside_of_dist_lt hAα hBα hC

Level 7
Title "Radii are positive"
Introduction "Every circle has positive radius, so a circle is genuinely nondegenerate."
Statement [IncidenceGeometry] (A B : Point) (α : Circle)
    (hAα : CenterCircle A α) (hBα : OnCircle B α) :
    0 < distance {A, B}ᵤ := by
  apply radius_pos hAα hBα

Level 8
Title "Big Boss: The center is inside"
Introduction "Combine distance to oneself, positivity of the radius, and the inside criterion. No new rule is introduced here."
Statement [IncidenceGeometry] (A B : Point) (α : Circle)
    (hAα : CenterCircle A α) (hBα : OnCircle B α) : InCircle A α := by
  apply inside_of_dist_lt hAα hBα
  rw [dist_self]
  apply radius_pos hAα hBα

Conclusion "The center has distance zero from itself, while the radius is positive; therefore the center lies inside the circle."
