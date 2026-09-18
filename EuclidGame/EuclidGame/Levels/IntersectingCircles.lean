import EuclidGame.Metadata

open EuclidGeometry

World "IntersectingCircles"
Title "Intersecting Circles"

Introduction "
Build the centers line, learn strict same-side and opposite-side relations, and
construct the two common points of intersecting circles on opposite sides.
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
Title "Recognize circle intersection"
Introduction "Reciprocal inside/on-circle witnesses show that two circles intersect."
Statement [IncidenceGeometry] (A B : Point) (α β : Circle)
    (hBα : OnCircle B α) (hAβ : OnCircle A β)
    (hAin : InCircle A α) (hBin : InCircle B β) : CirclesInter α β := by
  apply circlesInter_of_inside_on hBα hAβ hAin hBin

Level 4
Title "Construct a line"
Introduction "A line can be constructed through any two specified points; they need not be distinct."
Statement [IncidenceGeometry] (A B : Point) :
    ∃ L, OnLine A L ∧ OnLine B L := by
  apply line_of_pts A B

Level 5
Title "Unpack a construction"
Introduction "Use `choose` to name an object and the facts supplied by an existential construction."
Statement [IncidenceGeometry] (A B : Point) :
    ∃ L, OnLine A L ∧ OnLine B L := by
  choose L hAL hBL using line_of_pts A B
  apply Exists.intro L
  apply And.intro hAL hBL

Level 6
Title "The centers line"
Introduction "Package the line through two distinct circle centers into the predicate `CentersLine`."
Statement [IncidenceGeometry] (A B : Point) (α β : Circle)
    (hAB : A ≠ B) (hAα : CenterCircle A α) (hBβ : CenterCircle B β) :
    ∃ L, CentersLine L α β := by
  choose L hAL hBL using line_of_pts A B
  apply Exists.intro L
  unfold CentersLine
  apply Exists.intro A
  apply Exists.intro B
  apply And.intro hAB
  apply And.intro hAα
  apply And.intro hBβ
  apply And.intro hAL hBL

Level 7
Title "Same side of a line"
Introduction "`SameSide P Q L` means that P and Q lie strictly on the same side of L."
Statement [IncidenceGeometry] (P Q : Point) (L : Line)
    (hPQ : SameSide P Q L) : SameSide P Q L := by
  apply hPQ

Level 8
Title "Same-side points are off the line"
Introduction "A point lying strictly on one side of a line cannot lie on the line."
Statement [IncidenceGeometry] (P Q : Point) (L : Line)
    (hPQ : SameSide P Q L) : ¬OnLine P L := by
  apply not_onLine_of_sameSide hPQ

Level 9
Title "Choose a point off a line"
Introduction "Every line has points away from it."
Statement [IncidenceGeometry] (L : Line) : ∃ P, ¬OnLine P L := by
  apply point_off_line L

Level 10
Title "Choose an intersection on one side"
Introduction "Given a reference point off the centers line, choose the common point on its side."
Statement [IncidenceGeometry] (P : Point) (L : Line) (α β : Circle)
    (hCenters : CentersLine L α β) (hP : ¬OnLine P L)
    (hαβ : CirclesInter α β) :
    ∃ C, OnCircle C α ∧ OnCircle C β ∧ SameSide C P L := by
  apply intersection_on_same_side hCenters hP hαβ

Level 11
Title "Opposite sides"
Introduction "`OppositeSides P Q L` records that both points are off L and are not on the same side."
Statement [IncidenceGeometry] (P Q : Point) (L : Line)
    (hPQ : OppositeSides P Q L) : ¬OnLine P L ∧ ¬OnLine Q L := by
  apply And.intro hPQ.1 hPQ.2.1

Level 12
Title "Choose the opposite side"
Introduction "Given a point off a line, construct another point strictly on the opposite side."
Statement [IncidenceGeometry] (P : Point) (L : Line) (hP : ¬OnLine P L) :
    ∃ Q, OppositeSides P Q L := by
  apply point_on_opposite_side hP

Level 13
Title "Move within one side"
Introduction "If P is opposite Q, every point on Q's side is also opposite P."
Statement [IncidenceGeometry] (P Q R : Point) (L : Line)
    (hPQ : OppositeSides P Q L) (hRQ : SameSide R Q L) : OppositeSides P R L := by
  apply oppositeSides_of_opposite_sameSide hPQ hRQ

Level 14
Title "Big Boss: The two opposite intersections"
Introduction "Construct the two common points on opposite sides of the centers line using only the rules already learned."
Statement [IncidenceGeometry] (L : Line) (α β : Circle)
    (hCenters : CentersLine L α β) (hαβ : CirclesInter α β) :
    ∃ C D, OnCircle C α ∧ OnCircle C β ∧ OnCircle D α ∧
      OnCircle D β ∧ OppositeSides C D L := by
  choose P hP using point_off_line L
  choose C hCα hCβ hCP using intersection_on_same_side hCenters hP hαβ
  have hC : ¬OnLine C L := not_onLine_of_sameSide hCP
  choose Q hCQ using point_on_opposite_side hC
  choose D hDα hDβ hDQ using
    intersection_on_same_side hCenters hCQ.2.1 hαβ
  have hCD : OppositeSides C D L :=
    oppositeSides_of_opposite_sameSide hCQ hDQ
  apply Exists.intro C
  apply Exists.intro D
  apply And.intro hCα
  apply And.intro hCβ
  apply And.intro hDα
  apply And.intro hDβ hCD

Conclusion "The two constructed common points lie strictly on opposite sides of the line through the circle centers."
