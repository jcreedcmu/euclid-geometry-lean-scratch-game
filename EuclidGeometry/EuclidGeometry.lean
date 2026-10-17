import SyntheticEuclid4
import EuclidGeometry.Arithmetic
import Mathlib.Data.Sym.Sym2

/-!
# Euclid game's order-independent geometry vocabulary

SyntheticEuclid4 is the authoritative implementation layer.  This module is
the student-facing façade: whenever the mathematics is symmetric, its public
arguments use an unordered pair rather than making students remember an
arbitrary order.

Object-name convention in this API and in the game:

* points: capital Roman letters (`A`, `B`, `C`);
* lines: lower-case Roman letters (`l`, `m`, `n`);
* circles: lower-case Greek letters (`α`, `β`, `γ`).
-/

namespace EuclidGeometry

variable [IncidenceGeometry]

abbrev Point := IncidenceGeometry.Point
abbrev Line := IncidenceGeometry.Line
abbrev Circle := IncidenceGeometry.Circle

abbrev OnLine := IncidenceGeometry.OnLine
abbrev OnCircle := IncidenceGeometry.OnCircle
abbrev InCircle := IncidenceGeometry.InCircle
abbrev CenterCircle := IncidenceGeometry.CenterCircle
abbrev CirclesInter := IncidenceGeometry.CirclesInter

/-- An unordered pair of points.  It is a quotient by endpoint exchange. -/
abbrev PointPair := Sym2 Point

/-- Construct the unordered pair containing `A` and `B`. -/
def pointPair (A B : Point) : PointPair := s(A, B)

/-- Student-facing notation for an unordered pair of points. -/
notation "{" A ", " B "}ᵤ" => pointPair A B

theorem pointPair_comm (A B : Point) : {A, B}ᵤ = {B, A}ᵤ :=
  Sym2.eq_swap

/-- Two points are on opposite sides of a line.  The points are unordered. -/
def OppSide (l : Line) : PointPair → Prop :=
  Sym2.lift ⟨fun A B => diffside A B l, fun _A _B =>
    propext ⟨diffside_symm, diffside_symm⟩⟩

/-- Two points are on the same side of a line. -/
abbrev SameSide := IncidenceGeometry.SameSide

/-- Order-independent same-side relation retained for the façade's pair API. -/
def SameSidePair (l : Line) : PointPair → Prop :=
  Sym2.lift ⟨fun A B => IncidenceGeometry.SameSide A B l, fun _A _B =>
    propext ⟨IncidenceGeometry.sameside_symm, IncidenceGeometry.sameside_symm⟩⟩

/-- `Between B ends` says that `B` lies between the unordered endpoints. -/
def Between (B : Point) : PointPair → Prop :=
  Sym2.lift ⟨fun A C => IncidenceGeometry.B A B C, fun _A _C =>
    propext ⟨IncidenceGeometry.B_symm, IncidenceGeometry.B_symm⟩⟩

/-- The length of an unordered segment. -/
def distance : PointPair → ℝ :=
  Sym2.lift ⟨IncidenceGeometry.length, IncidenceGeometry.length_symm⟩

/-- The simple notion of equilateral used in the first version of Euclid I.1:
both new sides have the same length as the given base. -/
def Equilateral (A B C : Point) : Prop :=
  distance {A, C}ᵤ = distance {A, B}ᵤ ∧
  distance {B, C}ᵤ = distance {B, A}ᵤ

/-- The (non-oriented) angle at `B` between two unordered ray points. -/
def angleAt (B : Point) : PointPair → ℝ :=
  Sym2.lift ⟨fun A C => IncidenceGeometry.angle A B C, fun A C =>
    IncidenceGeometry.angle_symm A B C⟩

@[simp] theorem oppSide_pair (l : Line) (A B : Point) :
    OppSide l {A, B}ᵤ ↔ diffside A B l := Iff.rfl

@[simp] theorem sameSide_pair (l : Line) (A B : Point) :
    SameSidePair l {A, B}ᵤ ↔ SameSide A B l := Iff.rfl

@[simp] theorem between_pair (A B C : Point) :
    Between B {A, C}ᵤ ↔ IncidenceGeometry.B A B C := Iff.rfl

@[simp] theorem distance_pair (A B : Point) :
    distance {A, B}ᵤ = IncidenceGeometry.length A B := rfl

@[simp] theorem angleAt_pair (A B C : Point) :
    angleAt B {A, C}ᵤ = IncidenceGeometry.angle A B C := rfl

theorem oppSide_comm (l : Line) (A B : Point) :
    OppSide l {A, B}ᵤ ↔ OppSide l {B, A}ᵤ := by
  rw [pointPair_comm A B]

theorem sameSide_comm (l : Line) (A B : Point) :
    SameSidePair l {A, B}ᵤ ↔ SameSidePair l {B, A}ᵤ := by
  rw [pointPair_comm A B]

theorem between_ends_comm (A B C : Point) :
    Between B {A, C}ᵤ ↔ Between B {C, A}ᵤ := by
  rw [pointPair_comm A C]

theorem distance_comm (A B : Point) : distance {A, B}ᵤ = distance {B, A}ᵤ := by
  rw [pointPair_comm A B]

/-- Draw a line through two points and name both incidence facts. -/
theorem line_of_pts (A B : Point) : ∃ l, OnLine A l ∧ OnLine B l :=
  IncidenceGeometry.line_of_pts A B

/-- Construct a circle with a named center and a named point on it. -/
theorem circle_of_ne {A B : Point} (hAB : A ≠ B) :
    ∃ α, CenterCircle A α ∧ OnCircle B α :=
  IncidenceGeometry.circle_of_ne hAB

/-- The distance from a point to itself is zero. -/
theorem dist_self (P : Point) : distance {P, P}ᵤ = 0 := by
  simpa only [distance_pair] using
    (IncidenceGeometry.length_eq_zero_iff.mpr (rfl : P = P))

/-- Distinct points have positive distance. -/
theorem dist_pos_of_ne {P Q : Point} (hPQ : P ≠ Q) :
    0 < distance {P, Q}ᵤ := by
  simpa only [distance_pair] using len_pos_of_nq hPQ

/-- A point closer to the center than a point on the circle is inside. -/
theorem inside_of_dist_lt {A B C : Point} {α : Circle}
    (hAα : CenterCircle A α) (hBα : OnCircle B α)
    (hC : distance {A, C}ᵤ < distance {A, B}ᵤ) : InCircle C α := by
  apply (IncidenceGeometry.in_circle_iff_length_lt hAα hBα).mp
  simpa only [distance_pair] using hC

/-- Every genuine circle has positive radius. -/
theorem radius_pos {A B : Point} {α : Circle}
    (hAα : CenterCircle A α) (hBα : OnCircle B α) :
    0 < distance {A, B}ᵤ := by
  have hAinα : InCircle A α := IncidenceGeometry.inside_circle_of_center hAα
  have hAB : A ≠ B := by
    intro h
    subst B
    exact (IncidenceGeometry.not_on_circle_of_inside hAinα) hBα
  exact dist_pos_of_ne hAB

/-- The center is strictly inside any circle with a named point on it. -/
theorem center_inside {A B : Point} {α : Circle}
    (hAα : CenterCircle A α) (hBα : OnCircle B α) : InCircle A α := by
  apply inside_of_dist_lt hAα hBα
  rw [dist_self]
  exact radius_pos hAα hBα

theorem inside_circle_of_center {A : Point} {α : Circle}
    (hAα : CenterCircle A α) : InCircle A α :=
  IncidenceGeometry.inside_circle_of_center hAα

theorem circlesinter_of_inside_on_circle {A B : Point} {α β : Circle}
    (hBα : OnCircle B α) (hAβ : OnCircle A β)
    (hAinα : InCircle A α) (hBinβ : InCircle B β) : CirclesInter α β :=
  IncidenceGeometry.circlesinter_of_inside_on_circle hBα hAβ hAinα hBinβ

/-- Reciprocal inside/on-circle witnesses force two circles to intersect. -/
theorem circlesInter_of_inside_on {A B : Point} {α β : Circle}
    (hBα : OnCircle B α) (hAβ : OnCircle A β)
    (hAinα : InCircle A α) (hBinβ : InCircle B β) : CirclesInter α β :=
  circlesinter_of_inside_on_circle hBα hAβ hAinα hBinβ

/-- `L` is the line through the distinct centers of `α` and `β`. -/
def CentersLine (L : Line) (α β : Circle) : Prop :=
  ∃ A B, A ≠ B ∧ CenterCircle A α ∧ CenterCircle B β ∧
    OnLine A L ∧ OnLine B L

/-- Strict opposite-sidedness, including the fact that both points are off `L`. -/
def OppositeSides (P Q : Point) (L : Line) : Prop :=
  ¬OnLine P L ∧ ¬OnLine Q L ∧ ¬SameSide P Q L

theorem not_onLine_of_sameSide {P Q : Point} {L : Line}
    (hPQ : SameSide P Q L) : ¬OnLine P L :=
  IncidenceGeometry.not_online_of_sameside hPQ

theorem point_off_line (L : Line) : ∃ P, ¬OnLine P L :=
  not_online_of_line L

theorem intersection_on_same_side {P : Point} {L : Line} {α β : Circle}
    (hCenters : CentersLine L α β) (hP : ¬OnLine P L)
    (hαβ : CirclesInter α β) :
    ∃ C, OnCircle C α ∧ OnCircle C β ∧ SameSide C P L := by
  rcases hCenters with ⟨A, B, _hAB, hAα, hBβ, hAL, hBL⟩
  rcases IncidenceGeometry.pt_sameside_of_circlesinter hAL hBL hP hAα hBβ hαβ with
    ⟨C, hCP, hCα, hCβ⟩
  exact ⟨C, hCα, hCβ, hCP⟩

theorem point_on_opposite_side {P : Point} {L : Line}
    (hP : ¬OnLine P L) : ∃ Q, OppositeSides P Q L := by
  rcases IncidenceGeometry.diffside_of_not_online hP with ⟨Q, hQ, hPQ⟩
  exact ⟨Q, hP, hQ, hPQ⟩

theorem oppositeSides_of_opposite_sameSide {P Q R : Point} {L : Line}
    (hPQ : OppositeSides P Q L) (hRQ : SameSide R Q L) :
    OppositeSides P R L := by
  change diffside P Q L at hPQ
  change diffside P R L
  exact diffside_symm
    (diffside_of_sameside_diffside (IncidenceGeometry.sameside_symm hRQ)
      (diffside_symm hPQ))

/-- Choose one point common to two intersecting circles. -/
theorem point_of_circlesinter {α β : Circle} (hαβ : CirclesInter α β) :
    ∃ C, OnCircle C α ∧ OnCircle C β := by
  rcases IncidenceGeometry.pts_of_circlesinter hαβ with
    ⟨C, _D, _hCD, hCα, hCβ, _hDα, _hDβ⟩
  apply Exists.intro C (And.intro hCα hCβ)

/-- Either member of an opposite-side pair is formally off the line.
There is deliberately no "first" or "second" endpoint in this API. -/
theorem notOnLine_of_oppSide {l : Line} {ends : PointPair} {A : Point}
    (h : OppSide l ends) (hA : A ∈ ends) : ¬OnLine A l := by
  induction ends using Sym2.ind with
  | _ X Y =>
      change diffside X Y l at h
      simp only [Sym2.mem_iff] at hA
      rcases hA with rfl | rfl
      · exact h.1
      · exact h.2.1

/-- Game-facing version of André's circle-intersection construction. -/
theorem oppside_of_circlesinter {A B : Point} {α β : Circle}
    (hAα : CenterCircle A α) (hBβ : CenterCircle B β)
    (hαβ : CirclesInter α β) :
    ∃ C D l, OnLine A l ∧ OnLine B l ∧ OnCircle C α ∧ OnCircle C β ∧
      OnCircle D α ∧ OnCircle D β ∧ OppSide l {C, D}ᵤ := by
  rcases diffside_of_circlesinter hAα hBβ hαβ with
    ⟨C, D, l, hAl, hBl, hCα, hCβ, hDα, hDβ, hCDl⟩
  exact ⟨C, D, l, hAl, hBl, hCα, hCβ, hDα, hDβ, hCDl⟩

/-- Equal radii stated as equality of unordered segment lengths. -/
theorem distance_eq_of_oncircle {A B C : Point} {α : Circle}
    (hAα : CenterCircle A α) (hBα : OnCircle B α) (hCα : OnCircle C α) :
    distance {A, B}ᵤ = distance {A, C}ᵤ := by
  simpa only [distance_pair] using length_eq_of_oncircle hAα hBα hCα

/-- Finish Euclid I.1 using unordered segment equalities and opposite-side
information.  No endpoint-order conversion is exposed to the student. -/
theorem eq_tri_of_distance_online {A B C D : Point} {l : Line}
    (hAB : A ≠ B) (hAl : OnLine A l) (hBl : OnLine B l)
    (hCDl : OppSide l {C, D}ᵤ)
    (hABAC : distance {A, B}ᵤ = distance {A, C}ᵤ)
    (hBCBA : distance {B, C}ᵤ = distance {B, A}ᵤ) : eq_tri A B C := by
  apply eq_tri_of_length_online hAB hAl hBl
    (notOnLine_of_oppSide hCDl (by
      change C ∈ s(C, D)
      exact Sym2.mem_mk_left C D))
  · simpa only [distance_pair] using hABAC
  · simpa only [distance_pair] using hBCBA

/-- Extending a segment, with betweenness expressed using unordered ends. -/
theorem extend_segment {A B : Point} (hAB : A ≠ B) :
    ∃ C, Between B {A, C}ᵤ := by
  rcases IncidenceGeometry.pt_extension_of_ne hAB with ⟨C, hABC⟩
  exact ⟨C, hABC⟩

end EuclidGeometry
