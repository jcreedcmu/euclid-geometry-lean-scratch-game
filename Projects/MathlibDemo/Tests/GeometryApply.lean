import MathlibDemo.Preamble

open EuclidGeometry
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

section
variable [IncidenceGeometry] (A B P Q R S : Point)

example (hPQ : P ≠ Q) : 0 < distance {P, Q}ᵤ := by
  have hpos : 0 < distance {P, Q}ᵤ := by
    apply dist_pos_of_ne
    first | apply (hPQ) | apply Ne.symm (hPQ)
  geometry_apply hpos

example (hPQ : P ≠ Q) : 0 < distance {Q, P}ᵤ := by
  have hpos : 0 < distance {Q, P}ᵤ := by
    apply dist_pos_of_ne
    first | apply (hPQ) | apply Ne.symm (hPQ)
  geometry_apply hpos

example (C : Point) (α : Circle) (hAα : CenterCircle A α)
    (hBα : OnCircle B α) (hC : distance {A, C}ᵤ < distance {A, B}ᵤ) :
    InCircle C α := by
  have hCα : InCircle C α := inside_of_dist_lt hAα hBα hC
  geometry_apply hCα

example (α : Circle) (hAα : CenterCircle A α) (hBα : OnCircle B α) :
    0 < distance {B, A}ᵤ := by
  have hradius : 0 < distance {B, A}ᵤ := by
    geometry_apply (radius_pos hAα hBα)
  geometry_apply hradius

example (α β : Circle) (hBα : OnCircle B α) (hAβ : OnCircle A β)
    (hAin : InCircle A α) (hBin : InCircle B β) : CirclesInter α β := by
  have hαβ : CirclesInter α β := by
    geometry_apply (circlesInter_of_inside_on hBα hAβ hAin hBin)
  geometry_apply hαβ

example (α β : Circle) (l : Line) (hAB : A ≠ B)
    (hAα : CenterCircle A α) (hBβ : CenterCircle B β)
    (hAl : OnLine A l) (hBl : OnLine B l) : CentersLine l α β := by
  have hCenters : CentersLine l α β := by
    unfold CentersLine
    apply Exists.intro A
    apply Exists.intro B
    apply And.intro hAB
    apply And.intro hAα
    apply And.intro hBβ
    apply And.intro hAl hBl
  geometry_apply hCenters

example (l : Line) (hPQ : SameSide P Q l) : SameSide P Q l := by
  have hSame : SameSide P Q l := by geometry_apply (hPQ)
  geometry_apply hSame

example (l : Line) (hPQ : OppositeSides P Q l) : ¬OnLine P l ∧ ¬OnLine Q l := by
  have hP := hPQ.1
  have hQ := hPQ.2.1
  apply And.intro hP hQ

example (h : distance {A, A}ᵤ < distance {B, A}ᵤ) :
    distance {A, A}ᵤ < distance {A, B}ᵤ := by
  geometry_apply h

example (h : 0 < distance {P, Q}ᵤ) : 0 < distance {Q, P}ᵤ := by
  geometry_apply h

example (h : distance {P, Q}ᵤ + distance {R, S}ᵤ = distance {P, R}ᵤ) :
    distance {Q, P}ᵤ + distance {S, R}ᵤ = distance {R, P}ᵤ := by
  geometry_apply h

example (f : Point → Point) (h : 0 < distance {f P, Q}ᵤ) :
    0 < distance {Q, f P}ᵤ := by
  geometry_apply h

example (h : ∀ X : Point, distance {X, P}ᵤ = distance {Q, X}ᵤ) :
    ∀ X : Point, distance {P, X}ᵤ = distance {X, Q}ᵤ := by
  geometry_apply h

-- Ordinary apply still creates premises; the original hypotheses stay intact.
example (X : Prop) (hx : X) (h : X → 0 < distance {Q, P}ᵤ) :
    0 < distance {P, Q}ᵤ := by
  geometry_apply h
  guard_hyp h : X → 0 < distance {Q, P}ᵤ
  geometry_apply hx

-- Only the named fact can justify the application. No unrelated facts or
-- arithmetic identities should be used to rescue a mismatched application.
example (bad : 0 < distance {P, R}ᵤ) (good : 0 < distance {P, Q}ᵤ) :
    0 < distance {P, Q}ᵤ := by
  fail_if_success geometry_apply bad
  geometry_apply good

example (x y : ℝ) (bad : x < y) (good : y < x) : y < x := by
  fail_if_success geometry_apply bad
  geometry_apply good

example (X Y : Prop) (h : X → Y) (hx : X) : Y := by
  geometry_apply h
  geometry_apply hx

example (l : Line) (h : OppSide l {P, Q}ᵤ) : OppSide l {Q, P}ᵤ := by
  geometry_apply h
end
