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
