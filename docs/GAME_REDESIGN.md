# Euclidean Geometry Game Redesign

## Global design rule

Each ordinary level introduces at most one genuinely new item:

one tactic, or
one axiom, or
one definition.

A level never introduces both a tactic and an axiom. When a new axiom is introduced, the level’s theorem can simply restate that axiom, so the player focuses on understanding the new geometric rule.

The Big Boss at the end of each world introduces nothing new. It combines only previously introduced tactics, axioms, definitions, and proved lemmas.

The player-facing toolbox does not expose generic `rewrite` or `constructor`
blocks. Each Euclidean rule has its own purpose-built block. The general proof
blocks introduced by this curriculum are `use`, `apply`, and, when
existential constructions must be unpacked, `choose`.

Terminology throughout the game uses `choose` for unpacking existential constructions and `apply` for supplying proofs.

Geometry-rule blocks create named facts with **Have**; they do not silently
close the current goal. The player explicitly uses `apply` afterward when the
new fact is the desired conclusion. Construction blocks remain the exception:
they introduce and name new objects and their accompanying facts. A block whose
explicit purpose is “Conclude …” may also close the current goal.

## World 1: The Center Is Inside

The JSXGraph diagram and construction toolbar are hidden throughout this world.

### Goal of the world

Introduce distance and prove:

CenterCircle A α →
OnCircle B α →
InCircle A α

In words: the center of a circle lies inside it.

The world begins with the primitive types and predicates:

Point : Type
Circle : Type

CenterCircle : Point → Circle → Prop
OnCircle     : Point → Circle → Prop
InCircle     : Point → Circle → Prop

dist : Point → Point → ℝ

These are vocabulary, not axioms.

### Level 1: Apply a given fact

#### New item

The tactic:

apply

#### Level statement

theorem level3
    (P : Point)
    (h : dist P P = 0) :
    dist P P = 0 := by
  apply h

#### Lesson

When a fact in the context is exactly the current goal, apply it.

### Level 2: Distance to oneself

#### New axiom

dist_self :
  dist P P = 0
#### Level statement

theorem level4 (P : Point) :
    dist P P = 0 := by
  have hPP : dist P P = 0 := dist_self P
  apply hPP
#### Lesson

The distance from a point to itself is zero.

### Level 3: Distinct points have positive distance

Introduce the round `dist ○ ○` expression block here. The positivity block is
`Have [hpos] : 0 < (dist ○ ○); distinct using: ○`, with a pre-inserted,
draggable distance block. The distinctness proof may use either endpoint order.

#### New axiom

dist_pos_of_ne :
  P ≠ Q →
  0 < dist P Q
#### Level statement

theorem level5
    (P Q : Point)
    (hPQ : P ≠ Q) :
    0 < dist P Q :=
  dist_pos_of_ne hPQ
#### Lesson

Distinct points are separated by a positive distance.

### Level 4: Compare two distances

#### No new item

Use the two distance rules from Levels 2 and 3 together; introduce `calc`.
#### Level statement

theorem level6
    (A B : Point)
    (hAB : A ≠ B) :
    dist A A < dist A B := by
  have hAA : dist A A = 0 := dist_self A
  exact hAA.symm ▸ dist_pos_of_ne hAB
#### Lesson

Combine the two familiar distance rules into one geometric comparison.

The proof becomes:

$$ \operatorname{dist}(A,A)=0<\operatorname{dist}(A,B). $$
### Level 5: Points closer than the radius are inside

The rule block reads `Have [hCα] : [C] is inside [α] ...` and adds the named
fact to the context. The player then applies `hCα`; invoking the rule itself
does not finish the level.

#### New axiom

inside_of_dist_lt :
  CenterCircle A α →
  OnCircle B α →
  dist A C < dist A B →
  InCircle C α
#### Level statement

theorem level7
    (hAα : CenterCircle A α)
    (hBα : OnCircle B α)
    (hC : dist A C < dist A B) :
    InCircle C α :=
  inside_of_dist_lt hAα hBα hC
#### Lesson

If \(A\) is the center, \(B\) is on the circle, and \(C\) is closer to \(A\) than \(B\) is, then \(C\) is inside the circle.

### Level 6: Radii are positive

The rule likewise creates a named positivity fact, displayed as
`Have [hpos] : 0 < [dist ○ ○] ...`, before the player applies it.

#### New axiom

radius_pos :
  CenterCircle A α →
  OnCircle B α →
  0 < dist A B
#### Level statement

theorem level8
    (hAα : CenterCircle A α)
    (hBα : OnCircle B α) :
    0 < dist A B :=
  radius_pos hAα hBα
#### Lesson

Every circle has positive radius. Thus Circle means a genuine, nondegenerate circle.

### Level 7: Big Boss — the center is inside

#### No new material

#### Level statement

theorem center_inside
    (hAα : CenterCircle A α)
    (hBα : OnCircle B α) :
    InCircle A α := by
  apply inside_of_dist_lt hAα hBα
  have hAA : dist A A = 0 := dist_self A
  exact hAA.symm ▸ radius_pos hAα hBα
#### Mathematical proof

Since

$$ \operatorname{dist}(A,A)=0 $$

and the radius satisfies

$$ 0<\operatorname{dist}(A,B), $$

we have

$$ \operatorname{dist}(A,A)<\operatorname{dist}(A,B). $$

Therefore \(A\) lies inside the circle.

## World 2: Intersecting Circles

The JSXGraph diagram becomes available here. Start with use and circle construction; previous World 1 tools remain available.

### Goal of the world

Develop the vocabulary and constructions needed to prove:

Two intersecting circles with distinct centers have two common points on opposite sides of their centers line.

The world introduces the primitive types and predicates:

Line : Type

OnLine      : Point → Line → Prop
CirclesInter : Circle → Circle → Prop
SameSide    : Point → Point → Line → Prop

SameSide P Q L means that \(P\) and \(Q\) lie strictly on the same side of \(L\). In particular, neither point lies on \(L\).

The predicate will receive its own level before any axiom uses it.

### Level 1: Use a given circle

#### New item

The tactic:

use
#### Level statement

theorem level1
    (A B : Point)
    (α : Circle)
    (hAα : CenterCircle A α)
    (hBα : OnCircle B α) :
    ∃ β, CenterCircle A β ∧ OnCircle B β := by
  use α
  apply ⟨hAα, hBα⟩
#### Lesson

When the goal asks for the existence of an object already present in the context, provide it with use.

### Level 2: Construct a circle

#### New axiom

circle_of_ne :
  A ≠ B →
  ∃ α, CenterCircle A α ∧ OnCircle B α
#### Level statement

theorem level2
    (A B : Point)
    (hAB : A ≠ B) :
    ∃ α, CenterCircle A α ∧ OnCircle B α :=
  circle_of_ne hAB
#### Lesson

Two distinct points determine a circle centered at the first and passing through the second.

The level comments should explicitly note that A ≠ B is needed because circles have positive radius.

### Level 3: Recognize circle intersection

#### New axiom

circlesInter_of_inside_on :
  OnCircle B α →
  OnCircle A β →
  InCircle A α →
  InCircle B β →
  CirclesInter α β
#### Level statement

theorem level1
    (hBα : OnCircle B α)
    (hAβ : OnCircle A β)
    (hAin : InCircle A α)
    (hBin : InCircle B β) :
    CirclesInter α β :=
  circlesInter_of_inside_on hBα hAβ hAin hBin
#### Lesson

If each circle’s center lies inside its own circle while lying on the other circle, then the two circles intersect transversally.

This is the configuration used in Euclid I.1.

### Level 4: Construct a line through two points

#### New axiom

line_of_pts :
  ∀ A B, ∃ L, OnLine A L ∧ OnLine B L

The points do not need to be distinct.

#### Level statement

theorem level2 (A B : Point) :
    ∃ L, OnLine A L ∧ OnLine B L :=
  line_of_pts A B
#### Lesson

A line can be constructed through any two specified points.

### Level 5: Unpack a constructed object

#### New item

The tactic:

choose
#### Level statement

Use the already-known line_of_pts, unpack the resulting line, and then repackage it:

theorem level3 (A B : Point) :
    ∃ L, OnLine A L ∧ OnLine B L := by
  choose L hAL hBL using line_of_pts A B
  use L
  apply ⟨hAL, hBL⟩
#### Lesson

Use choose to name an object and the properties supplied by an existential theorem.

### Level 6: The centers line

#### New definition

def CentersLine
    (L : Line) (α β : Circle) : Prop :=
  ∃ A B,
    A ≠ B ∧
    CenterCircle A α ∧
    CenterCircle B β ∧
    OnLine A L ∧
    OnLine B L

The centers are existentially quantified. They do not appear as arguments of CentersLine.

The condition A ≠ B prevents degeneracy. Concentric circles do not have a distinguished centers line.

#### Level statement

theorem level4
    (hAB : A ≠ B)
    (hAα : CenterCircle A α)
    (hBβ : CenterCircle B β) :
    ∃ L, CentersLine L α β := by
  choose L hAL hBL using line_of_pts A B
  use L
  apply ⟨A, B, hAB, hAα, hBβ, hAL, hBL⟩
#### Lesson

Package a familiar geometric configuration into a named predicate.

No new axiom or tactic is introduced.

### Level 7: Same side of a line

#### New predicate

SameSide P Q L
#### Meaning

SameSide P Q L means:

\(P\) and \(Q\) lie strictly on the same side of \(L\).

The word “strictly” is important: points on \(L\) are not on either side of \(L\).

#### Level statement

The level can simply ask the player to pass along a given same-side fact:

theorem level5
    (hPQ : SameSide P Q L) :
    SameSide P Q L :=
  hPQ
#### Lesson

Become familiar with the new geometric predicate before using axioms involving it.

### Level 8: Same-side points are off the line

#### New axiom

not_onLine_of_sameSide :
  SameSide P Q L →
  ¬ OnLine P L

A symmetric version for \(Q\) can later be derived using symmetry of SameSide.

#### Level statement

theorem level6
    (hPQ : SameSide P Q L) :
    ¬ OnLine P L :=
  not_onLine_of_sameSide hPQ
#### Lesson

A point lying strictly on one side of a line cannot lie on the line.

### Level 9: Choose a point off a line

#### New axiom

point_off_line :
  ∀ L, ∃ P, ¬ OnLine P L
#### Level statement

theorem level7 (L : Line) :
    ∃ P, ¬ OnLine P L :=
  point_off_line L
#### Lesson

Every line has points away from it.

André derives this from more primitive axioms. For the game, it can initially be exposed as a construction rule.

### Level 10: Choose an intersection on a specified side

#### New axiom

intersection_on_same_side :
  CentersLine L α β →
  ¬ OnLine P L →
  CirclesInter α β →
  ∃ C,
    OnCircle C α ∧
    OnCircle C β ∧
    SameSide C P L
#### Level statement

The level simply restates the construction rule.

theorem level8
    (hCenters : CentersLine L α β)
    (hP : ¬ OnLine P L)
    (hαβ : CirclesInter α β) :
    ∃ C,
      OnCircle C α ∧
      OnCircle C β ∧
      SameSide C P L :=
  intersection_on_same_side hCenters hP hαβ
#### Lesson

Given a reference point \(P\) off the centers line, choose the circle intersection on the same side as \(P\).

This packages André’s pt_sameside_of_circlesinter.

### Level 11: Opposite sides

#### New definition

def OppositeSides
    (P Q : Point) (L : Line) : Prop :=
  ¬ OnLine P L ∧
  ¬ OnLine Q L ∧
  ¬ SameSide P Q L
#### Level statement

The player can unpack a given opposite-side fact:

theorem level9
    (hPQ : OppositeSides P Q L) :
    ¬ OnLine P L ∧ ¬ OnLine Q L := by
  apply ⟨hPQ.1, hPQ.2.1⟩
#### Lesson

“Opposite sides” includes three pieces of information:

\(P\notin L\);
\(Q\notin L\);
\(P,Q\) are not on the same side of \(L\).

No new axiom or tactic is introduced.

### Level 12: Choose a point on the opposite side

#### New axiom

point_on_opposite_side :
  ¬ OnLine P L →
  ∃ Q, OppositeSides P Q L
#### Level statement

theorem level10
    (hP : ¬ OnLine P L) :
    ∃ Q, OppositeSides P Q L :=
  point_on_opposite_side hP
#### Lesson

Given a point off a line, construct another point strictly on the opposite side.

This corresponds to André’s diffside_of_not_online.

### Level 13: Move within one side

#### New axiom or previously proved sidedness lemma

oppositeSides_of_opposite_sameSide :
  OppositeSides P Q L →
  SameSide R Q L →
  OppositeSides P R L
#### Level statement

theorem level11
    (hPQ : OppositeSides P Q L)
    (hRQ : SameSide R Q L) :
    OppositeSides P R L :=
  oppositeSides_of_opposite_sameSide hPQ hRQ
#### Lesson

If \(P\) is opposite \(Q\), then every point on \(Q\)’s side is also opposite \(P\).

Eventually this can be proved from symmetry and transitivity axioms for SameSide. At this stage it can be exposed as a named sidedness rule.

### Level 14: Big Boss — the two opposite intersections

#### No new material

#### Level statement

theorem intersection_points_opposite
    (hCenters : CentersLine L α β)
    (hαβ : CirclesInter α β) :
    ∃ C D,
      OnCircle C α ∧
      OnCircle C β ∧
      OnCircle D α ∧
      OnCircle D β ∧
      OppositeSides C D L := by
  choose P hP using point_off_line L

  choose C hCα hCβ hCP using
    intersection_on_same_side hCenters hP hαβ

  have hC : ¬ OnLine C L :=
    not_onLine_of_sameSide hCP

  choose Q hCQ using
    point_on_opposite_side hC

  choose D hDα hDβ hDQ using
    intersection_on_same_side hCenters hCQ.2.1 hαβ

  have hCD : OppositeSides C D L :=
    oppositeSides_of_opposite_sameSide hCQ hDQ

  use C, D
  apply ⟨hCα, hCβ, hDα, hDβ, hCD⟩
#### Mathematical construction

Choose \(P\notin L\).
Choose the common point \(C\) on \(P\)’s side.
Since \(C\) and \(P\) are on the same side, \(C\notin L\).
Choose \(Q\) opposite \(C\).
Choose the common point \(D\) on \(Q\)’s side.
Since \(D\) is on \(Q\)’s side and \(Q\) is opposite \(C\), \(D\) is opposite \(C\).

This is André’s diffside_of_circlesinter, expressed using CentersLine and OppositeSides.

## World 3: Euclid I.1

### Goal of the world

Given distinct points \(A,B\), construct an equilateral triangle \(ABC\).

World 3 initially consists of one Big Boss level:

theorem euclid_I_1
    (hAB : A ≠ B) :
    ∃ C, Equilateral A B C

For this first simple version:

Equilateral A B C :=
  dist A C = dist A B ∧
  dist B C = dist B A

The level proceeds as follows:

Construct the circle centered at \(A\) through \(B\).
Construct the circle centered at \(B\) through \(A\).
Use center_inside to prove that the two circles intersect.
Choose a common point \(C\) from the circle intersection.
Use equal radii to prove \(AC=AB\).
Use equal radii to prove \(BC=BA\).
Conclude that \(ABC\) is equilateral.
