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

## World 2: Euclid I.1

### Goal of the world

Develop only the circle infrastructure needed for Euclid's first proposition:

```
A ≠ B → ∃ C, Equilateral A B C
```

Lines, sidedness, and the existence of a second intersection do not belong in
this proof and are postponed to World 3.

### Level 1: Use a given circle

Introduce `use` with an existence goal whose circle is already in the context.

### Level 2: Construct a circle

Introduce the circle-construction rule from two distinct points. The block
constructs the circle and names its center and on-circle facts.

### Level 3: Recognize circle intersection

Introduce the reciprocal inside/on-circle criterion. Its block creates a named
`CirclesInter α β` fact with **Have**; the player then applies that fact.
The center-inside theorem proved in World 1 is available as a round input.

The diagram unlocks a circle-intersection tool, shown as two crossing arcs.
The player selects two circles and then two points. The prepared **Have** block
contains those four geometric objects, but deliberately leaves the inside and
on-circle proof sockets empty: choosing objects in the picture never replaces
supplying their Lean-checked incidence facts.

In this lesson A and B are arbitrary visible points, not circle centers. The
diagram uses two unnamed hidden center points: α follows B as its selected
on-circle point, while β follows A. Dragging A or B therefore preserves its
on-circle construction dependency, and is accepted only while the corresponding
checked inside-circle fact also remains true.

### Level 4: Choose a common point

Introduce the rule that intersecting circles have a common point:

```
CirclesInter α β → ∃ C, OnCircle C α ∧ OnCircle C β
```

The construction block names the point and both on-circle facts. The player
uses those names to finish the level.

### Level 5: Radii of one circle are equal

Introduce the equal-radii rule. The block records a named distance equality
with **Have** and accepts the two on-circle facts in either order.

The diagram also unlocks an equal-radii measuring tool, drawn as a circle with
two radii. The player selects a center and then two points. Each selection is
accepted only when the checked Lean context contains one circle with the first
point as its center and both remaining points on that circle. The tool then
prepares the same named **Have** block; dragging it into the proof lets Lean
verify the three incidence facts and the resulting radius equality.

The given point C is rendered as a glider on α: it may be dragged around the
circumference, but never away from the circle asserted by its `OnCircle` fact.

### Level 6: Recognize an equilateral triangle

Introduce the concluding rule for `Equilateral A B C`: the player supplies

```
distance (A, C) = distance (A, B)
distance (B, C) = distance (B, A)
```

No circle, line, or sidedness fact is involved at this stage.

### Level 7: Big Boss — Euclid's Proposition I.1

Given `A ≠ B`, the player:

1. constructs the circle centered at A through B;
2. constructs the circle centered at B through A;
3. uses center-inside and the reciprocal on-circle facts to record that the
   circles intersect;
4. chooses a common point C;
5. records AC = AB and BC = BA by equal radii;
6. explicitly uses C and concludes that ABC is equilateral.

The boss introduces no new block or geometric rule.

## World 3: Lines and Sidedness

### Goal of the world

Develop the additional line and sidedness infrastructure needed to distinguish
the two intersections of a pair of circles. These facts are strictly stronger
than what Euclid I.1 needs, so they appear only after that proposition.

### Levels

1. **Construct a line.** Construct a line through two points.
2. **Unpack a construction.** Introduce `choose` for an existential line.
3. **The centers line.** Package a line through two distinct circle centers.
4. **Same side of a line.** Introduce the strict same-side predicate.
5. **Same-side points are off the line.** Record the resulting off-line fact
   with **Have**.
6. **Choose a point off a line.** Introduce the off-line point construction.
7. **Choose an intersection on one side.** Choose a common point on the side of
   a specified reference point.
8. **Opposite sides.** Unpack an opposite-sides fact into two named off-line
   facts.
9. **Choose the opposite side.** Construct a point on the opposite side.
10. **Move within one side.** Transport opposite-sidedness along a same-side
    fact.
11. **Big Boss — the two opposite intersections.** Construct the two common
    points and prove that they lie on opposite sides of the centers line.

As elsewhere, ordinary geometry-rule blocks create named facts rather than
closing goals. Object-construction blocks introduce their objects and facts,
and the player explicitly applies or uses those facts afterward.
