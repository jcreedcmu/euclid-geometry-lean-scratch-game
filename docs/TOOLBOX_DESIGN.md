# Toolbox and block visual language

The toolbox is organized by mathematical topic, while block color describes
the role a block plays in a proof. These are deliberately independent: adding
a new topic should not require inventing another color.

## Colors

- **Red/pink — proof structure.** The outer theorem and `calc` blocks organize
  a proof and contain other reasoning.
- **Blue — proof actions and constructions.** Examples are `use`, `apply`,
  `choose`, drawing a line, constructing a circle, or choosing a point.
- **Purple — geometry rules.** These blocks invoke mathematical knowledge to
  produce a fact: self-distance, positive distance, equal radii, center-inside,
  intersection criteria, and sidedness rules.
- **Muted indigo — expressions.** Small value blocks such as `dist ○ ○` and
  `0` are ingredients placed inside statements and calculations.

All geometry rules share one color. Giving distance, circles, lines, and
intersections separate colors would duplicate the toolbox organization and
make the workspace harder to scan.

## Categories

The proof-language category is **Proof**. Geometry is divided into **Distance**,
**Circles**, **Lines**, **Intersections**, **Sidedness**, and **Triangles**.
Empty categories are omitted, so a topic appears only when the current level
has unlocked at least one of its blocks.

The topic name is enough; category names should not end in “axioms.” The
collection can be described as *geometry rules*, but its individual blocks may
represent constructions, definitions, postulates, or theorems proved earlier
in the game. “Primitives” is reserved for the underlying vocabulary—points,
lines, circles, distance, and incidence predicates—not rules that infer facts.

When a new family of geometry is introduced, add a topic category only after
it has enough unlocked material to be useful. Continue to assign color by role,
not by topic.
