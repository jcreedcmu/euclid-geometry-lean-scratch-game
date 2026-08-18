# Curriculum

## Implemented vertical slice

### Straightedge and Compass

1. **Construct a circle** — an existence theorem introduces one object and two
   explicitly named facts.
2. **Equal radii** — a named deduction is obtained from a named center fact and
   two named incidence facts.

### Euclid I.1

1. **Two circles** — repeat a construction with reversed endpoints.
2. **Boss: construct an equilateral triangle** — establish intersection,
   choose a vertex, derive two radius equalities, provide a witness, and close
   the proposition.

## Recommended next worlds

1. **Logic workshop** — focused levels for witnesses, conjunctions, cases, and
   rewriting using geometric statements.
2. **Segments and extension** — line through two points, betweenness, and
   extending a segment, culminating in Euclid I.2 and I.3.
3. **Congruent triangles** — expose SAS and SSS first as friendly blocks, then
   reveal their Lean theorem names; use I.4 and I.8 as boss levels.
4. **Angles and isosceles triangles** — vertical angles and I.5/I.6.
5. **Parallel constructions** — propositions leading to I.27–I.31.

Each concept should progress through three representations:

```text
friendly geometry phrase → explicit geometry theorem → ordinary Lean apply/exact
```

## Authoring rule

Every new object and every reusable fact gets a visible, editable name. Defaults
should be generated from the participating objects (`hCα`, `hABAC`, and so on).
Levels should reward arguments from hypotheses, and diagrams should sometimes
permit alternate layouts so students cannot safely infer facts from appearance.

Points use capital Roman letters, lines lower-case Roman letters, and circles
lower-case Greek letters. Symmetric relations use unordered point pairs, so a
level must never teach endpoint-swapping lemmas as proof bureaucracy.

## Interaction roadmap

- Hover synchronization among a block, Lean hypothesis, and diagram objects.
- Click a diagram object to inspect all named known facts about it.
- Use selected objects to filter applicable construction and theorem blocks.
- Optional redraw/random seed control to demonstrate underdetermined pictures.
- Expandable advanced outputs on construction blocks.
- A gradual toggle from friendly block captions to generated Lean source.
