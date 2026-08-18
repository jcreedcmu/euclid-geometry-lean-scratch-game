# Architecture

## End-to-end flow

```text
EuclidGame Lean levels
        │ MakeGame
        ▼
level and game JSON ───────────────┐
                                  ▼
named Euclid blocks ── workspaceToLean ── Lean source + block ranges
                                             │
                                             ▼
                                      Lean server / LSP
                                         │         │
                               goals and diagnostics │ getEuclideanState RPC
                                         │         │
                                         ▼         ▼
                                  proof UI    normalized geometry state
                                                    │
                                                    ▼
                                         Penrose Substance + renderer
```

Blockly does not implement a parallel proof calculus. Every geometry block
compiles to SyntheticEuclid4 definitions and lemmas, and the generated source
is elaborated by Lean.

The shared `EuclidGeometry` package is a thin student-facing façade over
SyntheticEuclid4. Symmetric point arguments are represented by `Sym2 Point`;
see [UNORDERED_GEOMETRY.md](UNORDERED_GEOMETRY.md).

## Named construction contract

A construction block must expose both the new object and the facts returned by
its existence theorem. For example, the circle block emits:

```lean
rcases circle_of_ne hAB with ⟨α, hAα, hBα⟩
```

The names remain editable in the block. This keeps the workspace, Lean local
context, diagnostics, and diagram fact list addressable by the same vocabulary.

## Geometry-state adapter

`MathlibDemo.Preamble.getEuclideanState` traverses a goal's local context. It
recognizes `Point`, `Line`, and `Circle` objects plus the relations currently
needed by the renderer: `Between`, `OppSide`, `SameSide`, `OnLine`, `OnCircle`,
`InCircle`, `CenterCircle`, and `CirclesInter`. It returns stable Lean identifiers, display names, relation
kinds, argument identifiers, and hypothesis identifiers.

To add a predicate:

1. Add a recognizer case in `Preamble.lean`.
2. Extend `GeometryRelationKind` handling in `GeometryDiagram.tsx`.
3. Add the corresponding Penrose domain predicate/style if it is new.
4. Add an adapter test and a level that exercises it.

Unknown objects and propositions remain visible in Lean's ordinary goal view;
they are simply omitted from the picture.

## Diagram semantics

The renderer translates only formally known local-context facts into Penrose
Substance. Penrose chooses coordinates satisfying its visual constraints, so
the result is a sample realization, never proof evidence. The UI states this
explicitly. Hovering a named recognized fact adds an `Emphasize` predicate for
its participating objects.

## Geometry blocks in the vertical slice

| Block | Lean emitted |
| --- | --- |
| Construct circle | `rcases circle_of_ne ...` |
| Establish circle intersection | `circlesinter_of_inside_on_circle ...` |
| Choose intersection | `oppside_of_circlesinter ...` |
| Equal radii | `distance_eq_of_oncircle ...` |
| Finish equilateral triangle | witness plus `eq_tri_of_distance_online ...` |

The intersection block currently exposes the auxiliary point, line, incidence,
and different-side facts returned by André's theorem. A later UX pass can hide
advanced outputs behind an expandable section without hiding them from Lean.

## Source and license provenance

The game engine is derived from `jcreedcmu/lean-blockly-test`. The Penrose canvas
and Euclidean Penrose programs were adapted from ProofWidgets v0.0.87 and retain
their Apache-2.0 notices. Synthetic geometry is consumed as a pinned dependency;
it is not copied or reimplemented in this game.
