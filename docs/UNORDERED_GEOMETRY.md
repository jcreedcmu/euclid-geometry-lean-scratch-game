# Unordered geometry API

## Decision

The game-facing geometry vocabulary uses `Sym2 Point` whenever two point
arguments are mathematically unordered. `Sym2` is Mathlib's quotient of
`Point × Point` by endpoint exchange.

```lean
open EuclidGeometry

OppSide l {A, B}ᵤ
SameSide l {A, B}ᵤ
Between B {A, C}ᵤ
distance {A, B}ᵤ
angleAt B {A, C}ᵤ
```

The middle point of betweenness and the vertex of an angle remain distinguished;
only their two endpoints are unordered.

André's ordered predicates and quantities remain underneath the façade. The
definitions in `EuclidGeometry/EuclidGeometry.lean` use `Sym2.lift`, whose
well-definedness proof is discharged once with André's symmetry results. Game
levels and generated Blockly code use the façade and never ask students for
`B_symm`, `diffside_symm`, or `length_symm`.

## Why this is not definitional equality

In intensional Lean, a pair constructor cannot reduce both `(A, B)` and
`(B, A)` to the same normal form for arbitrary abstract points: there is no
canonical order on points. `Sym2` therefore uses quotient equality. Thus
`{A, B}ᵤ = {B, A}ᵤ` is a theorem (`pointPair_comm`), not kernel reduction.

This distinction does not leak into the game. Relations accept one pair value,
not two point slots, and constructors/deductions preserve that value. The API
also supplies order-independent elimination: for example,
`notOnLine_of_oppSide` takes evidence that a point is a member of the pair; it
does not expose a first or second projection.

## Naming convention

The Blockly object-name fields enforce:

- capital Roman letters for points (`A`, `B`, `C`, `A₁`);
- lower-case Roman letters for lines (`l`, `m`, `n`, `l₁`);
- lower-case Greek letters for circles (`α`, `β`, `γ`, `α₁`).

Hypothesis names remain ordinary Lean identifiers derived from their objects,
such as `hAl`, `hCα`, and `hCDl`.

## Scope

Not every two-argument primitive can yet be quotiented honestly. In particular,
SyntheticEuclid4 does not currently expose a symmetry theorem for primitive
`CirclesInter` or `LinesInter`. The façade does not invent one. Those relations
remain ordered internally until equivalence can be proved from André's axioms
or added to the upstream API. The student-facing intersection blocks still hide
their argument order.
