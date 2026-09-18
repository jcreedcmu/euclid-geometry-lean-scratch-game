# Matching modulo unordered endpoints

The original implementation is Vladimir Sedlacek's `perm`, `length_nf`, `perma`
and `linperm` in SyntheticEuclid4/tactics.lean:
https://github.com/ah1112/synthetic_euclid_4/blob/4e20409da008849747314d734855ba4f745cd30a/SyntheticEuclid4/tactics.lean

`length_nf` sorts free-variable names with `Name.lt` and applies `length_symm`.
It operates on the original geometry primitives, not our `distance`/`PointPair`
facade, and expects simple free-variable arguments.

`MathlibDemo.GeometryApply` adapts this normalization approach using Lean's
ordered simplifier rather than a point-name-specific comparator. This supports
arbitrary point expressions and bound variables without renaming anything.
Only `pointPair_comm`, `distance_comm`, and the underlying `length_symm` are
registered. Ordered rewriting gives a consistent orientation and avoids loops.

The visible apply block emits `geometry_apply`: ordinary apply is attempted
first. On failure, normalize the supplied proof's type and the target, transport
the proof across the certified equality, and retry apply. Failure restores the
original state and error. No unrelated hypothesis search or arithmetic is used.
The original local hypotheses and block expressions remain unchanged.

Inside `calc`'s hidden `conclude` justification, first try to finish with each
supplied proof using this wrapper. Otherwise normalize that justification's local
context and target before the existing arithmetic/relational automation. This
does not rewrite the surrounding user's context.

Regression checks: `Projects/MathlibDemo/Tests/GeometryApply.lean` (run with
`lake env lean Tests/GeometryApply.lean` from Projects/MathlibDemo) and
`cypress/e2e/calcExpressions.cy.ts`. No full Lean build is needed.
