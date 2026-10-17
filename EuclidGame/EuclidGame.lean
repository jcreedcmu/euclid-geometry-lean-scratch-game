import EuclidGame.Levels.CenterInside
import EuclidGame.Levels.FirstProofs
import EuclidGame.Levels.EuclidI1
import EuclidGame.Levels.Sidedness

Title "Euclid Geometry: The Game"

Introduction "
# Euclidean geometry, checked by Lean

Construct geometric objects with blocks, name every fact you learn, and use
those facts to prove propositions. The diagram is a sample realization; Lean
is the authority.
"

Dependency FirstProofs → CenterInside → EuclidI1 → Sidedness

MakeGame
