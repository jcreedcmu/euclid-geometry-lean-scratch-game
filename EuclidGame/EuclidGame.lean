import EuclidGame.Levels.CenterInside
import EuclidGame.Levels.IntersectingCircles
import EuclidGame.Levels.EuclidI1

Title "Euclid Geometry: The Game"

Introduction "
# Euclidean geometry, checked by Lean

Construct geometric objects with blocks, name every fact you learn, and use
those facts to prove propositions. The diagram is a sample realization; Lean
is the authority.
"

Dependency CenterInside → IntersectingCircles → EuclidI1

MakeGame
