import EuclidGame.Levels.CenterInside
import EuclidGame.Levels.FirstProofs
import EuclidGame.Levels.ParityPractice
import EuclidGame.Levels.EuclidI1
import EuclidGame.Levels.Sidedness

Title "The Integer Game"

Introduction "
# The Integer Game

Explore integers, discover parity rules, and build proofs with blocks.
Name the facts you learn and reuse them to solve bigger puzzles.
The existing geometry worlds remain available after the integer worlds.
"

Dependency FirstProofs → ParityPractice → CenterInside → EuclidI1 → Sidedness

MakeGame
