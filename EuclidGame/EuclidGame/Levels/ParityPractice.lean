import EuclidGame.Metadata
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Use
import Mathlib.Tactic.Linarith

open EuclidArithmetic

World "ParityPractice"
Title "Parity World"

Introduction "Turn witness proofs into reusable parity rules. The theorem toolbox is curated: only selected results become cards."

Level 1
Title "Odd plus three"
Introduction "The previous world's boss is now a warmup. Fix n, assume it is odd, choose its witness, then find a witness for n + 3."
Statement : ∀ n : ℤ, IsOdd n → IsEven (n + 3) := by
  intro n hn
  choose a ha using hn
  unfold IsEven
  use a + 2 <;> (rw [← ha]; ring)

Level 2
Title "An even number's opposite"
Introduction "Prove that negating an even integer preserves evenness. The carefully chosen EvenNeg theorem joins the toolbox after this level."
Statement : ∀ n : ℤ, IsEven n → IsEven (-n) := by
  intro n hn
  choose a ha using hn
  unfold IsEven
  use -a <;> (rw [← ha]; ring)

Level 3
Title "An odd number's opposite"
Introduction "Negating an odd integer needs a correction of one in the witness. OddNeg joins the toolbox after this level."
Statement : ∀ n : ℤ, IsOdd n → IsOdd (-n) := by
  intro n hn
  choose a ha using hn
  unfold IsOdd
  use -a - 1 <;> (rw [← ha]; ring)

Level 4
Title "Two evens make an even"
Introduction "This time you must fix two integers, assume two facts, and choose two witnesses. EvensSum is deliberately selected for the theorem toolbox after this level."
Statement : ∀ m n : ℤ, IsEven m → IsEven n → IsEven (m + n) := by
  intro m n hm hn
  choose a ha using hm
  choose b hb using hn
  unfold IsEven
  use a + b <;> (rw [← ha, ← hb]; ring)

Level 5
Title "Odd plus even"
Introduction "Adapt the two-witness proof to an odd first summand. The named theorem OddPlusEven will be useful in later puzzles."
Statement : ∀ m n : ℤ, IsOdd m → IsEven n → IsOdd (m + n) := by
  intro m n hm hn
  choose a ha using hm
  choose b hb using hn
  unfold IsOdd
  use a + b <;> (rw [← ha, ← hb]; ring)

Level 6
Title "Two odds make an even"
Introduction "There are two extra ones. Account for both in your witness. This becomes the curated OddPlusOdd theorem."
Statement : ∀ m n : ℤ, IsOdd m → IsOdd n → IsEven (m + n) := by
  intro m n hm hn
  choose a ha using hm
  choose b hb using hn
  unfold IsEven
  use a + b + 1 <;> (rw [← ha, ← hb]; ring)

Level 7
Title "Recover the missing odd"
Introduction "If m + n is even but m is odd, n must be odd. Work backwards from witnesses for the sum and for m."
Statement : ∀ m n : ℤ, IsEven (m + n) → IsOdd m → IsOdd n := by
  intro m n hsum hm
  choose c hc using hsum
  choose a ha using hm
  unfold IsOdd
  use c - a - 1
  omega

Level 8
Title "A useful intermediate fact"
Introduction "The new Have block lets you name a result you need: first show m + n is even with OddPlusOdd, then use OddPlusEven with p."
Statement : ∀ m n p : ℤ, IsOdd m → IsOdd n → IsOdd p → IsOdd (p + (m + n)) := by
  intro m n p hm hn hp
  have hMN : IsEven (m + n) := by
    exact OddPlusOdd hm hn
  exact OddPlusEven hp hMN

Level 9
Title "Odd minus odd"
Introduction "Choose witnesses a and b for the two odd integers. Their difference a - b is an evenness witness for m - n."
Statement : ∀ m n : ℤ, IsOdd m → IsOdd n → IsEven (m - n) := by
  intro m n hm hn
  choose a ha using hm
  choose b hb using hn
  unfold IsEven
  use a - b <;> (rw [← ha, ← hb]; ring)

Level 10
Title "Even times anything"
Introduction "An even factor makes any integer product even. This result is selected for the theorem toolbox as EvenMul."
Statement : ∀ m n : ℤ, IsEven m → IsEven (m * n) := by
  intro m n hm
  choose a ha using hm
  unfold IsEven
  use a * n <;> (rw [← ha]; ring)

Level 11
Title "An odd square, minus one"
Introduction "Choose a witness a for odd n. Find a direct witness for n² - 1, then use calc to check the expansion."
Statement : ∀ n : ℤ, IsOdd n → IsEven (n ^ 2 - 1) := by
  intro n hn
  choose a ha using hn
  unfold IsEven
  use 2 * a * (a + 1) <;> (rw [← ha]; ring)

Level 12
Title "Big Boss: Odd times odd"
Introduction "Choose witnesses for two arbitrary odd integers. Construct a witness for their product and justify every term in the expansion."
Statement : ∀ m n : ℤ, IsOdd m → IsOdd n → IsOdd (m * n) := by
  intro m n hm hn
  choose a ha using hm
  choose b hb using hn
  unfold IsOdd
  use 2 * a * b + a + b <;> (rw [← ha, ← hb]; ring)

Conclusion "You proved the fundamental parity rules and learned when to name an intermediate fact. The theorem toolbox contains only deliberately selected results, not every finished level."
