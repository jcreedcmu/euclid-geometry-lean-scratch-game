import EuclidGame.Metadata
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Use

open EuclidArithmetic

World "ParityPractice"
Title "Parity Practice"

Introduction "Practice with negative integers and algebraic witnesses, then prove the addition and multiplication rules for even and odd numbers."

Level 1
Title "An odd negative number"
Introduction "Prove that −1 is odd. Your witness may be negative: which integer k makes 2k + 1 equal −1?"
Statement : IsOdd (-1) := by
  unfold IsOdd
  use -1 <;> norm_num

Level 2
Title "Double anything"
Introduction "Every double is even. Fix an arbitrary integer n, unfold the definition, and find a witness that works without knowing n."
Statement : ∀ n : ℤ, IsEven (2 * n) := by
  intro n
  unfold IsEven
  use n

Level 3
Title "One beyond a double"
Introduction "Prove that 2n + 1 is odd for every integer n. What witness does the definition ask for?"
Statement : ∀ n : ℤ, IsOdd (2 * n + 1) := by
  intro n
  unfold IsOdd
  use n

Level 4
Title "One before a double"
Introduction "Prove that 2n − 1 is always odd, including when n is zero or negative. Your witness should be one less than n. Record the algebra in calc and apply it."
Statement : ∀ n : ℤ, IsOdd (2 * n - 1) := by
  intro n
  unfold IsOdd
  use n - 1 <;> ring

Level 5
Title "The machine at minus three"
Introduction "The machine f squares every input. Specialize its rule at −3, then calculate the output. Put the specialized fact into your calc justification."
Statement (f : ℤ → ℤ) (hf : ∀ x : ℤ, f x = x ^ 2) : f (-3) = 9 := by
  specialize hf (-3)
  nlinarith [hf]

Level 6
Title "Move the input"
Introduction "This time the input is n + 1, where n is arbitrary. Fix n, specialize hf at n + 1, and apply the resulting fact."
Statement (f : ℤ → ℤ) (hf : ∀ x : ℤ, f x = x ^ 2) : ∀ n : ℤ, f (n + 1) = (n + 1) ^ 2 := by
  intro n
  specialize hf (n + 1)
  apply hf

Level 7
Title "A machine with even outputs"
Introduction "For every input, the machine promises a witness that its output is a double. Specialize h at 5. Choose a and ha from that promise, then prove the output is even."
Statement (f : ℤ → ℤ) (h : ∀ x : ℤ, ∃ a : ℤ, 2 * a = f x) : IsEven (f 5) := by
  specialize h 5
  choose a ha using h
  unfold IsEven
  use a

Level 8
Title "Any input you like"
Introduction "Prove that the same machine has an even output at n − 1 for every integer n. Combine fix, specialize, choose, and use."
Statement (f : ℤ → ℤ) (h : ∀ x : ℤ, ∃ a : ℤ, 2 * a = f x) : ∀ n : ℤ, IsEven (f (n - 1)) := by
  intro n
  specialize h (n - 1)
  choose a ha using h
  unfold IsEven
  use a

Level 9
Title "An even number's opposite"
Introduction "If n is even, so is −n. Choose a witness a and its equation ha. How should the witness change when the number changes sign?"
Statement (n : ℤ) (hn : IsEven n) : IsEven (-n) := by
  choose a ha using hn
  unfold IsEven
  use -a <;> (rw [← ha]; ring)

Level 10
Title "An odd number takes two steps"
Introduction "Adding two preserves oddness. Choose a witness a for n and build a new witness for n + 2."
Statement (n : ℤ) (hn : IsOdd n) : IsOdd (n + 2) := by
  choose a ha using hn
  unfold IsOdd
  use a + 1 <;> (rw [← ha]; ring)

Level 11
Title "Even plus even"
Introduction "Two even integers enter; an even sum comes out. Choose a and b with their named equations from the two hypotheses. Find a witness for the sum, then justify your calculation with both equations."
Statement (m n : ℤ) (hm : IsEven m) (hn : IsEven n) : IsEven (m + n) := by
  choose a ha using hm
  choose b hb using hn
  unfold IsEven
  use a + b <;> (rw [← ha, ← hb]; ring)

Level 12
Title "Odd plus even"
Introduction "Prove that adding an even integer to an odd integer leaves an odd sum. Can you adapt the witness from the previous level?"
Statement (m n : ℤ) (hm : IsOdd m) (hn : IsEven n) : IsOdd (m + n) := by
  choose a ha using hm
  choose b hb using hn
  unfold IsOdd
  use a + b <;> (rw [← ha, ← hb]; ring)

Level 13
Title "Two odds make an even"
Introduction "Now both summands are odd. There are two extra ones to account for. Find an evenness witness for their sum."
Statement (m n : ℤ) (hm : IsOdd m) (hn : IsOdd n) : IsEven (m + n) := by
  choose a ha using hm
  choose b hb using hn
  unfold IsEven
  use a + b + 1 <;> (rw [← ha, ← hb]; ring)

Level 14
Title "Even times anything"
Introduction "One even factor is enough! The other integer can be positive, negative, even, or odd. Extract a witness for m and find one for m * n. Completing this level unlocks this theorem as a reusable block."
Statement (m n : ℤ) (hm : IsEven m) : IsEven (m * n) := by
  choose a ha using hm
  unfold IsEven
  use a * n <;> (rw [← ha]; ring)

Level 15
Title "Even times even, with a shortcut"
Introduction "Use your new theorem from the Theorems toolbox: apply ‘even × integer is even’, then apply hm. The fact that n is even is more information than you need."
Statement (m n : ℤ) (hm : IsEven m) (hn : IsEven n) : IsEven (m * n) := by
  apply even_mul
  apply hm

Level 16
Title "Even times odd"
Introduction "Prove that an even integer times an odd integer is even. Your theorem from level 25 still applies. Which hypothesis actually matters?"
Statement (m n : ℤ) (hm : IsEven m) (hn : IsOdd n) : IsEven (m * n) := by
  apply even_mul
  apply hm

Level 17
Title "An odd number's opposite"
Introduction "If n is odd, prove that −n is odd too. Try negating your old witness: what correction is needed to account for the extra one?"
Statement (n : ℤ) (hn : IsOdd n) : IsOdd (-n) := by
  choose a ha using hn
  unfold IsOdd
  use -a - 1 <;> (rw [← ha]; ring)

Level 18
Title "Decode the odd product"
Introduction "Fix two arbitrary integers a and b. Use calc to verify this identity. Keep the expression inside the outer double in mind: it will be useful in the final challenge."
Statement : ∀ a b : ℤ, 2 * (2 * a * b + a + b) + 1 = (2 * a + 1) * (2 * b + 1) := by
  intro a b
  ring

Level 19
Title "Big Boss: Odd times odd"
Introduction "Prove that the product of any two odd integers is odd. Choose their witnesses, construct a witness for the product, and justify it with the two named equations. The previous level contains the algebraic clue. No new block is needed."
Statement (m n : ℤ) (hm : IsOdd m) (hn : IsOdd n) : IsOdd (m * n) := by
  choose a ha using hm
  choose b hb using hn
  unfold IsOdd
  use 2 * a * b + a + b <;> (rw [← ha, ← hb]; ring)

Conclusion "You have proved the addition and multiplication rules for even and odd integers, including negative integers. You can now fix arbitrary integers, specialize general facts, choose witnesses from hypotheses, supply your own witnesses, and reuse a theorem you proved."
