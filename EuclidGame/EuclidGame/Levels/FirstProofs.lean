import EuclidGame.Metadata
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Use

open EuclidArithmetic

World "FirstProofs"
Title "Your First Proofs"

Introduction "Explore positive and negative integers, learn to use named facts, and discover the addition and multiplication rules for even and odd numbers. Thirty puzzles lead from 6 = 6 to the odd-product challenge."

Level 1
Title "Six equals six"
Introduction "The goal says that 6 equals itself. Open Proof and drag the `rfl` block into the theorem. Reflexivity proves an equality whose two sides are the same."
Statement : (6 : ℤ) = 6 := by
  rfl

Level 2
Title "Use a named fact"
Introduction "You are given an integer n and a named fact h : 2 * 3 = n. This fact is exactly the goal. Put h in the `apply` block. A fact is evidence you can reuse."
Statement (n : ℤ) (h : 2 * 3 = n) : 2 * 3 = n := by
  apply h

Level 3
Title "Calculate, then apply"
Introduction "You know hn : n = 3 and need to prove 2 * n = 6. Use `calc` to record the goal as a named fact h, then `apply h`. Work out which fact from the context justifies the calculation."
Statement (n : ℤ) (hn : n = 3) : 2 * n = 6 := by
  have h : 2 * n = 6 := by
    calc
      2 * n = 2 * 3 := by rw [hn]
      _ = 6 := by norm_num
  apply h

Level 4
Title "Supply a witness"
Introduction "The symbol ∃ means ‘there exists’. To prove ∃ k : ℤ, 2 * k = 6, provide an integer witness. Drag a term from Values, change it to `3`, and plug it into `use`. Then use `calc` to establish 2 * 3 = 6 and apply the named fact."
Statement : ∃ k : ℤ, 2 * k = 6 := by
  use 3
  have h : (2 : ℤ) * 3 = 6 := by norm_num
  apply h

Level 5
Title "Six is even"
Introduction "We define `IsEven n` to mean ∃ k : ℤ, 2 * k = n. Prove `IsEven 6`. Use `unfold` to reveal the definition, supply witness `3`, then use `calc` and `apply` as before."
Statement : IsEven 6 := by
  unfold IsEven
  use 3
  have h : (2 : ℤ) * 3 = 6 := by norm_num
  apply h

Level 6
Title "Introduce an arbitrary integer"
Introduction "The goal begins with ∀ n : ℤ, meaning you must prove the statement for every integer. Use `fix n` to name an arbitrary integer. The remaining goal is 2 * n = 2 * n, so finish with `rfl`."
Statement : ∀ n : ℤ, 2 * n = 2 * n := by
  intro n
  rfl

Level 7
Title "Specialize a general fact"
Introduction "The function f is unknown, but hf tells you that f x = x² for every integer x. Put hf and 3 into the two `specialize` inputs, then apply the resulting fact to prove f 3 = 3²."
Statement (f : ℤ → ℤ) (hf : ∀ x : ℤ, f x = x ^ 2) : f 3 = 3 ^ 2 := by
  specialize hf 3
  apply hf

Level 8
Title "Unpack an existence hypothesis"
Introduction "The hypothesis h says that some integer l satisfies 2 * l = n. Use `choose` on h to name that witness l and its equation hl. Supply l + 1 with `use`. In `calc`, show 2 * (l + 1) = 2 * l + 2, then n + 2 using hl. Apply the resulting fact."
Statement (n : ℤ) (h : ∃ l : ℤ, 2 * l = n) : ∃ k : ℤ, 2 * k = n + 2 := by
  choose l hl using h
  use l + 1
  have hcalc : 2 * (l + 1) = n + 2 := by
    calc
      2 * (l + 1) = 2 * l + 2 := by ring
      _ = n + 2 := by rw [hl]
  apply hcalc

Level 9
Title "Build an oddness witness"
Introduction "We define `IsOdd m` to mean ∃ k : ℤ, 2 * k + 1 = m. Here n and l are integers, and hl says 2 * l = n. To prove that n - 3 is odd, find a witness two less than l. Unfold IsOdd, use l - 2, then use `calc` with hl to establish 2 * (l - 2) + 1 = n - 3. Apply the named calculation."
Statement (n l : ℤ) (hl : 2 * l = n) : IsOdd (n - 3) := by
  unfold IsOdd
  use l - 2
  have hcalc := (calc
    2 * (l - 2) + 1 = n - 3 := by rw [← hl]; ring)
  apply hcalc

Level 10
Title "Checkpoint: Even minus one is odd"
Introduction "You are given an integer n and hn : IsEven n. Put `unfold IsEven` inside the new `At` block and set its hypothesis to hn. This reveals hn : ∃ k : ℤ, 2 * k = n. Use `choose` to name k and hk, unfold IsOdd in the goal, and supply k - 1. Use `calc` with hk to establish 2 * (k - 1) + 1 = n - 1, then apply the named calculation."
Statement (n : ℤ) (hn : IsEven n) : IsOdd (n - 1) := by
  unfold IsEven at hn
  choose k hk using hn
  unfold IsOdd
  use k - 1
  have hcalc := (calc
    2 * (k - 1) + 1 = n - 1 := by rw [← hk]; ring)
  apply hcalc

Conclusion "Subtracting one from an evenness witness for n gives an oddness witness for n - 1. Next, explore negative integers and build your own parity rules."

Level 11
Title "Assume an even number"
Introduction "You are given an integer n. To prove IsEven n → IsOdd (n - 1), drag the new `assume` hint from the goal and name the assumption h. Then choose its evenness witness and build an oddness witness for n - 1."
Statement (n : ℤ) : IsEven n → IsOdd (n - 1) := by
  intro h
  choose k hk using h
  unfold IsOdd
  use k - 1
  have hcalc := (calc
    2 * (k - 1) + 1 = n - 1 := by rw [← hk]; ring)
  apply hcalc

Level 12
Title "An odd negative number"
Introduction "Prove that −1 is odd. Your witness may be negative: which integer k makes 2k + 1 equal −1?"
Statement : IsOdd (-1) := by
  unfold IsOdd
  use -1 <;> norm_num

Level 13
Title "Double anything"
Introduction "Every double is even. Fix an arbitrary integer n, unfold the definition, and find a witness that works without knowing n."
Statement : ∀ n : ℤ, IsEven (2 * n) := by
  intro n
  unfold IsEven
  use n

Level 14
Title "One beyond a double"
Introduction "Prove that 2n + 1 is odd for every integer n. What witness does the definition ask for?"
Statement : ∀ n : ℤ, IsOdd (2 * n + 1) := by
  intro n
  unfold IsOdd
  use n

Level 15
Title "One before a double"
Introduction "Prove that 2n − 1 is always odd, including when n is zero or negative. Your witness should be one less than n. Record the algebra in calc and apply it."
Statement : ∀ n : ℤ, IsOdd (2 * n - 1) := by
  intro n
  unfold IsOdd
  use n - 1 <;> ring

Level 16
Title "The machine at minus three"
Introduction "The machine f squares every input. Specialize its rule at −3, then calculate the output. Put the specialized fact into your calc justification."
Statement (f : ℤ → ℤ) (hf : ∀ x : ℤ, f x = x ^ 2) : f (-3) = 9 := by
  specialize hf (-3)
  nlinarith [hf]

Level 17
Title "Move the input"
Introduction "This time the input is n + 1, where n is arbitrary. Fix n, specialize hf at n + 1, and apply the resulting fact."
Statement (f : ℤ → ℤ) (hf : ∀ x : ℤ, f x = x ^ 2) : ∀ n : ℤ, f (n + 1) = (n + 1) ^ 2 := by
  intro n
  specialize hf (n + 1)
  apply hf

Level 18
Title "A machine with even outputs"
Introduction "For every input, the machine promises a witness that its output is a double. Specialize h at 5. Choose a and ha from that promise, then prove the output is even."
Statement (f : ℤ → ℤ) (h : ∀ x : ℤ, ∃ a : ℤ, 2 * a = f x) : IsEven (f 5) := by
  specialize h 5
  choose a ha using h
  unfold IsEven
  use a

Level 19
Title "Any input you like"
Introduction "Prove that the same machine has an even output at n − 1 for every integer n. Combine fix, specialize, choose, and use."
Statement (f : ℤ → ℤ) (h : ∀ x : ℤ, ∃ a : ℤ, 2 * a = f x) : ∀ n : ℤ, IsEven (f (n - 1)) := by
  intro n
  specialize h (n - 1)
  choose a ha using h
  unfold IsEven
  use a

Level 20
Title "An even number's opposite"
Introduction "If n is even, so is −n. Choose a witness a and its equation ha. How should the witness change when the number changes sign?"
Statement (n : ℤ) (hn : IsEven n) : IsEven (-n) := by
  choose a ha using hn
  unfold IsEven
  use -a <;> (rw [← ha]; ring)

Level 21
Title "An odd number takes two steps"
Introduction "Adding two preserves oddness. Choose a witness a for n and build a new witness for n + 2."
Statement (n : ℤ) (hn : IsOdd n) : IsOdd (n + 2) := by
  choose a ha using hn
  unfold IsOdd
  use a + 1 <;> (rw [← ha]; ring)

Level 22
Title "Even plus even"
Introduction "Two even integers enter; an even sum comes out. Choose a and b with their named equations from the two hypotheses. Find a witness for the sum, then justify your calculation with both equations."
Statement (m n : ℤ) (hm : IsEven m) (hn : IsEven n) : IsEven (m + n) := by
  choose a ha using hm
  choose b hb using hn
  unfold IsEven
  use a + b <;> (rw [← ha, ← hb]; ring)

Level 23
Title "Odd plus even"
Introduction "Prove that adding an even integer to an odd integer leaves an odd sum. Can you adapt the witness from the previous level?"
Statement (m n : ℤ) (hm : IsOdd m) (hn : IsEven n) : IsOdd (m + n) := by
  choose a ha using hm
  choose b hb using hn
  unfold IsOdd
  use a + b <;> (rw [← ha, ← hb]; ring)

Level 24
Title "Two odds make an even"
Introduction "Now both summands are odd. There are two extra ones to account for. Find an evenness witness for their sum."
Statement (m n : ℤ) (hm : IsOdd m) (hn : IsOdd n) : IsEven (m + n) := by
  choose a ha using hm
  choose b hb using hn
  unfold IsEven
  use a + b + 1 <;> (rw [← ha, ← hb]; ring)

Level 25
Title "Even times anything"
Introduction "One even factor is enough! The other integer can be positive, negative, even, or odd. Extract a witness for m and find one for m * n. Completing this level unlocks this theorem as a reusable block."
Statement (m n : ℤ) (hm : IsEven m) : IsEven (m * n) := by
  choose a ha using hm
  unfold IsEven
  use a * n <;> (rw [← ha]; ring)

Level 26
Title "Even times even, with a shortcut"
Introduction "Use your new theorem from the Theorems toolbox: apply ‘even × integer is even’, then apply hm. The fact that n is even is more information than you need."
Statement (m n : ℤ) (hm : IsEven m) (hn : IsEven n) : IsEven (m * n) := by
  apply even_mul
  apply hm

Level 27
Title "Even times odd"
Introduction "Prove that an even integer times an odd integer is even. Your theorem from level 25 still applies. Which hypothesis actually matters?"
Statement (m n : ℤ) (hm : IsEven m) (hn : IsOdd n) : IsEven (m * n) := by
  apply even_mul
  apply hm

Level 28
Title "An odd number's opposite"
Introduction "If n is odd, prove that −n is odd too. Try negating your old witness: what correction is needed to account for the extra one?"
Statement (n : ℤ) (hn : IsOdd n) : IsOdd (-n) := by
  choose a ha using hn
  unfold IsOdd
  use -a - 1 <;> (rw [← ha]; ring)

Level 29
Title "Decode the odd product"
Introduction "Fix two arbitrary integers a and b. Use calc to verify this identity. Keep the expression inside the outer double in mind: it will be useful in the final challenge."
Statement : ∀ a b : ℤ, 2 * (2 * a * b + a + b) + 1 = (2 * a + 1) * (2 * b + 1) := by
  intro a b
  ring

Level 30
Title "Big Boss: Odd times odd"
Introduction "Prove that the product of any two odd integers is odd. Choose their witnesses, construct a witness for the product, and justify it with the two named equations. The previous level contains the algebraic clue. No new block is needed."
Statement (m n : ℤ) (hm : IsOdd m) (hn : IsOdd n) : IsOdd (m * n) := by
  choose a ha using hm
  choose b hb using hn
  unfold IsOdd
  use 2 * a * b + a + b <;> (rw [← ha, ← hb]; ring)

Conclusion "You have proved the addition and multiplication rules for even and odd integers, including negative integers. You can now fix arbitrary integers, specialize general facts, choose witnesses from hypotheses, supply your own witnesses, and reuse a theorem you proved."
