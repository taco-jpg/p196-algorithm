import P196.Direct196Nongrowth.NOPQGrowingBCompatibility
open DecimalDigits FoldedDecimal SevenColumnProjection
open P196.Direct196Nongrowth.NOPQMixedSixthProfiles
open P196.Direct196Nongrowth.NOPQGrowingBCompatibility
set_option autoImplicit false
set_option Elab.async false

example
    (q : Nat → Nat) (N i h : Nat) (hq : Admissible N q)
    (hi0 : 0 < i) (hi : i < N) (hg : carry q N = 1)
    (hPrevious : q (i - 1) = 9 * h)
    (hLow : carry q i = h)
    (hBackPrevious : carry q (N - i + 1) = h)
    (hHigh : 10 ≤ nextColumns q N i) :
    h = 0 ∧ q i = 9 ∧ nextColumns q N i = 10 ∧
    carry q (i + 1) = 0 ∧ carry q (N - i) = 1 ∧
    carry q (N - 1 - i) = 1 := by
  exact matched_zero_nine_high_output q N i h hq hi0 hi hg hPrevious hLow hBackPrevious hHigh

#print axioms P196.Direct196Nongrowth.NOPQGrowingBCompatibility.matched_zero_nine_high_output

example
    (q p o n m : Nat → Nat) (N : Nat)
    (hq : Admissible N q) (hp : Admissible (N + 1) p)
    (ho : Admissible (N + 1) o) (hn : Admissible (N + 2) n)
    (hN : 6 < N)
    (hQGrow : carry q N = 1) (hPZero : carry p (N + 1) = 0)
    (hOGrow : carry o (N + 1) = 1) (hNZero : carry n (N + 2) = 0)
    (hQP : ∀ i, i < N + 1 → nextColumns q N i = p i)
    (hPO : ∀ i, i < N + 1 → nextColumns p (N + 1) i = o i)
    (hON : ∀ i, i < N + 2 → nextColumns o (N + 1) i = n i)
    (hNM : ∀ i, i < N + 2 → nextColumns n (N + 2) i = m i)
    (hPQ : (wordPrefix p 6, wordPrefix q 6) ∈
      Direct196Nongrowth.FirstJSixColumnImmediateQCuts.survivingPQPairs)
    (hOP : (wordPrefix o 6, wordPrefix p 6) ∈
      Direct196Nongrowth.FirstJSixColumnImmediatePCuts.survivingOPPairs)
    (hNO : (wordPrefix n 6, wordPrefix o 6) ∈
      Direct196Nongrowth.FirstJSixColumnImmediateOCuts.survivingNOPairs)
    (hMN : (wordPrefix m 6, wordPrefix n 6) ∈
      Direct196Nongrowth.FirstJSixColumnImmediateNCuts.survivingMNPairs)
    (hB : wordPrefix p 6 = [8,14,13,9,4,2]) :
    (carry p 7 = 1 ∧ carry o (N + 1 - 6) = carry o 7 ∧
      NineProfiles (p 6) (o 6) (n 6) (carry p (N + 1 - 7)) (carry o 7)) ∧
    q 5 = 0 ∧ q 6 = 9 ∧ carry q 6 = 0 ∧ carry q 7 = 0 ∧
    carry q (N - 5) = 0 ∧ carry q (N - 6) = 1 ∧
    carry q (N - 7) = 1 ∧ p 6 = 10 ∧ carry o 7 = 0 ∧
    carry o (N + 1 - 6) = 0 ∧
    o 6 = carry p (N + 1 - 7) ∧
    n 6 = 5 + carry p (N + 1 - 7) := by
  exact retained_B_growing_Q_sixth_profiles q p o n m N hq hp ho hn hN hQGrow hPZero hOGrow hNZero hQP hPO hON hNM hPQ hOP hNO hMN hB

#print axioms P196.Direct196Nongrowth.NOPQGrowingBCompatibility.retained_B_growing_Q_sixth_profiles

