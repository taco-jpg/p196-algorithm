import P196.Direct196Nongrowth.NOPQRetainedBCompatibility
open DecimalDigits FoldedDecimal SevenColumnProjection
open P196.Direct196Nongrowth.NOPQMixedSixthProfiles
set_option autoImplicit false
set_option Elab.async false

example
    (p o n m : Nat → Nat) (W : Nat)
    (hp : Admissible W p) (ho : Admissible W o)
    (hn : Admissible (W + 1) n) (hW : 6 < W)
    (hPZero : carry p W = 0) (hOGrow : carry o W = 1)
    (hNZero : carry n (W + 1) = 0)
    (hPO : ∀ i, i < W → nextColumns p W i = o i)
    (hON : ∀ i, i < W + 1 → nextColumns o W i = n i)
    (hNM : ∀ i, i < W + 1 → nextColumns n (W + 1) i = m i)
    (hOP : (wordPrefix o 6, wordPrefix p 6) ∈
      Direct196Nongrowth.FirstJSixColumnImmediatePCuts.survivingOPPairs)
    (hNO : (wordPrefix n 6, wordPrefix o 6) ∈
      Direct196Nongrowth.FirstJSixColumnImmediateOCuts.survivingNOPairs)
    (hMN : (wordPrefix m 6, wordPrefix n 6) ∈
      Direct196Nongrowth.FirstJSixColumnImmediateNCuts.survivingMNPairs)
    (hB : wordPrefix p 6 = [8,14,13,9,4,2])  : carry p 7 = 1 ∧ carry o (W - 6) = carry o 7 ∧
    NineProfiles (p 6) (o 6) (n 6) (carry p (W - 7)) (carry o 7) := by
  exact P196.Direct196Nongrowth.NOPQRetainedBCompatibility.retained_B_sixth_profiles
    p o n m W hp ho hn hW hPZero hOGrow hNZero hPO hON hNM hOP hNO hMN hB

#print axioms P196.Direct196Nongrowth.NOPQRetainedBCompatibility.retained_B_sixth_profiles
