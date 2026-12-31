import P196.Actual196FirstGrowingFifteenEThreeTwelveFiveOriginalNextScalar
open SevenColumn
open Actual196FirstGrowingFifteenEThreeTwelveFiveOriginalNextScalar

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FirstGrowingFifteenEThreeTwelveFiveOriginalNextScalar.five_original_r_pairs
example : ∀ (c9 c10 cr9 cr10 cr11 b8 b9 b10 br9 br10 br11
      d8 d9 d10 dr9 dr10 dr11 r8 r9 : Nat)
    (_hc : (c9=6 ∧ (c10=11 ∨ c10=12)) ∨ (c9=8 ∧ c10=16) ∨
      (c9=9 ∧ c10=9))
    (_hnine : c9=9 → cr9=0 ∧ cr10=0 ∧ cr11=0)
    (_hcr10 : cr10<2)
    (_hcr11 : cr11<2)
    (_hbr11 : br11<2)
    (_hdr11 : dr11<2)
    (_hCr9 : carry c9 cr10=cr9)
    (_hCr10 : carry c10 cr11=cr10)
    (_hB8 : b8=lowDigit 12 0+lowDigit 12 cr9)
    (_hB9 : b9=lowDigit c9 1+lowDigit c9 cr10)
    (_hB10 : b10=lowDigit c10 (carry c9 1)+lowDigit c10 cr11)
    (_hBr9 : carry b9 br10=br9)
    (_hBr10 : carry b10 br11=br10)
    (_hD8 : d8=lowDigit b8 1+lowDigit b8 br9)
    (_hD9 : d9=lowDigit b9 (carry b8 1)+lowDigit b9 br10)
    (_hD10 : d10=lowDigit b10 (carry b9 (carry b8 1))+lowDigit b10 br11)
    (_hDr9 : carry d9 dr10=dr9)
    (_hDr10 : carry d10 dr11=dr10)
    (_hR8 : r8=lowDigit d8 1+lowDigit d8 dr9)
    (_hR9 : r9=lowDigit d9 (carry d8 1)+lowDigit d9 dr10),
    FiveOriginalRPairs c9 c10 r8 r9 := by
  intro c9 c10 cr9 cr10 cr11 b8 b9 b10 br9 br10 br11 d8 d9 d10 dr9 dr10 dr11 r8 r9 hc hnine hcr10 hcr11 hbr11 hdr11 hCr9 hCr10 hB8 hB9 hB10 hBr9 hBr10 hD8 hD9 hD10 hDr9 hDr10 hR8 hR9
  exact Actual196FirstGrowingFifteenEThreeTwelveFiveOriginalNextScalar.five_original_r_pairs
    c9 c10 cr9 cr10 cr11 b8 b9 b10 br9 br10 br11 d8 d9 d10 dr9 dr10 dr11 r8 r9 hc hnine hcr10 hcr11 hbr11 hdr11 hCr9 hCr10 hB8 hB9 hB10 hBr9 hBr10 hD8 hD9 hD10 hDr9 hDr10 hR8 hR9
#print axioms Actual196FirstGrowingFifteenEThreeTwelveFiveOriginalNextScalar.five_original_r_pairs

#check @Actual196FirstGrowingFifteenEThreeTwelveFiveOriginalNextScalar.five_original_tail_outputs
example : ∀ (c9 c10 r8 r9 rr8 rr9 rr10 s8 s9 : Nat)
    (_hrr10 : rr10<2)
    (_hc : FiveOriginalRPairs c9 c10 r8 r9)
    (_hRr8 : carry r8 rr9=rr8)
    (_hRr9 : carry r9 rr10=rr9)
    (_hS8 : s8=lowDigit r8 0+lowDigit 0 rr8)
    (_hS9 : s9=lowDigit r9 (carry r8 0)+lowDigit r8 rr9),
    FiveOriginalTailCases c9 c10 r8 r9 s8 s9 := by
  intro c9 c10 r8 r9 rr8 rr9 rr10 s8 s9 hrr10 hc hRr8 hRr9 hS8 hS9
  exact Actual196FirstGrowingFifteenEThreeTwelveFiveOriginalNextScalar.five_original_tail_outputs
    c9 c10 r8 r9 rr8 rr9 rr10 s8 s9 hrr10 hc hRr8 hRr9 hS8 hS9
#print axioms Actual196FirstGrowingFifteenEThreeTwelveFiveOriginalNextScalar.five_original_tail_outputs


#check @Actual196FirstGrowingFifteenEThreeTwelveFiveOriginalNextScalar.five_original_r_pairs
#check @Actual196FirstGrowingFifteenEThreeTwelveFiveOriginalNextScalar.five_original_tail_outputs
