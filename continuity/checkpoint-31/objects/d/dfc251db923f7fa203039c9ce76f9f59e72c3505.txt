import P196.Actual196C2BOneJZeroPositiveBoundaryScalar

open Actual196C2BOneJZeroPositiveBoundaryScalar

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (delta e6 a6 p6 c6 e7 a7 p7 c7 er6 ar6 pr6 er7 ar7 pr7 ar8 pr8 : Nat)
    (_hd : delta≤1) (_her7 : er7≤1) (_har7 : ar7≤1)
    (_hpr7 : pr7≤1) (_har8 : ar8≤1) (_hpr8 : pr8≤1)
    (_hE6 : e6=SevenColumn.lowDigit 16 0+SevenColumn.lowDigit 16 delta)
    (_hEr6 : SevenColumn.carry e6 er7=er6)
    (_hA6 : a6=SevenColumn.lowDigit e6 1+SevenColumn.lowDigit 16 er6)
    (_hAr6 : SevenColumn.carry a6 ar7=ar6)
    (_hP6 : p6=SevenColumn.lowDigit a6 0+SevenColumn.lowDigit 6 ar6)
    (_hPr6 : SevenColumn.carry p6 pr7=pr6)
    (_hC6 : c6=SevenColumn.lowDigit p6 1+SevenColumn.lowDigit 11 pr6)
    (_hE7 : e7=SevenColumn.lowDigit 9 1+SevenColumn.lowDigit 9 delta)
    (_hA7 : a7=SevenColumn.lowDigit e7 (SevenColumn.carry e6 1)+
      SevenColumn.lowDigit e6 er7)
    (_hAr7 : SevenColumn.carry a7 ar8=ar7)
    (_hP7 : p7=SevenColumn.lowDigit a7 (SevenColumn.carry a6 0)+
      SevenColumn.lowDigit a6 ar7)
    (_hPr7 : SevenColumn.carry p7 pr8=pr7)
    (_hC7 : c7=SevenColumn.lowDigit p7 (SevenColumn.carry p6 1)+
      SevenColumn.lowDigit p6 pr7),
  (c6=9 ∧ (c7=10 ∨ c7=11)) ∨ c6=10 :=
  Actual196C2BOneJZeroPositiveBoundaryScalar.positive_terminal_seventh_cases

#check Actual196C2BOneJZeroPositiveBoundaryScalar.positive_terminal_seventh_cases
#print axioms Actual196C2BOneJZeroPositiveBoundaryScalar.positive_terminal_seventh_cases

example : ∀ (c6 c7 b6 b7 d5 d6 d7 r5 s5 rc7 rc8 rb6 rb7 rb8 rd6 rd7 rd8 rr5 rr6 : Nat)
    (_hc : (c6=9 ∧ (c7=10 ∨ c7=11)) ∨ c6=10)
    (_hrc7 : rc7≤1) (_hrc8 : rc8≤1) (_hrb7 : rb7≤1) (_hrb8 : rb8≤1)
    (_hrd7 : rd7≤1) (_hrd8 : rd8≤1) (_hrr6 : rr6≤1)
    (_hCr6 : SevenColumn.carry c6 rc7=1)
    (_hB6 : b6=SevenColumn.lowDigit c6 0+SevenColumn.lowDigit c6 rc7)
    (_hB7 : b7=SevenColumn.lowDigit c7 (SevenColumn.carry c6 0)+
      SevenColumn.lowDigit c7 rc8)
    (_hBr6 : SevenColumn.carry b6 rb7=rb6)
    (_hBr7 : SevenColumn.carry b7 rb8=rb7)
    (_hD5 : d5=SevenColumn.lowDigit 15 1+SevenColumn.lowDigit 15 rb6)
    (_hD6 : d6=SevenColumn.lowDigit b6 1+SevenColumn.lowDigit b6 rb7)
    (_hD7 : d7=SevenColumn.lowDigit b7 (SevenColumn.carry b6 1)+
      SevenColumn.lowDigit b7 rb8)
    (_hDr6 : SevenColumn.carry d6 rd7=rd6)
    (_hDr7 : SevenColumn.carry d7 rd8=rd7)
    (_hR5 : r5=SevenColumn.lowDigit d5 0+SevenColumn.lowDigit d5 rd6)
    (_hRr5 : SevenColumn.carry r5 rr6=rr5)
    (_hS5 : s5=SevenColumn.lowDigit r5 0+SevenColumn.lowDigit 4 rr5),
  s5=6 :=
  Actual196C2BOneJZeroPositiveBoundaryScalar.original_jzero_successor_sixth

#check Actual196C2BOneJZeroPositiveBoundaryScalar.original_jzero_successor_sixth
#print axioms Actual196C2BOneJZeroPositiveBoundaryScalar.original_jzero_successor_sixth

#check @Actual196C2BOneJZeroPositiveBoundaryScalar.positive_terminal_seventh_cases
#check @Actual196C2BOneJZeroPositiveBoundaryScalar.original_jzero_successor_sixth
