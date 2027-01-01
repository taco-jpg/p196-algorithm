import P196.Actual196SixThirteenOneNineFirstFamily

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196SixThirteenOneNineFirstFamily

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196SixThirteenOneNineFirstFamily.actual_three_six_ten_first_family_incoming
example
    (t L n B C : Nat) (d : Nat → Nat) (hL : 9≤L) (hn : n<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=[3,6,9,13,10,B,C])
    (hcase : (B=4 ∧ C=6+n) ∨ (B=9 ∧ C=6)) :
    FirstFamilyGrowingIncoming t L n B C d :=
  Actual196SixThirteenOneNineFirstFamily.actual_three_six_ten_first_family_incoming t L n B C d hL hn hd hp hcase
#print axioms Actual196SixThirteenOneNineFirstFamily.actual_three_six_ten_first_family_incoming

#check @Actual196SixThirteenOneNineFirstFamily.actual_six_thirteen_one_nine_first_family_incoming
example
    (t L n : Nat) (d : Nat → Nat) (hL : 9≤L) (hn : n<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=[6,13,9,7,1,9,13+n]) :
    FirstFamilyTwoStepActualHistory t L n d :=
  Actual196SixThirteenOneNineFirstFamily.actual_six_thirteen_one_nine_first_family_incoming t L n d hL hn hd hp
#print axioms Actual196SixThirteenOneNineFirstFamily.actual_six_thirteen_one_nine_first_family_incoming

#check @Actual196SixThirteenOneNineFirstFamily.actual_three_six_ten_first_family_incoming
#check @Actual196SixThirteenOneNineFirstFamily.actual_six_thirteen_one_nine_first_family_incoming
