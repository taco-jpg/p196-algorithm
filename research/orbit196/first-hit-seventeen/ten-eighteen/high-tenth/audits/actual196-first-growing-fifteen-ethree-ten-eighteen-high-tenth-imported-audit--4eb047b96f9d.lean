import P196.Actual196FirstGrowingFifteenEThreeTenEighteenHighTenth

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenEThreeNinthCoupling
open Actual196FirstGrowingFifteenEThreeNinthActual
open Actual196FirstGrowingFifteenEThreeTenEightIncoming
open Actual196FirstGrowingFifteenEThreeTenEighteenBoundary
open Actual196C2BOneHighSeventhTerminalEight

open Actual196FirstGrowingFifteenEThreeTenEighteenHighTenth

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (i h g f u v w z hr10 gr10 fr10 f9 : Nat)
    (hi : i≤9) (hu : u≤1) (hv : v≤1) (hw : w≤1) (hz : z≤1)
    (hIcarry : SevenColumn.carry i u=0)
    (hIH : h=SevenColumn.lowDigit i 1+SevenColumn.lowDigit i u)
    (hHG : g=SevenColumn.lowDigit h 1+SevenColumn.lowDigit h v)
    (hGF : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g w)
    (hHcarry : hr10=SevenColumn.carry h v)
    (hGcarry : gr10=SevenColumn.carry g w)
    (hFcarry : fr10=SevenColumn.carry f z)
    (hF9 : f9=8+2*hr10+gr10)
    (hhigh : SevenColumn.carry f9 fr10=1) :
    HighTenthPorts i f9 fr10 :=
  @Actual196FirstGrowingFifteenEThreeTenEighteenHighTenth.high_tenth_scalar i h g f u v w z hr10 gr10 fr10 f9 hi hu hv hw hz hIcarry hIH hHG hGF hHcarry hGcarry hFcarry hF9 hhigh

#check @Actual196FirstGrowingFifteenEThreeTenEighteenHighTenth.high_tenth_scalar
#print axioms Actual196FirstGrowingFifteenEThreeTenEighteenHighTenth.high_tenth_scalar

example
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n)
    (hi7 : I 7=10)
    (incoming : TenEightIncomingCases (I 9) (q 8) (q 9) (j 8) (j 9)
      (DecimalDigits.carry q (K-8)) (DecimalDigits.carry q (K-9))
      (DecimalDigits.carry j (S-9)))
    (hi9 : I 9=18) (hg8 : G 8=9)
    (hgr9 : DecimalDigits.carry G (L-9)=1) (hc7 : C 7=15) :
    FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n ∧
    HighTenthPorts (I 10) (F 9) (DecimalDigits.carry F (L-10)) :=
  @Actual196FirstGrowingFifteenEThreeTenEighteenHighTenth.ten_eighteen_high_successor_tenth_word R K S L N M V v r q j I H G F E A P C a b c d e f g h x y z v0 w n history hi7 incoming hi9 hg8 hgr9 hc7

#check @Actual196FirstGrowingFifteenEThreeTenEighteenHighTenth.ten_eighteen_high_successor_tenth_word
#print axioms Actual196FirstGrowingFifteenEThreeTenEighteenHighTenth.ten_eighteen_high_successor_tenth_word

example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=10) (hs5 : columnSum s W0 5=8)
    (hi9 : columnSum i L 9=18) (hc7 : columnSum c V 7=15) :
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    HighTenthPorts (columnSum i L 10) (columnSum f L 9)
      (DecimalDigits.carry (columnSum f L) (L-10)) ∧
    2≤columnSum i L 10 ∧ columnSum i L 10≤9 :=
  @Actual196FirstGrowingFifteenEThreeTenEighteenHighTenth.actual_ten_eighteen_high_successor_tenth t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5 hi9 hc7

#check @Actual196FirstGrowingFifteenEThreeTenEighteenHighTenth.actual_ten_eighteen_high_successor_tenth
#print axioms Actual196FirstGrowingFifteenEThreeTenEighteenHighTenth.actual_ten_eighteen_high_successor_tenth

#check @Actual196FirstGrowingFifteenEThreeTenEighteenHighTenth.high_tenth_scalar
#check @Actual196FirstGrowingFifteenEThreeTenEighteenHighTenth.ten_eighteen_high_successor_tenth_word
#check @Actual196FirstGrowingFifteenEThreeTenEighteenHighTenth.actual_ten_eighteen_high_successor_tenth
