import P196.Actual196FirstGrowingFifteenEThreeNinthCoupling

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenEThreeNinthScalar
open Actual196FirstGrowingFifteenEThreePortsCoupling
open Actual196FirstGrowingFifteenHeadEighteenNextPorts
open Actual196FirstGrowingFifteenEThreeNinthCoupling

example
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (hp : FifteenEThreePortsFrame K S L N M V v q j I H G F E A P C
      a b c d e f g h)
    (ht : FifteenHeadEighteenNextFrame R K S L r q j I
      a b c d e f g h x y z v0 w n)
    (hR : 9≤R) :
    FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n := by
  exact Actual196FirstGrowingFifteenEThreeNinthCoupling.refine_fifteen_e_three_ninth_ports R K S L N M V v r q j I H G F E A P C a b c d e f g h x y z v0 w n hp ht hR

example
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n) :
    FifteenEThreePortsFrame K S L N M V v q j I H G F E A P C a b c d e f g h ∧
    FifteenHeadEighteenNextFrame R K S L r q j I a b c d e f g h x y z v0 w n := by
  exact Actual196FirstGrowingFifteenEThreeNinthCoupling.fifteen_e_three_ninth_preserves R K S L N M V v r q j I H G F E A P C a b c d e f g h x y z v0 w n history

#print axioms Actual196FirstGrowingFifteenEThreeNinthCoupling.refine_fifteen_e_three_ninth_ports
#print axioms Actual196FirstGrowingFifteenEThreeNinthCoupling.fifteen_e_three_ninth_preserves

#check @Actual196FirstGrowingFifteenEThreeNinthCoupling.refine_fifteen_e_three_ninth_ports
#check @Actual196FirstGrowingFifteenEThreeNinthCoupling.fifteen_e_three_ninth_preserves
