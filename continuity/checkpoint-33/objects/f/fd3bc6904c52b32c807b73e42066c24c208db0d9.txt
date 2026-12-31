import P196.Actual196FirstGrowingFifteenEThreePortsCoupling

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196FirstGrowingFifteenTwoMapCoupling
open Actual196FirstGrowingFifteenRemainingCoupling
open Actual196FirstGrowingFifteenEThreePortsScalar
open Actual196FirstGrowingFifteenEThreePortsCoupling

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (L N M V v : Nat) (I H G F E A P C : Nat → Nat)
    (_hs : FifteenRemainingTerminalFrame L N M V v I H G F E A P C)
    (_he3 : E 6=3)
    (_hselected : (I 7=10 ∧ DecimalDigits.carry I (L-8)=0) ∨
      (I 7=11 ∧ DecimalDigits.carry I (L-8)=1)), C 6=9 ∧ (C 7=10 ∨ C 7=11) :=
  @Actual196FirstGrowingFifteenEThreePortsCoupling.fifteen_e_three_selected_reverse_terminal

#check @Actual196FirstGrowingFifteenEThreePortsCoupling.fifteen_e_three_selected_reverse_terminal
#print axioms Actual196FirstGrowingFifteenEThreePortsCoupling.fifteen_e_three_selected_reverse_terminal

example : ∀ (K S L N M V v : Nat) (q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h : Nat)
    (_hi : FifteenTwoGrowingFrame K S L q j I a b c d e f g h)
    (_hs : FifteenRemainingTerminalFrame L N M V v I H G F E A P C)
    (_he3 : E 6=3) (_he : e=0) (_hq : q 7≤15)
    (_hcases : (I 7=10 ∧ DecimalDigits.carry I (L-8)=1) ∨
      (I 7=11 ∧ DecimalDigits.carry I (L-8)=0)), FifteenEThreePortsFrame K S L N M V v q j I H G F E A P C a b c d e f g h :=
  @Actual196FirstGrowingFifteenEThreePortsCoupling.refine_fifteen_e_three_ports

#check @Actual196FirstGrowingFifteenEThreePortsCoupling.refine_fifteen_e_three_ports
#print axioms Actual196FirstGrowingFifteenEThreePortsCoupling.refine_fifteen_e_three_ports

example : ∀ (K S L N M V v : Nat) (q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h : Nat)
    (_history : FifteenEThreePortsFrame K S L N M V v q j I H G F E A P C a b c d e f g h), FifteenRemainingTerminalFrame L N M V v I H G F E A P C ∧
      FifteenTwoGrowingFrame K S L q j I a b c d e f g h :=
  @Actual196FirstGrowingFifteenEThreePortsCoupling.fifteen_e_three_ports_preserves

#check @Actual196FirstGrowingFifteenEThreePortsCoupling.fifteen_e_three_ports_preserves
#print axioms Actual196FirstGrowingFifteenEThreePortsCoupling.fifteen_e_three_ports_preserves

#check @Actual196FirstGrowingFifteenEThreePortsCoupling.fifteen_e_three_selected_reverse_terminal
#check @Actual196FirstGrowingFifteenEThreePortsCoupling.refine_fifteen_e_three_ports
#check @Actual196FirstGrowingFifteenEThreePortsCoupling.fifteen_e_three_ports_preserves
