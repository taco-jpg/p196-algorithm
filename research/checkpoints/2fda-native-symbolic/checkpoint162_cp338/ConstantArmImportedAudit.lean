import P196.Actual196HighFourthEighteenGenuineConstantArm

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196HighFourthEighteenGenuineZeroThirdBit


set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196HighFourthEighteenGenuineConstantArm.actual_five_seven_fourteen_impossible
example
    (t L U : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[5,7,14,U]) : False := by
  exact @Actual196HighFourthEighteenGenuineConstantArm.actual_five_seven_fourteen_impossible t L U d hL hd hp

#print axioms Actual196HighFourthEighteenGenuineConstantArm.actual_five_seven_fourteen_impossible

#check @Actual196HighFourthEighteenGenuineConstantArm.actual_two_fourteen_eleven_bit_three_predecessors
example
    (t L b : Nat) (d : Nat → Nat) (hL : 6≤L) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[2,14,11,5+2*b]) :
    3≤t ∧ ∃ (e f q : Nat → Nat) (K : Nat),
      Canonical (orbit 196 (t-1)) e L ∧
      Canonical (orbit 196 ((t-1)-1)) f K ∧
      Canonical (orbit 196 (((t-1)-1)-1)) q K ∧
      K+1=L ∧ 5≤K ∧
      nextWidth (columnSum e L) L=L ∧
      (∀ j, j<L → nextColumns (columnSum e L) L j=columnSum d L j) ∧
      DecimalDigits.carry (columnSum e L) L=0 ∧
      nextWidth (columnSum f K) K=L ∧
      (∀ j, j<L → nextColumns (columnSum f K) K j=columnSum e L j) ∧
      DecimalDigits.carry (columnSum f K) K=1 ∧
      nextWidth (columnSum q K) K=K ∧
      (∀ j, j<K → nextColumns (columnSum q K) K j=columnSum f K j) ∧
      DecimalDigits.carry (columnSum q K) K=0 ∧
      wordPrefix (columnSum e L) 4=[1,7,5,12+b] ∧
      wordPrefix (columnSum f K) 4=[10,15,9,2+b] ∧
      wordPrefix (columnSum q K) 4=[5,7,9,11] := by
  exact @Actual196HighFourthEighteenGenuineConstantArm.actual_two_fourteen_eleven_bit_three_predecessors t L b d hL hb hd hp

#print axioms Actual196HighFourthEighteenGenuineConstantArm.actual_two_fourteen_eleven_bit_three_predecessors

#check @Actual196HighFourthEighteenGenuineConstantArm.actual_five_nine_three_bit_predecessor_with_constant_arm
example
    (t L b : Nat) (d : Nat → Nat) (hL : 6≤L) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[5,9,3,11+4*b]) :
    ∃ (o : Nat → Nat) (O : Nat),
      Canonical (orbit 196 (t-1)) o O ∧ 5≤O ∧
      nextWidth (columnSum o O) O=L ∧
      (∀ j, j<L → nextColumns (columnSum o O) O j=columnSum d L j) ∧
      ((DecimalDigits.carry (columnSum o O) O=0 ∧ O=L ∧
          wordPrefix (columnSum o O) 4=[2,14,11,5+2*b]) ∨
       (DecimalDigits.carry (columnSum o O) O=1 ∧ O+1=L ∧
          wordPrefix (columnSum o O) 4=[14,13,9,1+4*b])) ∧
      (DecimalDigits.carry (columnSum o O) O=0 →
        3≤t-1 ∧ ∃ (e f q : Nat → Nat) (K : Nat),
          Canonical (orbit 196 ((t-1)-1)) e O ∧
          Canonical (orbit 196 (((t-1)-1)-1)) f K ∧
          Canonical (orbit 196 ((((t-1)-1)-1)-1)) q K ∧
          K+1=O ∧ 5≤K ∧
          nextWidth (columnSum e O) O=O ∧
          (∀ j, j<O → nextColumns (columnSum e O) O j=columnSum o O j) ∧
          DecimalDigits.carry (columnSum e O) O=0 ∧
          nextWidth (columnSum f K) K=O ∧
          (∀ j, j<O → nextColumns (columnSum f K) K j=columnSum e O j) ∧
          DecimalDigits.carry (columnSum f K) K=1 ∧
          nextWidth (columnSum q K) K=K ∧
          (∀ j, j<K → nextColumns (columnSum q K) K j=columnSum f K j) ∧
          DecimalDigits.carry (columnSum q K) K=0 ∧
          wordPrefix (columnSum e O) 4=[1,7,5,12+b] ∧
          wordPrefix (columnSum f K) 4=[10,15,9,2+b] ∧
          wordPrefix (columnSum q K) 4=[5,7,9,11]) := by
  exact @Actual196HighFourthEighteenGenuineConstantArm.actual_five_nine_three_bit_predecessor_with_constant_arm t L b d hL hb hd hp

#print axioms Actual196HighFourthEighteenGenuineConstantArm.actual_five_nine_three_bit_predecessor_with_constant_arm

