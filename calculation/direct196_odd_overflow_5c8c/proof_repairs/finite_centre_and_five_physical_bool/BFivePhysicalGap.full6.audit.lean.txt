import P196.Direct196Overflow.BFivePhysicalGap
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open NormalizationBridge
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroProductChoiceCompleteness
open Direct196Overflow.AZeroMinimalPrefixCarryProduct
open Direct196Overflow.BFiveMinimalGapParity
open Direct196Overflow.BFivePhysicalGap
set_option autoImplicit false
set_option Elab.async false

#check (physical_five_column :
  ∀ (L : Nat) (q : Nat → Nat → Nat) (i : Nat)
    (h : FivePhysical L q) (hi : i<L-2),
    ProductColumn (fiveStates L q i) (fiveInputs q i)
      (fiveStates L q (i+1)) (q 0 i) ∧
    (fiveInputs q i,fiveStates L q (i+1)) ∈
      productStep (fiveStates L q i) (q 0 i))
#print axioms Direct196Overflow.BFivePhysicalGap.physical_five_column

#check (physical_zero_reach :
  ∀ (L m : Nat) (q : Nat → Nat → Nat)
    (hm : 4≤m) (hw : 2*m+9≤L) (h : FivePhysical L q)
    (hp : wordPrefix (q 0) (m+4)=ZeroGapB.target m 11),
    ZeroReach (m-4) (fiveStates L q (m+2)))
#print axioms Direct196Overflow.BFivePhysicalGap.physical_zero_reach

#check (physical_odd_centre_test :
  ∀ (c : Nat) (q : Nat → Nat → Nat)
    (h : FivePhysical (2*c+3) q)
    (hout : q 0 c=11) (hcentre : q 0 (c+1)=0),
    oddCentreTest (fiveStates (2*c+3) q c)=true)
#print axioms Direct196Overflow.BFivePhysicalGap.physical_odd_centre_test

#check (physical_even_centre_test :
  ∀ (c : Nat) (q : Nat → Nat → Nat)
    (h : FivePhysical (2*c+2) q)
    (hbinary : q 0 c=0 ∨ q 0 c=11),
    evenCentreTest (fiveStates (2*c+2) q c)=true)
#print axioms Direct196Overflow.BFivePhysicalGap.physical_even_centre_test

#check (physical_gap_nine_even :
  ∀ (L m : Nat) (q : Nat → Nat → Nat)
    (hm : 4≤m) (hL : L=2*m+9) (h : FivePhysical L q)
    (hp : wordPrefix (q 0) (m+4)=ZeroGapB.target m 11)
    (hD : ∀ i, i<L → q 0 i=0 ∨ q 0 i=11),
    GapNinePhysical L m q)
#print axioms Direct196Overflow.BFivePhysicalGap.physical_gap_nine_even

#check (physical_gap_ten_impossible :
  ∀ (L m : Nat) (q : Nat → Nat → Nat)
    (hm : 4≤m) (hL : L=2*m+10) (h : FivePhysical L q)
    (hp : wordPrefix (q 0) (m+4)=ZeroGapB.target m 11)
    (hD : ∀ i, i<L → q 0 i=0 ∨ q 0 i=11),
    False)
#print axioms Direct196Overflow.BFivePhysicalGap.physical_gap_ten_impossible

