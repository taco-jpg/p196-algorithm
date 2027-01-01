import P196.Actual196NongrowthAdjacency.FourThirteenThirdModeRestriction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.TenThreeZeroFourThirteenHistory
open P196.Actual196NongrowthAdjacency.FourThirteenThirdModeRestriction
set_option autoImplicit false
set_option Elab.async false

#check @P196.Actual196NongrowthAdjacency.FourThirteenThirdModeRestriction.bzero_growing_third_bits
example
    (r z : Nat) (rBit : r≤1) (zBit : z≤1) (s : List Nat)
    (history : OverflowTail [10,14,11+2*r,5*r+2*z] s 11 1 1) :
    r=1 ∧ z=1 :=
  P196.Actual196NongrowthAdjacency.FourThirteenThirdModeRestriction.bzero_growing_third_bits r z rBit zBit s history
#print axioms P196.Actual196NongrowthAdjacency.FourThirteenThirdModeRestriction.bzero_growing_third_bits

#check @P196.Actual196NongrowthAdjacency.FourThirteenThirdModeRestriction.bone_nongrowing_third_earlier_growing_bits
example
    (r z : Nat) (rBit : r≤1) (zBit : z≤1) (s : List Nat)
    (history : OverflowTail [5,7,5+r,10+(5+5*r+2*z)/2] s 10 1 1) :
    r=0 ∧ z=0 :=
  P196.Actual196NongrowthAdjacency.FourThirteenThirdModeRestriction.bone_nongrowing_third_earlier_growing_bits r z rBit zBit s history
#print axioms P196.Actual196NongrowthAdjacency.FourThirteenThirdModeRestriction.bone_nongrowing_third_earlier_growing_bits

#check @P196.Actual196NongrowthAdjacency.FourThirteenThirdModeRestriction.actual_four_thirteen_third_mode_history
example
    (t L b r z : Nat) (d : Nat → Nat)
    (bBit : b<2) (rBit : r≤1) (zBit : z≤1) (room : 6≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=[2,10,14,11+2*r,5*b+5*r+2*z]) :
    ∃ e K mode, ThirdModeHistory t L b r z d e K mode :=
  P196.Actual196NongrowthAdjacency.FourThirteenThirdModeRestriction.actual_four_thirteen_third_mode_history t L b r z d bBit rBit zBit room can word
#print axioms P196.Actual196NongrowthAdjacency.FourThirteenThirdModeRestriction.actual_four_thirteen_third_mode_history

example
    (t L b r z : Nat) (d e : Nat → Nat) (K mode : Nat) :
    P196.Actual196NongrowthAdjacency.FourThirteenThirdModeRestriction.ThirdModeHistory t L b r z d e K mode ↔
      (b<2 ∧ r≤1 ∧ z≤1 ∧
  Canonical (orbit 196 t) d L ∧
  wordPrefix (columnSum d L) 5=[2,10,14,11+2*r,5*b+5*r+2*z] ∧
  PreviousColumnRow t L d e K mode ∧ mode<2 ∧
  (mode=0 → K=L ∧
    wordPrefix (columnSum e K) 5=[1,5,7,5+r,10+(5*b+5*r+2*z)/2] ∧
    (b=1 → r=0 ∧ z=0)) ∧
  (mode=1 → K+1=L ∧ (b=0 → r=1 ∧ z=1))) := Iff.rfl

