import CompactRootBoundarySeparation
open W20Spatial Rec0Rotation
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactFreeOddRootBridge
set_option autoImplicit false

example (f : Block → Bit) :
    liftEighty (CompactVariableRoot.rootFamily f) ≠ zeroDonorProfile :=
  CompactRootBoundarySeparation.variable_root_ne_donor f

example (f a b e : Block → Bit) :
    liftEighty (CompactVariableRoot.outerProfile f a b e) ≠ zeroDonorProfile :=
  CompactRootBoundarySeparation.variable_outer_ne_donor f a b e

example :
    liftEighty (CompactRootSecondLayer.branchOneInner) ≠ zeroDonorProfile :=
  CompactRootBoundarySeparation.branch_one_ne_donor

example :
    liftEighty (CompactRootZeroLayer.branchZeroInner) ≠ zeroDonorProfile :=
  CompactRootBoundarySeparation.branch_zero_ne_donor

example (e : Block → Bit) :
    liftEighty (CompactRootZeroLayer.zeroOuterProfile e) ≠ zeroDonorProfile :=
  CompactRootBoundarySeparation.zero_outer_ne_donor e

example (c d : Block → Bit) :
    liftEighty (CompactRootSecondLayer.secondProfile c d) ≠ zeroDonorProfile :=
  CompactRootBoundarySeparation.second_profile_ne_donor c d

example (d e l : Block → Bit) :
    liftEighty (CompactRootOneThirdLayer.oneThirdProfile d e l) ≠ zeroDonorProfile :=
  CompactRootBoundarySeparation.one_third_ne_donor d e l

example (v : Block → Bit) :
    liftEighty (CompactRootOneThirdLayer.fourthProfile v) ≠ zeroDonorProfile :=
  CompactRootBoundarySeparation.fourth_profile_ne_donor v

example (h v : Block → Bit) :
    liftEighty (CompactRootZeroThirdLayer.zeroThirdProfile h v) ≠ zeroDonorProfile :=
  CompactRootBoundarySeparation.zero_third_ne_donor h v

example (v l a : Block → Bit) :
    liftEighty (CompactRootZeroFourthLayer.zeroFourthProfile v l a) ≠ zeroDonorProfile :=
  CompactRootBoundarySeparation.zero_fourth_ne_donor v l a

example (f : Block → Bit) :
    liftEighty (CompactRootOneFourthLayer.turnProfile f) ≠ zeroDonorProfile :=
  CompactRootBoundarySeparation.turn_profile_ne_donor f

example :
    liftEighty (separationLowProfile) ≠ zeroDonorProfile :=
  CompactRootBoundarySeparation.low_profile_ne_donor

example (z : Block → Bit) :
    liftEighty (separationLowSecond z) ≠ zeroDonorProfile :=
  CompactRootBoundarySeparation.low_second_ne_donor z

example :
    liftEighty (separationHighProfile) ≠ zeroDonorProfile :=
  CompactRootBoundarySeparation.high_profile_ne_donor

example (z v : Block → Bit) :
    liftEighty (separationHighSecond z v) ≠ zeroDonorProfile :=
  CompactRootBoundarySeparation.high_second_ne_donor z v

example :
    liftEighty (separationImpossibleProfile) ≠ zeroDonorProfile :=
  CompactRootBoundarySeparation.impossible_profile_ne_donor

example (z v : Block → Bit) :
    (liftEighty (separationHighSecond z v)) (0 : Time) = zeroDonorProfile 0 ↔
      (z (0 : Block)).val = 1 :=
  CompactRootBoundarySeparation.high_second_matches_donor_at_zero_iff z v

#print axioms Rec0Rotation.CompactRootBoundarySeparation.variable_root_ne_donor
#print axioms Rec0Rotation.CompactRootBoundarySeparation.variable_outer_ne_donor
#print axioms Rec0Rotation.CompactRootBoundarySeparation.branch_one_ne_donor
#print axioms Rec0Rotation.CompactRootBoundarySeparation.branch_zero_ne_donor
#print axioms Rec0Rotation.CompactRootBoundarySeparation.zero_outer_ne_donor
#print axioms Rec0Rotation.CompactRootBoundarySeparation.second_profile_ne_donor
#print axioms Rec0Rotation.CompactRootBoundarySeparation.one_third_ne_donor
#print axioms Rec0Rotation.CompactRootBoundarySeparation.fourth_profile_ne_donor
#print axioms Rec0Rotation.CompactRootBoundarySeparation.zero_third_ne_donor
#print axioms Rec0Rotation.CompactRootBoundarySeparation.zero_fourth_ne_donor
#print axioms Rec0Rotation.CompactRootBoundarySeparation.turn_profile_ne_donor
#print axioms Rec0Rotation.CompactRootBoundarySeparation.low_profile_ne_donor
#print axioms Rec0Rotation.CompactRootBoundarySeparation.low_second_ne_donor
#print axioms Rec0Rotation.CompactRootBoundarySeparation.high_profile_ne_donor
#print axioms Rec0Rotation.CompactRootBoundarySeparation.high_second_ne_donor
#print axioms Rec0Rotation.CompactRootBoundarySeparation.impossible_profile_ne_donor
#print axioms Rec0Rotation.CompactRootBoundarySeparation.high_second_matches_donor_at_zero_iff
