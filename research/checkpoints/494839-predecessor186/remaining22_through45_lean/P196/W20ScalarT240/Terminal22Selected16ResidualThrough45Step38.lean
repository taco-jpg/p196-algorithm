import P196.W20ScalarT240.Terminal22Selected16ResidualThrough45Literals

namespace W20ScalarT240.Terminal22Selected16ResidualThrough45
open ExceptionalPrefix PrefixWindow45 PrefixTreeMembership PrefixTreeForest
open JointChargeSupport Terminal22Preimage171Earlier
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def part38_0 : List (List Nat) := [[6,3,9,11,4,9,12,7,17],[6,3,9,11,4,9,12,7,18],[6,3,9,11,4,9,13,8,18],[6,3,9,11,4,9,13,9,0],[6,3,9,11,4,9,13,9,1],[6,3,9,11,4,9,13,9,2],[6,3,9,11,4,9,13,9,3],[6,3,9,11,4,9,13,9,4],[6,3,9,11,4,9,13,9,5],[6,3,9,11,4,9,13,9,6],[6,3,9,11,4,9,13,9,7],[6,3,9,11,4,9,13,9,8],[6,3,9,11,4,9,13,9,9],[6,3,9,11,4,9,13,9,10],[6,3,9,11,4,9,13,9,11],[6,3,9,11,4,9,13,9,12]]

theorem part38_0_ok :
    forestStepClaim 38 part38_0 pForest39 (lateOneGuard 39) := by
  decide +kernel

#print axioms part38_0_ok

def part38_1 : List (List Nat) := [[6,3,9,11,4,9,13,9,13],[6,3,9,11,4,9,13,9,14],[6,3,9,11,4,9,13,9,15],[6,3,9,11,4,9,13,10,0],[6,3,9,11,4,9,13,10,1],[6,3,9,11,4,9,15,12,0],[6,3,9,11,4,9,15,12,1],[6,3,9,11,4,9,15,12,2],[6,3,9,11,4,9,15,12,3],[6,3,9,11,5,1,11,6,12],[6,3,9,11,5,1,11,6,13],[6,3,9,11,5,1,11,6,14],[6,3,9,11,5,1,11,6,15],[6,3,9,11,5,1,11,15,0],[6,3,9,11,5,1,11,15,1],[6,3,9,11,5,1,11,15,2]]

theorem part38_1_ok :
    forestStepClaim 38 part38_1 pForest39 (lateOneGuard 39) := by
  decide +kernel

#print axioms part38_1_ok

def part38_2 : List (List Nat) := [[6,3,9,11,5,1,11,15,3],[6,3,9,11,5,1,11,15,4],[6,3,9,11,5,1,11,15,5],[6,3,9,11,5,1,11,15,6],[6,3,9,11,5,1,11,15,7],[6,3,9,11,5,1,12,1,3],[6,3,9,11,5,1,12,1,4],[6,3,9,11,5,1,12,1,5],[6,3,9,11,5,1,12,1,6],[6,3,9,11,5,1,12,1,7],[6,3,9,11,5,1,12,1,8],[6,3,9,11,5,1,12,1,9],[6,3,9,11,5,1,12,1,10]]

theorem part38_2_ok :
    forestStepClaim 38 part38_2 pForest39 (lateOneGuard 39) := by
  decide +kernel

#print axioms part38_2_ok

theorem source_rows38 : pAt38 = part38_0 ++ part38_1 ++ part38_2 := by
  rfl

#print axioms source_rows38

theorem step38 :
    forestStepClaim 38 pAt38 pForest39 (lateOneGuard 39) := by
  rw [source_rows38]
  exact (append_sources 38 part38_0 (part38_1 ++ part38_2) pForest39 (lateOneGuard 39) part38_0_ok (append_sources 38 part38_1 (part38_2) pForest39 (lateOneGuard 39) part38_1_ok part38_2_ok))

#print axioms step38

end W20ScalarT240.Terminal22Selected16ResidualThrough45
