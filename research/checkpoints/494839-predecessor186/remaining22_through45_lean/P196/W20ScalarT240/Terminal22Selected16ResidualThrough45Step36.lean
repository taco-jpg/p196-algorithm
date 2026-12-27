import P196.W20ScalarT240.Terminal22Selected16ResidualThrough45Literals

namespace W20ScalarT240.Terminal22Selected16ResidualThrough45
open ExceptionalPrefix PrefixWindow45 PrefixTreeMembership PrefixTreeForest
open JointChargeSupport Terminal22Preimage171Earlier
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def part36_0 : List (List Nat) := [[13,17,3,1,13,17,11,12,13,15],[13,17,3,1,13,17,11,12,13,16],[13,17,3,1,13,17,11,12,13,17],[13,17,3,1,13,17,11,12,13,18],[13,17,3,1,13,17,11,12,9,15],[13,17,3,1,13,17,11,12,9,16],[13,17,3,1,13,17,11,12,16,13],[13,17,3,1,13,17,11,12,16,14],[13,17,3,1,13,17,11,12,16,15],[13,17,3,1,13,17,11,12,16,16],[13,17,3,1,13,17,10,13,18,18],[13,17,3,1,13,17,10,14,9,9],[13,17,3,1,13,17,10,15,0,0],[13,17,3,1,13,17,10,15,0,1],[13,17,3,1,13,17,10,14,9,0],[13,17,3,1,13,17,10,14,9,1]]

theorem part36_0_ok :
    forestStepClaim 36 part36_0 pForest37 (lateOneGuard 37) := by
  decide +kernel

#print axioms part36_0_ok

def part36_1 : List (List Nat) := [[13,17,3,1,13,17,10,14,9,2],[13,17,3,1,13,17,10,14,9,3],[13,17,3,1,13,17,10,14,9,4],[13,17,3,1,13,17,10,14,9,5],[13,17,3,1,13,17,10,14,9,6],[13,17,3,1,13,17,10,14,9,7]]

theorem part36_1_ok :
    forestStepClaim 36 part36_1 pForest37 (lateOneGuard 37) := by
  decide +kernel

#print axioms part36_1_ok

theorem source_rows36 : pAt36 = part36_0 ++ part36_1 := by
  rfl

#print axioms source_rows36

theorem step36 :
    forestStepClaim 36 pAt36 pForest37 (lateOneGuard 37) := by
  rw [source_rows36]
  exact (append_sources 36 part36_0 (part36_1) pForest37 (lateOneGuard 37) part36_0_ok part36_1_ok)

#print axioms step36

end W20ScalarT240.Terminal22Selected16ResidualThrough45
