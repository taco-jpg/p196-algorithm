import P196.W20ScalarT240.Terminal22Selected16ResidualThrough45Literals

namespace W20ScalarT240.Terminal22Selected16ResidualThrough45
open ExceptionalPrefix PrefixWindow45 PrefixTreeMembership PrefixTreeForest
open JointChargeSupport Terminal22Preimage171Earlier
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def part39_0 : List (List Nat) := [[10,9,13,1,6,14,2,10,15],[10,9,13,1,6,14,2,10,16],[10,9,13,1,6,14,3,3,9],[10,9,13,1,6,14,3,3,10],[10,9,13,1,6,14,3,3,11],[10,9,13,1,6,14,3,3,12],[10,9,13,1,6,14,3,3,13],[10,9,13,1,6,14,3,3,14],[10,9,13,1,6,14,3,3,15],[10,9,13,1,6,14,3,3,16],[10,9,13,1,6,14,3,3,17],[10,9,13,1,6,14,3,3,18],[10,9,13,1,6,14,3,4,0],[10,9,13,1,6,14,3,4,1],[10,9,13,1,6,14,3,4,2],[10,9,13,1,6,14,3,4,3]]

theorem part39_0_ok :
    forestStepClaim 39 part39_0 pForest40 (lateOneGuard 40) := by
  decide +kernel

#print axioms part39_0_ok

def part39_1 : List (List Nat) := [[10,9,13,1,6,14,3,4,4],[10,9,13,1,6,14,3,4,5],[10,9,13,1,6,14,3,4,6],[10,9,13,1,6,14,3,5,1],[10,9,13,1,6,14,3,5,2],[10,9,13,1,6,14,3,12,17],[10,9,13,1,6,14,5,9,3],[10,9,13,1,6,14,5,9,4],[10,9,13,1,6,14,5,9,5],[10,9,13,1,6,14,5,9,6],[10,9,13,1,7,6,3,8,6],[10,9,13,1,7,6,3,8,7],[10,9,13,1,7,6,3,8,8],[10,9,13,1,7,6,3,8,9],[10,9,13,1,7,6,3,8,10],[10,9,13,1,7,6,3,8,11]]

theorem part39_1_ok :
    forestStepClaim 39 part39_1 pForest40 (lateOneGuard 40) := by
  decide +kernel

#print axioms part39_1_ok

def part39_2 : List (List Nat) := [[10,9,13,1,7,6,3,8,12],[10,9,13,1,7,6,3,8,13],[10,9,13,1,7,6,4,4,2],[10,9,13,1,7,6,4,4,4],[10,9,13,1,7,6,4,4,5],[10,9,13,1,7,6,4,4,6],[10,9,13,1,7,6,4,4,7],[10,9,13,1,7,6,4,4,8],[10,9,13,1,7,6,4,4,9],[10,9,13,1,7,6,4,4,10],[10,9,13,1,7,6,4,4,11]]

theorem part39_2_ok :
    forestStepClaim 39 part39_2 pForest40 (lateOneGuard 40) := by
  decide +kernel

#print axioms part39_2_ok

theorem source_rows39 : pAt39 = part39_0 ++ part39_1 ++ part39_2 := by
  rfl

#print axioms source_rows39

theorem step39 :
    forestStepClaim 39 pAt39 pForest40 (lateOneGuard 40) := by
  rw [source_rows39]
  exact (append_sources 39 part39_0 (part39_1 ++ part39_2) pForest40 (lateOneGuard 40) part39_0_ok (append_sources 39 part39_1 (part39_2) pForest40 (lateOneGuard 40) part39_1_ok part39_2_ok))

#print axioms step39

end W20ScalarT240.Terminal22Selected16ResidualThrough45
