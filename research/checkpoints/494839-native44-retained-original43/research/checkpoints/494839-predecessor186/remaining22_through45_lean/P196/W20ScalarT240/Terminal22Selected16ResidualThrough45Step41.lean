import P196.W20ScalarT240.Terminal22Selected16ResidualThrough45Literals

namespace W20ScalarT240.Terminal22Selected16ResidualThrough45
open ExceptionalPrefix PrefixWindow45 PrefixTreeMembership PrefixTreeForest
open JointChargeSupport Terminal22Preimage171Earlier
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def part41_0 : List (List Nat) := [[2,7,10,7,12,10,11,8],[2,7,10,7,12,10,11,9],[2,7,10,7,12,10,11,10],[2,7,10,7,12,10,11,11],[2,7,10,7,12,10,11,12],[2,7,10,7,12,10,11,13],[2,7,10,7,12,10,11,15],[2,7,10,7,12,10,11,16],[2,7,10,7,12,10,11,17],[2,7,10,7,12,14,7,3],[2,7,10,7,12,14,7,4],[2,7,10,7,12,14,7,5],[2,7,10,7,12,14,7,6],[2,7,10,7,12,15,8,3],[2,7,10,7,12,15,8,4],[2,7,10,7,12,15,8,5]]

theorem part41_0_ok :
    forestStepClaim 41 part41_0 pForest42 (lateOneGuard 42) := by
  decide +kernel

#print axioms part41_0_ok

def part41_1 : List (List Nat) := [[2,7,10,7,12,15,8,6],[2,7,10,7,12,15,13,15],[2,7,10,7,12,15,14,7],[2,7,10,7,12,15,14,8],[2,7,10,7,12,15,14,9],[2,7,10,7,12,15,14,10],[2,7,10,7,12,15,14,11],[2,7,10,7,12,15,14,12],[2,7,10,7,12,15,14,13],[2,7,10,7,12,15,14,14],[2,7,10,7,12,15,14,15],[2,7,10,7,12,15,14,16],[2,7,10,7,12,15,14,17],[2,7,10,7,12,15,15,8],[2,7,10,7,12,15,15,9],[2,7,10,7,12,15,15,10]]

theorem part41_1_ok :
    forestStepClaim 41 part41_1 pForest42 (lateOneGuard 42) := by
  decide +kernel

#print axioms part41_1_ok

def part41_2 : List (List Nat) := [[2,7,10,7,12,15,15,11],[2,7,10,7,12,15,15,12],[2,7,10,7,12,15,15,13],[2,7,10,7,12,15,15,14],[2,7,10,7,12,15,15,15],[2,7,10,7,12,15,15,16],[2,7,10,7,12,15,15,17],[2,7,10,7,12,15,15,18],[2,7,10,7,12,16,13,11],[2,7,10,7,12,16,13,12],[2,7,10,8,8,9,13,10],[2,7,10,8,8,9,13,11],[2,7,10,8,8,9,13,12],[2,7,10,8,8,9,13,13],[2,7,10,8,8,9,13,14],[2,7,10,8,8,9,13,15]]

theorem part41_2_ok :
    forestStepClaim 41 part41_2 pForest42 (lateOneGuard 42) := by
  decide +kernel

#print axioms part41_2_ok

def part41_3 : List (List Nat) := [[2,7,10,8,8,9,13,16],[2,7,10,8,8,9,14,7],[2,7,10,8,8,9,14,8],[2,7,10,8,8,9,14,9],[2,7,10,8,8,9,14,10],[2,7,10,8,8,9,14,11],[2,7,10,8,8,9,14,12],[2,7,10,8,8,9,14,13],[2,7,10,8,8,9,14,14],[2,7,10,8,8,9,14,15],[2,7,10,8,8,11,16,9],[2,7,10,8,8,11,16,10],[2,7,10,8,8,11,16,11],[2,7,10,8,8,11,16,12],[2,7,10,8,8,11,16,13],[2,7,10,8,8,11,16,14]]

theorem part41_3_ok :
    forestStepClaim 41 part41_3 pForest42 (lateOneGuard 42) := by
  decide +kernel

#print axioms part41_3_ok

def part41_4 : List (List Nat) := [[2,7,10,8,8,11,16,15],[2,7,10,8,8,11,16,16],[2,7,10,8,8,11,16,17],[2,7,10,8,8,11,16,18],[2,7,10,8,8,11,17,9],[2,7,10,8,8,11,17,10],[2,7,10,8,8,11,17,11],[2,7,10,8,8,11,17,12],[2,7,10,8,8,11,17,18],[2,7,10,8,8,11,18,9]]

theorem part41_4_ok :
    forestStepClaim 41 part41_4 pForest42 (lateOneGuard 42) := by
  decide +kernel

#print axioms part41_4_ok

theorem source_rows41 : pAt41 = part41_0 ++ part41_1 ++ part41_2 ++ part41_3 ++ part41_4 := by
  rfl

#print axioms source_rows41

theorem step41 :
    forestStepClaim 41 pAt41 pForest42 (lateOneGuard 42) := by
  rw [source_rows41]
  exact (append_sources 41 part41_0 (part41_1 ++ part41_2 ++ part41_3 ++ part41_4) pForest42 (lateOneGuard 42) part41_0_ok (append_sources 41 part41_1 (part41_2 ++ part41_3 ++ part41_4) pForest42 (lateOneGuard 42) part41_1_ok (append_sources 41 part41_2 (part41_3 ++ part41_4) pForest42 (lateOneGuard 42) part41_2_ok (append_sources 41 part41_3 (part41_4) pForest42 (lateOneGuard 42) part41_3_ok part41_4_ok))))

#print axioms step41

end W20ScalarT240.Terminal22Selected16ResidualThrough45
