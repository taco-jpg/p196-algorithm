import P196.W20ScalarT240.Terminal22Selected16ResidualThrough45Literals

namespace W20ScalarT240.Terminal22Selected16ResidualThrough45
open ExceptionalPrefix PrefixWindow45 PrefixTreeMembership PrefixTreeForest
open JointChargeSupport Terminal22Preimage171Earlier
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def part37_0 : List (List Nat) := [[12,11,4,5,12,9,5,13,18],[12,11,4,5,12,9,6,4,9],[12,11,4,5,12,9,6,4,10],[12,11,4,5,12,9,6,4,11],[12,11,4,5,12,9,6,4,12],[12,11,4,5,12,9,6,4,13],[12,11,4,5,12,9,6,4,14],[12,11,4,5,12,9,6,4,15],[12,11,4,5,12,9,6,4,16],[12,11,4,5,12,9,6,4,17],[12,11,4,5,12,9,6,5,0],[12,11,4,5,12,9,7,6,0],[12,11,4,5,12,9,7,6,1],[12,11,4,5,12,10,5,3,6],[12,11,4,5,12,10,5,3,7],[12,11,4,5,12,10,5,7,10]]

theorem part37_0_ok :
    forestStepClaim 37 part37_0 pForest38 (lateOneGuard 38) := by
  decide +kernel

#print axioms part37_0_ok

def part37_1 : List (List Nat) := [[12,11,4,5,12,10,5,7,11],[12,11,4,5,12,10,5,7,12],[12,11,4,5,12,10,5,7,13],[12,11,4,5,12,10,5,10,11],[12,11,4,5,12,10,5,10,12],[12,11,4,5,12,10,5,10,13],[12,11,4,5,12,10,5,10,14]]

theorem part37_1_ok :
    forestStepClaim 37 part37_1 pForest38 (lateOneGuard 38) := by
  decide +kernel

#print axioms part37_1_ok

theorem source_rows37 : pAt37 = part37_0 ++ part37_1 := by
  rfl

#print axioms source_rows37

theorem step37 :
    forestStepClaim 37 pAt37 pForest38 (lateOneGuard 38) := by
  rw [source_rows37]
  exact (append_sources 37 part37_0 (part37_1) pForest38 (lateOneGuard 38) part37_0_ok part37_1_ok)

#print axioms step37

end W20ScalarT240.Terminal22Selected16ResidualThrough45
