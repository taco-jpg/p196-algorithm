import P196.W20ScalarT240.Terminal22Selected16ResidualThrough45Step36
import P196.W20ScalarT240.Terminal22Selected16ResidualThrough45Step37
import P196.W20ScalarT240.Terminal22Selected16ResidualThrough45Step38
import P196.W20ScalarT240.Terminal22Selected16ResidualThrough45Step39
import P196.W20ScalarT240.Terminal22Selected16ResidualThrough45Step40
import P196.W20ScalarT240.Terminal22Selected16ResidualThrough45Step41
import P196.W20ScalarT240.Terminal22Selected16ResidualThrough45Step42
import P196.W20ScalarT240.Terminal22Selected16ResidualThrough45Step43
import P196.W20ScalarT240.Terminal22Selected16ResidualThrough45Step44

namespace W20ScalarT240.Terminal22Selected16ResidualThrough45
open ExceptionalPrefix PrefixWindow45 PrefixTreeMembership PrefixTreeForest
open JointChargeSupport Terminal22Preimage171Earlier
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

theorem empty45 (q : List Nat) : q ∉ pAt45 := by
  intro h
  change q ∈ ([] : List (List Nat)) at h
  cases h

#print axioms empty45

end W20ScalarT240.Terminal22Selected16ResidualThrough45
