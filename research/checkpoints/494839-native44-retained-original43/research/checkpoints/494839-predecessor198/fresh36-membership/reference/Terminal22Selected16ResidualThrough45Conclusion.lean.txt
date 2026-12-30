import P196.W20ScalarT240.Terminal22Selected16ResidualThrough45Actual
import P196.W20ScalarT240.Terminal22Selected16ResidualRemainingActual

namespace W20ScalarT240.Terminal22Selected16ResidualThrough45
open ExceptionalPrefix PrefixWindow45 PrefixTreeMembership PrefixTreeForest
open JointChargeSupport Terminal22Preimage171Earlier
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem remainingRows_eq :
    Terminal22Selected16ResidualThrough36ProviderLookup.remainingRows=pAt36 := by
  rfl

#print axioms remainingRows_eq

/-- Exclude the original six residual phase22 heads without assuming a
caller-supplied carry code or an arbitrary provider witness. This is a
conditional case closure, not the global P196 conjecture. -/
theorem caps_residual_actual_impossible
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw15 : 15≤width)
    (h27 : (rows.getD (b+27) []).take 7=[14,13,6,4,6,5,2])
    (h36 : (rows.getD (b+36) []).getD 4 0=13)
    (hhead : (rows.getD (b+22) []).take 13∈
      Terminal22Selected16ResidualProjection.residualHeads) : False := by
  have prior := Terminal22Selected16ResidualRemainingActual.caps_residual_actual_remaining
    width rows hc b hb hw15 h27 h36 hhead
  apply caps_phase36_remaining_excluded width rows hc b hb hw15 h27 h36
  simpa only [remainingRows_eq] using prior.2.2

#print axioms caps_residual_actual_impossible
end W20ScalarT240.Terminal22Selected16ResidualThrough45
