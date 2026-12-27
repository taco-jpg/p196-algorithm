import P196.W20ScalarT240.Terminal22Selected16ResidualThrough45Conclusion
import P196.W20ScalarT240.Terminal20TwelvePhase27Guard

namespace W20ScalarT240.Terminal22Selected16ResidualOriginalCut
open ExceptionalPrefix JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

/-- The original LOW/N12 premise block supplies phase27 internally.
The width15 residual branch is excluded for the SAME actual cap rows;
no selected-case, caller-supplied carry code, or provider witness is assumed. -/
theorem caps_original_residual_heads_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw12 : 12≤width)
    (h20 : (rows.getD (b+20) []).take 4=[12,15,9,3])
    (hA : (rows.getD (b+20) []).getD 4 0=3)
    (hB : (rows.getD (b+20) []).getD 5 0=5 ∨
      (rows.getD (b+20) []).getD 5 0=14)
    (hC : (rows.getD (b+20) []).getD 6 0=2 ∨
      (rows.getD (b+20) []).getD 6 0=11)
    (hD : (rows.getD (b+20) []).getD 7 0=7 ∨
      (rows.getD (b+20) []).getD 7 0=16)
    (h18 : (rows.getD (b+18) []).take 4=[1,15,12,8])
    (hN : (rows.getD (b+20) []).getD 8 0=15)
    (h21 : (rows.getD (b+21) []).getD 8 0=12)
    (h36 : (rows.getD (b+36) []).getD 4 0=13) :
    15≤width →
    (rows.getD (b+22) []).take 13∉
      Terminal22Selected16ResidualProjection.residualHeads := by
  intro hw15 hhead
  have h27 := (Terminal20TwelvePhase27Guard.caps_phase20_low_twelve_phase27_prefix
    width rows hc b hb (by omega) h20 hA hB hC hD h18 hN h21).1
  exact Terminal22Selected16ResidualThrough45.caps_residual_actual_impossible
    width rows hc b hb hw15 h27 h36 hhead

#print axioms caps_original_residual_heads_excluded
end W20ScalarT240.Terminal22Selected16ResidualOriginalCut
