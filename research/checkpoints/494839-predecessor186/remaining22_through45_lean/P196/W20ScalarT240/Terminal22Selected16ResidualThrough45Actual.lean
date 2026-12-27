import P196.W20ScalarT240.Terminal22Selected16ResidualThrough45Finite
import P196.W20ScalarT240.Terminal22Selected16ShorterGuardSupport

namespace W20ScalarT240.Terminal22Selected16ResidualThrough45
open ExceptionalPrefix PrefixWindow45 PrefixTreeMembership PrefixTreeForest
open JointChargeSupport Terminal22Preimage171Earlier
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

/-- Nine actual carry transitions exclude every remaining phase36 prefix.
All guards and transitions use the SAME rows, base and caps assumptions. -/
theorem caps_phase36_remaining_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw15 : 15≤width)
    (h27 : (rows.getD (b+27) []).take 7=[14,13,6,4,6,5,2])
    (h36 : (rows.getD (b+36) []).getD 4 0=13)
    (hat36 : (rows.getD (b+36) []).take 10∈pAt36) : False := by
  have guards := Terminal22Selected16ShorterProviders.caps_shorter_guards
    width rows hc b hb hw15 h27 h36
  have hg37 : lateOneGuard 37 ((rows.getD (b+37) []).take 9)=true := by
    rw [← oneGuard_late_eq 37 (by decide) (by decide)]
    exact guards 37 (by decide) (by decide)
  have at37 : (rows.getD (b+37) []).take 9∈pAt37 := by
    exact caps_forest_forward_mem width rows hc b hb
      36 (by decide) 10 (by decide) (by omega)
      pAt36 pForest37 (lateOneGuard 37) hat36 hg37 step36
  have hg38 : lateOneGuard 38 ((rows.getD (b+38) []).take 9)=true := by
    rw [← oneGuard_late_eq 38 (by decide) (by decide)]
    exact guards 38 (by decide) (by decide)
  have at38 : (rows.getD (b+38) []).take 9∈pAt38 := by
    exact caps_forest_forward_mem width rows hc b hb
      37 (by decide) 9 (by decide) (by omega)
      pAt37 pForest38 (lateOneGuard 38) at37 hg38 step37
  have hg39 : lateOneGuard 39 ((rows.getD (b+39) []).take 9)=true := by
    rw [← oneGuard_late_eq 39 (by decide) (by decide)]
    exact guards 39 (by decide) (by decide)
  have at39 : (rows.getD (b+39) []).take 9∈pAt39 := by
    exact caps_forest_forward_mem width rows hc b hb
      38 (by decide) 9 (by decide) (by omega)
      pAt38 pForest39 (lateOneGuard 39) at38 hg39 step38
  have hg40 : lateOneGuard 40 ((rows.getD (b+40) []).take 9)=true := by
    rw [← oneGuard_late_eq 40 (by decide) (by decide)]
    exact guards 40 (by decide) (by decide)
  have at40 : (rows.getD (b+40) []).take 9∈pAt40 := by
    exact caps_forest_forward_mem width rows hc b hb
      39 (by decide) 9 (by decide) (by omega)
      pAt39 pForest40 (lateOneGuard 40) at39 hg40 step39
  have hg41 : lateOneGuard 41 ((rows.getD (b+41) []).take 8)=true := by
    rw [← oneGuard_late_eq 41 (by decide) (by decide)]
    exact guards 41 (by decide) (by decide)
  have at41 : (rows.getD (b+41) []).take 8∈pAt41 := by
    exact caps_forest_forward_mem width rows hc b hb
      40 (by decide) 9 (by decide) (by omega)
      pAt40 pForest41 (lateOneGuard 41) at40 hg41 step40
  have hg42 : lateOneGuard 42 ((rows.getD (b+42) []).take 8)=true := by
    rw [← oneGuard_late_eq 42 (by decide) (by decide)]
    exact guards 42 (by decide) (by decide)
  have at42 : (rows.getD (b+42) []).take 8∈pAt42 := by
    exact caps_forest_forward_mem width rows hc b hb
      41 (by decide) 8 (by decide) (by omega)
      pAt41 pForest42 (lateOneGuard 42) at41 hg42 step41
  have hg43 : lateOneGuard 43 ((rows.getD (b+43) []).take 8)=true := by
    rw [← oneGuard_late_eq 43 (by decide) (by decide)]
    exact guards 43 (by decide) (by decide)
  have at43 : (rows.getD (b+43) []).take 8∈pAt43 := by
    exact caps_forest_forward_mem width rows hc b hb
      42 (by decide) 8 (by decide) (by omega)
      pAt42 pForest43 (lateOneGuard 43) at42 hg43 step42
  have hg44 : lateOneGuard 44 ((rows.getD (b+44) []).take 8)=true := by
    rw [← oneGuard_late_eq 44 (by decide) (by decide)]
    exact guards 44 (by decide) (by decide)
  have at44 : (rows.getD (b+44) []).take 8∈pAt44 := by
    exact caps_forest_forward_mem width rows hc b hb
      43 (by decide) 8 (by decide) (by omega)
      pAt43 pForest44 (lateOneGuard 44) at43 hg44 step43
  have hg45 : lateOneGuard 45 ((rows.getD (b+45) []).take 7)=true := by
    rw [← oneGuard_late_eq 45 (by decide) (by decide)]
    exact guards 45 (by decide) (by decide)
  have at45 : (rows.getD (b+45) []).take 7∈pAt45 := by
    exact caps_forest_forward_mem width rows hc b hb
      44 (by decide) 8 (by decide) (by omega)
      pAt44 pForest45 (lateOneGuard 45) at44 hg45 step44
  exact empty45 _ at45

#print axioms caps_phase36_remaining_excluded
end W20ScalarT240.Terminal22Selected16ResidualThrough45
