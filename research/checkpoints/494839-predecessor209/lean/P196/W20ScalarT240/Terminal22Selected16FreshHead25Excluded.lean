import P196.W20ScalarT240.Terminal22Selected16Fresh18CompactContext
import P196.W20ScalarT240.Terminal22Selected16FreshHead25Through27
import P196.W20ScalarT240.Terminal22Selected16FreshResidual36ProviderActual

namespace W20ScalarT240.Terminal22Selected16FreshHead25Excluded
open ExceptionalPrefix JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

/- These compositions concern arbitrary entries on the SAME actual rows.
No original residual24 membership or packed-code premise is introduced.
The existing finite theorems and actual suffix-carry transports are reused.
In particular, phase25 head [8,12,10,5,11,10,9,13,16,11,11,8] is excluded
under the retained width15, phase27 and phase36 assumptions. -/

theorem caps_unmatched45_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw15 : 15≤width)
    (h27 : (rows.getD (b+27) []).take 7=[14,13,6,4,6,5,2])
    (h36 : (rows.getD (b+36) []).getD 4 0=13)
    (hentry : (rows.getD (b+45) []).take 7∈
      Terminal22Selected16FreshPhase45Partition.unmatched45) : False := by
  have h53 := (Terminal22Selected16Fresh43Through53.caps_unmatched45_cover18
    width rows hc b hb hw15 h27 h36 hentry).2
  exact Terminal22Selected16Fresh18CompactObstruction.caps_residual53_compact_excluded
    width rows hc b hb (by omega) h53

theorem caps_rows45_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw15 : 15≤width)
    (h27 : (rows.getD (b+27) []).take 7=[14,13,6,4,6,5,2])
    (h36 : (rows.getD (b+36) []).getD 4 0=13)
    (hentry : (rows.getD (b+45) []).take 7∈
      Terminal22Selected16FreshResidual36Through45.rows45) : False := by
  have h45 := Terminal22Selected16FreshPhase45Partition.caps_phase45_unmatched
    width rows hc b hb hw15 h27 h36 hentry
  exact caps_unmatched45_excluded width rows hc b hb hw15 h27 h36 h45

theorem caps_unmatched36_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw15 : 15≤width)
    (h27 : (rows.getD (b+27) []).take 7=[14,13,6,4,6,5,2])
    (h36 : (rows.getD (b+36) []).getD 4 0=13)
    (hentry : (rows.getD (b+36) []).take 10∈
      Terminal22Selected16FreshResidual36ProviderPartition.unmatchedRows) : False := by
  have h45 := Terminal22Selected16FreshResidual36Through45.caps_entry36_endpoint45
    width rows hc b hb hw15 h27 h36 hentry
  exact caps_rows45_excluded width rows hc b hb hw15 h27 h36 h45

theorem caps_seed27_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw15 : 15≤width)
    (h27 : (rows.getD (b+27) []).take 7=[14,13,6,4,6,5,2])
    (h36 : (rows.getD (b+36) []).getD 4 0=13)
    (hentry : (rows.getD (b+27) []).take 12∈
      Terminal22Selected16FreshResidual27Through36.seedRows) : False := by
  have h36entry :=
    Terminal22Selected16FreshResidual36ProviderPartition.caps_endpoint36_unmatched
      width rows hc b hb hw15 h27 h36 hentry
  exact caps_unmatched36_excluded width rows hc b hb hw15 h27 h36 h36entry

theorem caps_head25_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw15 : 15≤width)
    (h27 : (rows.getD (b+27) []).take 7=[14,13,6,4,6,5,2])
    (h36 : (rows.getD (b+36) []).getD 4 0=13)
    (h25 : (rows.getD (b+25) []).take 12=
      Terminal22Selected16FreshHead25Through27.head25) : False := by
  have h27entry := Terminal22Selected16FreshHead25Through27.caps_head25_endpoint27
    width rows hc b hb (by omega) h25
  exact caps_seed27_excluded width rows hc b hb hw15 h27 h36 h27entry

theorem caps_residual25_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw15 : 15≤width)
    (h27 : (rows.getD (b+27) []).take 7=[14,13,6,4,6,5,2])
    (h36 : (rows.getD (b+36) []).getD 4 0=13)
    (hentry : (rows.getD (b+25) []).take 14∈
      Terminal22Selected16FreshResidual25.residual25Rows) : False := by
  have hp := Terminal22Selected16FreshResidual25.residual25_prefix
    ((rows.getD (b+25) []).take 14) hentry
  have h25 : (rows.getD (b+25) []).take 12=
      Terminal22Selected16FreshHead25Through27.head25 := by
    simpa only [List.take_take] using hp
  exact caps_head25_excluded width rows hc b hb hw15 h27 h36 h25

#print axioms caps_unmatched45_excluded
#print axioms caps_rows45_excluded
#print axioms caps_unmatched36_excluded
#print axioms caps_seed27_excluded
#print axioms caps_head25_excluded
#print axioms caps_residual25_excluded
end W20ScalarT240.Terminal22Selected16FreshHead25Excluded
