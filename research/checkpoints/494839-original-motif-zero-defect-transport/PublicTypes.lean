import P196.OriginalMotifZeroDefectTransport
open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage P196.OriginalMotifCertificate
open P196.OriginalMotifGeometricValue P196.OriginalMotifCarryCoefficient
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
example {a b : Frame} (e : MotifEdge a b) (hz : centralDefect a = 0) :
    quadraticProbe ((10 : Int) ^ a.motif.length) (reflectedCarryValue a) = 0 :=
  P196.OriginalMotifZeroDefectTransport.motif_edge_zero_carry_probe e hz
example {a b : Frame} (e : MotifEdge a b) (hne : a.motif ≠ [])
    (hz : centralDefect a = 0) : centralDefect b = 0 :=
  P196.OriginalMotifZeroDefectTransport.motif_edge_zero_defect e hne hz
example (p : Nat) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))
    (hne : (f 0).motif ≠ []) (hz : centralDefect (f 0) = 0) :
    (∀ r, r ≤ p → centralDefect (f r) = 0) ∧
      ∀ j, j < p →
        quadraticProbe ((10 : Int) ^ (f j).motif.length)
          (reflectedCarryValue (f j)) = 0 :=
  P196.OriginalMotifZeroDefectTransport.zero_defect_path p f e hne hz
#print axioms P196.OriginalMotifZeroDefectTransport.motif_edge_zero_carry_probe
#print axioms P196.OriginalMotifZeroDefectTransport.motif_edge_zero_defect
#print axioms P196.OriginalMotifZeroDefectTransport.zero_defect_path
