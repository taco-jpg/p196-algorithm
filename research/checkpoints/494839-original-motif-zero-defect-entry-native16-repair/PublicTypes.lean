import P196.OriginalMotifZeroDefectEntry

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage P196.OriginalMotifCertificate
open P196.OriginalMotifGeometricValue P196.OriginalMotifBaseSafety
open P196.OriginalArithmeticGuard (V)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

example :
    ∃ (a b : Frame) (e : MotifEdge a b) (d : Nat → Nat),
      a = (⟨[4,4,9,17,11], [11], [], none⟩ : Frame) ∧
      b = (⟨[8,9,9,15,4], [4], [], none⟩ : Frame) ∧
      Canonical (Lychrel196.orbit 196 21) d 12 ∧
      foldPrefix 12 (columnSum d 12) = a.word 0 ∧
      V (a.word 0) = Lychrel196.orbit 196 22 ∧
      V (a.word 0) = 450822227944 ∧
      e.overflow = 0 ∧
      e.port = (⟨0,1,1,-1,true⟩ : State) ∧
      e.finish = e.port ∧ e.added = 0 ∧
      centralDefect a = 0 ∧ centralDefect b = 0 ∧
      ∀ k : Nat,
        Ready (a.word k) ∧ ¬ FiniteBad (a.word k) ∧
        stepWord (a.word k) = b.word k ∧ ¬ FiniteBad (b.word k) :=
  P196.OriginalMotifZeroDefectEntry.actual196_zero_defect_outgoing_edge

#print axioms P196.OriginalMotifZeroDefectEntry.actual196_zero_defect_outgoing_edge
