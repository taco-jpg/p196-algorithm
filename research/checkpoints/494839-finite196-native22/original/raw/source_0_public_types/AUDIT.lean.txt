import P196.OriginalMotifEscapeTrace

open Agent107.FoldedTransducer
open P196.OriginalMotifCertificate

set_option autoImplicit false
set_option Elab.async false

example : ∀ (a b : Frame) (k : Nat)
    (hNonempty : a.motif ≠ [])
    (hWord : a.word k = (⟨[17,9,9,10,9,8], none⟩ : Word))
    (e : MotifEdge a b),
    a.left = [17,9] ∧ a.motif = [9] ∧
      e.port = (⟨1,1,1,0,true⟩ : State) ∧ e.outMotif = [0] :=
  P196.OriginalMotifEscapeTrace.escape_edge_loop_data

example : ∀ (a b : Frame) (k : Nat)
    (hNonempty : a.motif ≠ [])
    (hWord : a.word k = (⟨[17,9,9,10,9,8], none⟩ : Word))
    (e : MotifEdge a b),
    b.motif.sum = 0 :=
  P196.OriginalMotifEscapeTrace.escape_edge_target_motif_zero

#print axioms P196.OriginalMotifEscapeTrace.escape_edge_loop_data
#print axioms P196.OriginalMotifEscapeTrace.escape_edge_target_motif_zero
