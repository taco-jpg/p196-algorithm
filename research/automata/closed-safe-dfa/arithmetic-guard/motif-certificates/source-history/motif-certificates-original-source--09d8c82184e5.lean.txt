import P196.OriginalMotifEscapeAllFrames

open Agent107.FoldedTransducer
open P196.OriginalMotifCertificate P196.OriginalMotifGeometricValue

set_option autoImplicit false
set_option Elab.async false

example : ∀ (a b : Frame) (k : Nat),
    a.motif ≠ [] →
    a.word k = (⟨[17,9,9,10,9,8], none⟩ : Word) →
    centralDefect a = 0 →
    ¬ Nonempty (MotifEdge a b) :=
  @P196.OriginalMotifEscapeAllFrames.escape_word_zero_defect_no_outgoing

#print axioms P196.OriginalMotifEscapeAllFrames.escape_word_zero_defect_no_outgoing
