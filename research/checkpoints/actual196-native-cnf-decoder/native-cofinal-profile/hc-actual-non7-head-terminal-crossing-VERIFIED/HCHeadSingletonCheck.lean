import HCActualSuffixCrossing
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
variable {J : Nat}

/-- A checked finite literal path: every explicit next word is
    compared with the original stepWord; each source is Ready,
    and the last word is an original finite BadWord. -/
def headLitPathCheck (w : Word) : List Word → Bool
  | [] => decide (Ready w ∧ FiniteBad w)
  | v::vs => decide (Ready w ∧ stepWord w=v) && headLitPathCheck v vs

theorem headLitPathCheck_sound (w : Word) (vs : List Word)
    (h : headLitPathCheck w vs=true) : LiteralBadPath w := by
  induction vs generalizing w with
  | nil =>
    obtain ⟨hr,hb⟩ := of_decide_eq_true h
    exact LiteralBadPath.stop hr hb
  | cons v vs ih =>
    simp only [headLitPathCheck,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hr,he⟩,hh⟩ := h
    have hl : Link w v :=
      ⟨width w,columns w,ready_admissible hr,ready_fold hr,he⟩
    exact LiteralBadPath.more hl (ih v hh)

#print axioms headLitPathCheck
#print axioms headLitPathCheck_sound
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
