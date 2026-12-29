import RefineMonotone
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
open Agent107.FoldedTransducer Agent107.FoldedDFA FinitePrefixCertificate Fusion196.Forward
open TerminalGraph
set_option autoImplicit false
set_option Elab.async false
variable {N : Nat}
def avoidCell (S : DFA N) (y : FinalCell N) : DFA N := overlay S (fun a => decide (a≠y))
theorem avoidCell_iff (S : DFA N) (y : FinalCell N) (xs : List Nat) (z : Fin 11) :
    (avoidCell S y).accepts ⟨xs,NativeVendor.slotCenter z.val⟩ ↔ (S.run S.start xs,z) ≠ y := by
  change (overlay S (fun a => decide (a≠y))).final (S.run S.start xs) (NativeVendor.slotCenter z.val) = true ↔ _
  have hh := overlay_final S (fun a => decide (a≠y)) (S.run S.start xs,z)
  rw [hh]
  simp
def firstTarget : DFA 54 := avoidCell learner54 (30,9)
theorem firstTarget_actual : firstTarget.accepts ⟨[15],some 16⟩ := by
  have h := (avoidCell_iff learner54 (30,9) [15] 9).2
    (by decide +kernel : (learner54.run learner54.start [15],(9 : Fin 11)) ≠ (30,9))
  exact h
theorem firstTarget_rejected : ¬ firstTarget.accepts ⟨[10,1],some 16⟩ := by
  intro h
  have he : (learner54.run learner54.start [10,1],(9 : Fin 11)) = (30,9) := by decide +kernel
  exact ((avoidCell_iff learner54 (30,9) [10,1] 9).1 h) he
theorem first_target_split :
    (maskFilter firstTarget).run (maskFilter firstTarget).start [5,0] ≠
      (maskFilter firstTarget).run (maskFilter firstTarget).start [7] :=
  canonical_output_split firstTarget ⟨[5,0],some 18⟩ ⟨[7],some 18⟩
    ⟨[10,1],some 16⟩ ⟨[15],some 16⟩ rfl clash_link seed_actual_link firstTarget_rejected firstTarget_actual
theorem first_refinement_preserves_and_splits :
    ∃ L, ∃ Q : DFA L, (∀ w, Q.accepts w ↔ learner54.accepts w) ∧ Safe (image Q) ∧
      Q.run Q.start [5,0] ≠ Q.run Q.start [7] :=
  ⟨_,join learner54 (maskFilter firstTarget),join_accepts _ _,join_safe_image _ _ learner_image_safe,
    join_distinguishes _ _ _ _ first_target_split⟩
#print axioms avoidCell_iff
#print axioms firstTarget_actual
#print axioms firstTarget_rejected
#print axioms first_target_split
#print axioms first_refinement_preserves_and_splits
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
