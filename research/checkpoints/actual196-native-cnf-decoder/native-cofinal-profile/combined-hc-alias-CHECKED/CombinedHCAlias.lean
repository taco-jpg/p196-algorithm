import CombinedPhysicalEligible
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

theorem hc_actual5_word : actualWord 5 = ⟨[9,3],some 10⟩ := by decide +kernel

theorem hc_alias_compact : compact.run compact.start [9,3]=compact.run compact.start [9,0,3] := by decide +kernel

theorem hc_alias_head : fullHead29.run fullHead29.start [9,3]=fullHead29.run fullHead29.start [9,0,3] := by decide +kernel

theorem hc_alias_center2 : c2Min.run c2Min.start [9,3]=c2Min.run c2Min.start [9,0,3] := by decide +kernel

def hcAliasColumns (i : Nat) : Nat :=
  if i=0 ∨ i=6 then 9 else if i=1 ∨ i=5 then 0 else if i=2 ∨ i=4 then 3 else 10

theorem hcAliasColumns_adm : Admissible 7 hcAliasColumns := by
  refine ⟨by decide,by decide,?_,?_,?_⟩
  · intro i hi
    have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · intro i hi
    have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · intro i hi he
    have hh : i=3 := by omega
    subst i
    decide

theorem hc_alias_link : Link ⟨[9,0,3],some 10⟩ ⟨[18,0,7],some 0⟩ :=
  ⟨7,hcAliasColumns,hcAliasColumns_adm,by decide +kernel,by decide +kernel⟩

theorem hc_alias_forbidden : ¬ learner54.accepts ⟨[18,0,7],some 0⟩ := by
  intro h
  have hn : learner54.final (learner54.run learner54.start [18,0,7]) (some 0)=false := by decide +kernel
  exact Bool.false_ne_true (hn.symm.trans h)

/-- The complete semantic first-output HEAD residuals and second-output
    CENTER residuals together, even with every first terminal observation,
    still cannot repair compact223. This exact actual/virtual alias is a
    whole-language (cutoff zero) theorem, not arbitrary finite exceptions. -/
theorem no_combined_hc_terminal_profile_repair {J : Nat} (M : DFA J)
    (hobs : ∀ u v : Word,
      compact.run compact.start u.pairs=compact.run compact.start v.pairs →
      HeadResidual obs1 u.pairs v.pairs → HeadResidual centerObs2 u.pairs v.pairs →
      OutputTerminalResidual u.pairs v.pairs → u.center=v.center →
      (M.accepts u ↔ M.accepts v)) : checkSparseRepair M=false := by
  cases h : checkSparseRepair M with
  | false => rfl
  | true =>
    rw [checkSparseRepair_eq,checkRepair_iff] at h
    have ha := actual_accepts_every M h.1 h.2.1 5
    rw [hc_actual5_word] at ha
    have hv : M.accepts ⟨[9,0,3],some 10⟩ :=
      (hobs ⟨[9,3],some 10⟩ ⟨[9,0,3],some 10⟩ hc_alias_compact
        (full_head1_residual hc_alias_head) (c2_residual hc_alias_center2)
        (output_terminal_compact_factor hc_alias_compact) rfl).1 ha
    have hb : M.accepts ⟨[18,0,7],some 0⟩ :=
      ((image_inclusion M).2 ⟨h.1,h.2.1⟩) _ ((exact_image M _).2 (Or.inr ⟨_,hv,hc_alias_link⟩))
    exact False.elim (hc_alias_forbidden ((learner_maximal M).1 h.2.2 _ hb))

theorem no_original_combined_hc_terminal_profile {J : Nat} (M : DFA J)
    (hobs : ∀ u v : Word,
      compact.run compact.start u.pairs=compact.run compact.start v.pairs →
      HeadResidual obs1 u.pairs v.pairs → HeadResidual centerObs2 u.pairs v.pairs →
      OutputTerminalResidual u.pairs v.pairs → u.center=v.center →
      (M.accepts u ↔ M.accepts v)) : Closed M → Safe M → ¬M.accepts ⟨[7],some 18⟩ := by
  intro hc hsafe hseed
  have hi := (image_inclusion M).2 ⟨hc,hseed⟩
  have hs : Safe (image M) := fun L p ha hw => hsafe L p ha (hi _ hw)
  have hpass : checkSparseRepair M=true := by rw [checkSparseRepair_eq,checkRepair_iff]; exact ⟨hc,hseed,hs⟩
  exact Bool.false_ne_true ((no_combined_hc_terminal_profile_repair M hobs).symm.trans hpass)

#print axioms hc_actual5_word
#print axioms hc_alias_compact
#print axioms hc_alias_head
#print axioms hc_alias_center2
#print axioms hcAliasColumns_adm
#print axioms hc_alias_link
#print axioms hc_alias_forbidden
#print axioms no_combined_hc_terminal_profile_repair
#print axioms no_original_combined_hc_terminal_profile
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
