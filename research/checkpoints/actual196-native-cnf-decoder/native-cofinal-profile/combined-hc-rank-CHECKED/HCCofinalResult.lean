import HCCoverExact
import HCCoverMeaning
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 40000

theorem hc_denial_from_compact (a : Fin 223) (h : Fin 29) (c : Fin 145) (z : Fin 11)
    (ha : allowed compact (a,z)=false) : allowed hcProfile (hcPack a h c,z)=false := by
  have hH : allowed fullProfile (pack a h,z)=false := by
    apply join_denial compact fullHead29
    change allowed compact (cellProject fullProject (pack a h,z))=false
    rwa [full_cell_project]
  apply join_denial fullProfile c2Min
  change allowed fullProfile (cellProject hcProjH (hcPack a h c,z))=false
  rwa [hc_projectH_cell]

/-- A concrete dual-projection minimum-rank proof. Each source uses ONE
    certified original mixed cofinal edge to the head-refined or to the
    center-refined group. Finite target-fiber lifting gives some actual
    full refined cofinal target; its min rank is strictly smaller because
    the relevant projected rank is smaller. No full combined target graph,
    no arbitrary matching of physical words, no individual rank table. -/
theorem hc_cofinal_bad : ∀ x, CofinalPhysical hcProfile x → CofinalBad hcProfile x := by
  have H : ∀ n : Nat, ∀ x, hcMinRank x=n → CofinalPhysical hcProfile x → CofinalBad hcProfile x := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x hx hp
      obtain ⟨a,h,c,z,rfl⟩ := hc_cell_decomp x
      have he := hc_physical_eligible a h c z hp
      by_cases hd : allowed compact (a,z)=false
      · exact CofinalBad.denied (hc_denial_from_compact a h c z hd)
      · have ha : allowed compact (a,z)=true := by
          cases hb : allowed compact (a,z) with
          | false => exact False.elim (hd hb)
          | true => rfl
        have hg := hc_cover_cert_member a h c he.1
        rcases hc_cover_gate_sound a h c z hg he ha with ⟨b,hb,hr⟩|⟨b,hb,hr⟩
        · obtain ⟨y,hy,hxy⟩ := cofinal_between_lift hcProfile fullProfile hcProjH hc_run_projectsH _ b hb
          have hpy := (cofinal_physical_endpoints hcProfile _ _ hxy).2
          have hlt : hcMinRank y<n := by
            apply Nat.lt_of_le_of_lt (hc_min_leH y)
            rwa [hy,←hx]
          exact CofinalBad.prior hxy (ih _ hlt y rfl hpy)
        · obtain ⟨y,hy,hxy⟩ := cofinal_between_lift hcProfile center2Profile hcProjC hc_run_projectsC _ b hb
          have hpy := (cofinal_physical_endpoints hcProfile _ _ hxy).2
          have hlt : hcMinRank y<n := by
            apply Nat.lt_of_le_of_lt (hc_min_leC y)
            rwa [hy,←hx]
          exact CofinalBad.prior hxy (ih _ hlt y rfl hpy)
  intro x hp
  exact H _ x rfl hp

theorem hc_actual_bad : ∃ x, CofinalActual hcProfile x ∧ CofinalBad hcProfile x := by
  obtain ⟨x,hx⟩ := actual_profile_exists hcProfile
  have hp : CofinalPhysical hcProfile x := by
    intro B
    obtain ⟨t,ht,hs,hc⟩ := hx B
    exact ⟨actualWord t,actualWord (t+1),actual_link t,ht,hs,hc⟩
  exact ⟨x,hx,hc_cofinal_bad x hp⟩

/-- Arbitrary short exceptions and arbitrary finite state budget with
    the complete first-step HEAD and second-step OUTPUT CENTER semantic
    residuals together, plus every first terminal observation already
    factoring compact223. Not the complete depth2 head observer. -/
theorem no_eventual_combined_hc_terminal_profile_repair {J : Nat} (M : DFA J) (B : Nat)
    (hobs : ∀ u v : Word, B≤u.pairs.length → B≤v.pairs.length →
      compact.run compact.start u.pairs=compact.run compact.start v.pairs →
      HeadResidual obs1 u.pairs v.pairs → HeadResidual centerObs2 u.pairs v.pairs →
      OutputTerminalResidual u.pairs v.pairs → u.center=v.center → (M.accepts u ↔ M.accepts v)) : checkSparseRepair M=false := by
  have H : TailLanguageRefines hcProfile M B := by
    intro u v hu hv he hc
    rw [hc_run_pack,hc_run_pack] at he
    obtain ⟨ha,hh,hz⟩ := hc_pack_injective he
    exact hobs u v hu hv ha (full_head1_residual hh) (c2_residual hz) (output_terminal_compact_factor ha) hc
  cases h : checkSparseRepair M with
  | false => rfl
  | true =>
    rw [checkSparseRepair_eq,checkRepair_iff] at h
    have hsub : Includes M hcProfile := fun w hw => (join_accepts fullProfile c2Min w).2
      ((join_accepts compact fullHead29 w).2 ((compact_language w).2 ((learner_maximal M).1 h.2.2 w hw)))
    obtain ⟨a,ha,hb⟩ := hc_actual_bad
    exact False.elim (actual_profile_blocks hcProfile M B h.1 h.2.1 hsub H a ha hb)

theorem no_original_eventual_combined_hc_terminal_profile {J : Nat} (M : DFA J) (B : Nat)
    (hobs : ∀ u v : Word, B≤u.pairs.length → B≤v.pairs.length →
      compact.run compact.start u.pairs=compact.run compact.start v.pairs →
      HeadResidual obs1 u.pairs v.pairs → HeadResidual centerObs2 u.pairs v.pairs →
      OutputTerminalResidual u.pairs v.pairs → u.center=v.center → (M.accepts u ↔ M.accepts v)) :
    Closed M → Safe M → ¬ M.accepts ⟨[7],some 18⟩ := by
  intro hc hsafe hseed
  have him := (image_inclusion M).2 ⟨hc,hseed⟩
  have hs : Safe (image M) := fun L p ha hw => hsafe L p ha (him _ hw)
  have hpass : checkSparseRepair M=true := by rw [checkSparseRepair_eq,checkRepair_iff]; exact ⟨hc,hseed,hs⟩
  exact Bool.false_ne_true ((no_eventual_combined_hc_terminal_profile_repair M B hobs).symm.trans hpass)

#print axioms hc_denial_from_compact
#print axioms hc_cofinal_bad
#print axioms hc_actual_bad
#print axioms no_eventual_combined_hc_terminal_profile_repair
#print axioms no_original_eventual_combined_hc_terminal_profile
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
