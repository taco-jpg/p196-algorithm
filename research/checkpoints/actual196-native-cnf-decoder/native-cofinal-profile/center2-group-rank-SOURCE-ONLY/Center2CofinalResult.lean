import Center2GroupRankExact
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 40000

theorem center2_free_unique_proof (a : Fin 223) (b : Fin 145) (z : Fin 11) (h : center2FreeUnique a b z=true) :
    ∀ y, CofinalPhysical center2Profile y → cellProject center2Project y=cellProject center2Project (pack a b,z) → y=(pack a b,z) := by
  intro y hp he
  obtain ⟨a',b',z',rfl⟩ := center2_cell_decomp y
  rw [center2_cell_project,center2_cell_project] at he
  have hae : a'=a := congrArg Prod.fst he
  have hze : z'=z := congrArg Prod.snd he
  subst a'; subst z'
  have hel := center2_physical_eligible a b' z hp
  unfold center2FreeUnique at h
  have hh := (List.all_eq_true.mp h) b' hel.1
  rw [if_pos hel] at hh
  have hb : b'=b := of_decide_eq_true hh
  rw [hb]

theorem center2_free_exit (a : Fin 223) (b : Fin 145) (z : Fin 11) (h : C2FreeEvidence a b z) :
    CofinalBetween center2Profile compact (pack a b,z) (witTarget (a,z)) := by
  apply cofinal_unique_physical_source center2Profile compact center2Project (join_projects compact c2Min) _ _
    (center2_free_unique_proof a b z h.2.2.1)
  rw [center2_cell_project]
  exact exact_old_witness_link (a,z) h.1 h.2.1

theorem center2_mixed_exit (x : FinalCell (223*145)) (bound : Nat) (h : C2MixedEvidence x bound) :
    CofinalBetween center2Profile compact x (center2MixedTarget x) := by
  have hc := mixed_cert_cofinal center2Profile compact center2GraphMixedCert (center2WitNode x) h.1
  have hh := mixed_cofinal_terminal center2Profile compact (center2GraphMixedNode (center2WitNode x)) hc
    x.2 (center2WitRow x) h.2.2.1 (center2WitSlot x).isLt
  change CofinalBetween center2Profile compact ((center2GraphMixedNode (center2WitNode x)).2.1,x.2) (center2MixedTarget x) at hh
  rw [h.2.1] at hh
  exact hh

/-- Single exact full refinement witness; all seven selected graph nodes
    have checked reach paths and every marked node a checked predecessor. -/
theorem center2_special_full : CofinalLink center2Profile center2SpecialSource center2SpecialMid := by
  have hm : center2GraphFullMarked 6=true := by decide +kernel
  have hc := mixed_cert_cofinal center2Profile center2Profile center2GraphFullCert 6 hm
  have hr : (⟨none,0⟩ : FinishRow)∈finishRows (center2GraphFullNode 6).1.val 0 := by decide +kernel
  have hh := mixed_cofinal_terminal center2Profile center2Profile (center2GraphFullNode 6) hc
    (0:Fin 11) ⟨none,0⟩ hr (by decide : 0<11)
  change CofinalLink center2Profile ((center2GraphFullNode 6).2.1,0)
    (center2Profile.run (center2GraphFullNode 6).2.2 [],0) at hh
  have h1 : ((center2GraphFullNode 6).2.1,0) = center2SpecialSource := by decide +kernel
  have h2 : (center2Profile.run (center2GraphFullNode 6).2.2 [],0)=center2SpecialMid := by decide +kernel
  rw [h1,h2] at hh
  exact hh

theorem center2_special_mixed : CofinalBetween center2Profile compact center2SpecialMid (19,10) := by
  have he : C2MixedEvidence center2SpecialMid (center2GR (22,0)) := by decide +kernel
  have ht : center2MixedTarget center2SpecialMid=(19,10) := by decide +kernel
  have hh := center2_mixed_exit center2SpecialMid (center2GR (22,0)) he
  rwa [ht] at hh

theorem center2_special_descends : center2GR (19,10)<center2GR (cellProject center2Project center2SpecialSource) := by decide +kernel

theorem center2_special_two_hop : CofinalAtMostTwo center2Profile compact center2SpecialSource (19,10) :=
  Or.inr ⟨center2SpecialMid,center2_special_full,center2_special_mixed⟩

/-- Unlike the preceding hybrid certificate, this exact argument uses only
    coarse group ranks, with one explicitly checked intermediate full edge
    and ordinary mixed edges for every other eligible source. -/
theorem center2_cofinal_bad : ∀ x, CofinalPhysical center2Profile x → CofinalBad center2Profile x := by
  have H := mixed_two_hop_group_rank_bad center2Profile compact center2Project (join_projects compact c2Min)
    center2GR Center2GroupLimit (join_denial compact c2Min)
    (by
      intro x hp _
      obtain ⟨a,b,z,rfl⟩ := center2_cell_decomp x
      have he := center2_physical_eligible a b z hp
      have hc := (center2_group_rank_cert a z).2
      have hE : C2Evidence a b z := of_decide_eq_true ((List.all_eq_true.mp hc) b he.1)
      rcases hE.resolve_left (fun hn => hn he) with hd|hs|hh
      · left; rwa [center2_cell_project]
      · right
        refine ⟨(19,10),?_,?_⟩
        · rw [hs]; exact center2_special_two_hop
        · rw [hs]; exact center2_special_descends
      · by_cases hw : (center2Wit (pack a b,z)).1=1
        · rw [if_pos hw] at hh
          refine Or.inr ⟨witTarget (a,z),Or.inl (center2_free_exit a b z hh),?_⟩
          rw [center2_cell_project]
          exact hh.2.2.2
        · rw [if_neg hw] at hh
          refine Or.inr ⟨center2MixedTarget (pack a b,z),Or.inl (center2_mixed_exit _ _ hh),?_⟩
          rw [center2_cell_project]
          exact hh.2.2.2)
  intro x hp
  apply H x hp
  obtain ⟨a,b,z,rfl⟩ := center2_cell_decomp x
  rw [center2_cell_project]
  exact (center2_group_rank_cert a z).1

theorem center2_actual_bad : ∃ x, CofinalActual center2Profile x ∧ CofinalBad center2Profile x := by
  obtain ⟨x,hx⟩ := actual_profile_exists center2Profile
  have hp : CofinalPhysical center2Profile x := by
    intro B
    obtain ⟨t,ht,hs,hc⟩ := hx B
    exact ⟨actualWord t,actualWord (t+1),actual_link t,ht,hs,hc⟩
  exact ⟨x,hx,center2_cofinal_bad x hp⟩

/-- Arbitrary short exceptions, arbitrary implementing DFA state budget,
    and all semantic two-step output-center residual tests, potentially
    combined with all first-step terminalExtra/output-center observations.
    No claim for arbitrary additional head/state decorations. -/
theorem no_eventual_center2_terminal_profile_repair {J : Nat} (M : DFA J) (B : Nat)
    (hobs : ∀ u v : Word, B≤u.pairs.length → B≤v.pairs.length →
      compact.run compact.start u.pairs=compact.run compact.start v.pairs →
      HeadResidual centerObs2 u.pairs v.pairs → OutputTerminalResidual u.pairs v.pairs →
      u.center=v.center → (M.accepts u ↔ M.accepts v)) : checkSparseRepair M=false := by
  have H : TailLanguageRefines center2Profile M B := by
    intro u v hu hv he hc
    change (join compact c2Min).run (join compact c2Min).start u.pairs=(join compact c2Min).run (join compact c2Min).start v.pairs at he
    rw [join_start,join_run,join_run] at he
    have hh := congrArg (unpack c2Min.positive) he
    rw [unpack_pack,unpack_pack] at hh
    exact hobs u v hu hv (congrArg Prod.fst hh) (c2_residual (congrArg Prod.snd hh))
      (output_terminal_compact_factor (congrArg Prod.fst hh)) hc
  cases h : checkSparseRepair M with
  | false => rfl
  | true =>
    rw [checkSparseRepair_eq,checkRepair_iff] at h
    have hsub : Includes M center2Profile := fun w hw => (join_accepts compact c2Min w).2
      ((compact_language w).2 ((learner_maximal M).1 h.2.2 w hw))
    obtain ⟨a,ha,hb⟩ := center2_actual_bad
    exact False.elim (actual_profile_blocks center2Profile M B h.1 h.2.1 hsub H a ha hb)

theorem no_original_eventual_center2_terminal_profile {J : Nat} (M : DFA J) (B : Nat)
    (hobs : ∀ u v : Word, B≤u.pairs.length → B≤v.pairs.length →
      compact.run compact.start u.pairs=compact.run compact.start v.pairs →
      HeadResidual centerObs2 u.pairs v.pairs → OutputTerminalResidual u.pairs v.pairs →
      u.center=v.center → (M.accepts u ↔ M.accepts v)) :
    Closed M → Safe M → ¬ M.accepts ⟨[7],some 18⟩ := by
  intro hc hsafe hseed
  have him := (image_inclusion M).2 ⟨hc,hseed⟩
  have hs : Safe (image M) := fun L p ha hw => hsafe L p ha (him _ hw)
  have hpass : checkSparseRepair M=true := by rw [checkSparseRepair_eq,checkRepair_iff]; exact ⟨hc,hseed,hs⟩
  exact Bool.false_ne_true ((no_eventual_center2_terminal_profile_repair M B hobs).symm.trans hpass)

#print axioms center2_free_unique_proof
#print axioms center2_free_exit
#print axioms center2_mixed_exit
#print axioms center2_special_full
#print axioms center2_special_mixed
#print axioms center2_special_descends
#print axioms center2_special_two_hop
#print axioms center2_cofinal_bad
#print axioms center2_actual_bad
#print axioms no_eventual_center2_terminal_profile_repair
#print axioms no_original_eventual_center2_terminal_profile
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
