import Center2GroupRankData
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

#print axioms center2_free_unique_proof
#print axioms center2_free_exit
#print axioms center2_mixed_exit
#print axioms center2_special_full
#print axioms center2_special_mixed
#print axioms center2_special_descends
#print axioms center2_special_two_hop

end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
