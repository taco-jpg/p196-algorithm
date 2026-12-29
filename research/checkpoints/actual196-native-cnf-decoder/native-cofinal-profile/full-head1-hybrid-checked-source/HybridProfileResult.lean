import HybridProfileRankExact
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 40000

theorem full_cell_decomp (x : FinalCell (223*29)) : ∃ a : Fin 223, ∃ b : Fin 29, ∃ z : Fin 11, x=(pack a b,z) :=
  ⟨(unpack fullHead29.positive x.1).1,(unpack fullHead29.positive x.1).2,x.2,Prod.ext (full_pack_unpack x.1).symm rfl⟩

theorem full_cell_project (a : Fin 223) (b : Fin 29) (z : Fin 11) : cellProject fullProject (pack a b,z)=(a,z) := by
  apply Prod.ext
  · change (unpack fullHead29.positive (pack a b)).1=a
    exact congrArg Prod.fst (unpack_pack fullHead29.positive a b)
  · rfl

theorem full_individual_cert (a : Fin 223) (b : Fin 29) (z : Fin 11) (h : FullEligible a b z) :
    fullIR (pack a b,z)<FullHybridLimit ∧ (allowed fullProfile (pack a b,z)=false ∨
      if (fullWit (pack a b,z)).1=1 then FullFreeEvidence a b z else if (fullWit (pack a b,z)).1=2 then FullMixedEvidence (pack a b,z) else FullFullEvidence (pack a b,z)) := by
  have H := (full_hybrid_rank_cert a z).1
  unfold fullIndividualCheck at H
  have H' : FullIndividualEvidence a b z := of_decide_eq_true ((List.all_eq_true.mp H) b h.1)
  exact H'.resolve_left (fun hn => hn h)

theorem full_free_unique_proof (a : Fin 223) (b : Fin 29) (z : Fin 11) (h : fullFreeUnique a b z=true) :
    ∀ y, CofinalPhysical fullProfile y → cellProject fullProject y=cellProject fullProject (pack a b,z) → y=(pack a b,z) := by
  intro y hp he
  obtain ⟨a',b',z',rfl⟩ := full_cell_decomp y
  rw [full_cell_project,full_cell_project] at he
  have hae : a'=a := congrArg Prod.fst he
  have hze : z'=z := congrArg Prod.snd he
  subst a'
  subst z'
  have hel := full_physical_eligible a b' z hp
  unfold fullFreeUnique at h
  have hh := (List.all_eq_true.mp h) b' hel.1
  rw [if_pos hel] at hh
  have hb : b'=b := of_decide_eq_true hh
  rw [hb]

theorem full_free_exit (a : Fin 223) (b : Fin 29) (z : Fin 11) (h : FullFreeEvidence a b z) :
    CofinalBetween fullProfile compact (pack a b,z) (witTarget (a,z)) := by
  apply cofinal_unique_physical_source fullProfile compact fullProject (join_projects compact fullHead29) _ _
    (full_free_unique_proof a b z h.2.2.1)
  rw [full_cell_project]
  exact exact_old_witness_link (a,z) h.1 h.2.1

theorem full_mixed_exit (x : FinalCell (223*29)) (h : FullMixedEvidence x) :
    CofinalBetween fullProfile compact x (fullMixedTarget x) := by
  have hc := mixed_cert_cofinal fullProfile compact hybridMixedCert (fullWitMixedNode x) h.1
  have hh := mixed_cofinal_terminal fullProfile compact (hybridMixedNode (fullWitMixedNode x)) hc
    x.2 (fullWitRow x) h.2.2.1 (fullWitSlot x).isLt
  change CofinalBetween fullProfile compact ((hybridMixedNode (fullWitMixedNode x)).2.1,x.2) (fullMixedTarget x) at hh
  rw [h.2.1] at hh
  exact hh

theorem full_full_exit (x : FinalCell (223*29)) (h : FullFullEvidence x) :
    CofinalLink fullProfile x (fullFullTarget x) := by
  have hc := mixed_cert_cofinal fullProfile fullProfile hybridFullCert (fullWitFullNode x) h.1
  have hh := mixed_cofinal_terminal fullProfile fullProfile (hybridFullNode (fullWitFullNode x)) hc
    x.2 (fullWitRow x) h.2.2.1 (fullWitSlot x).isLt
  change CofinalLink fullProfile ((hybridFullNode (fullWitFullNode x)).2.1,x.2) (fullFullTarget x) at hh
  rw [h.2.1] at hh
  exact hh

theorem full_individual_rank_bound (x : FinalCell (223*29)) (h : CofinalPhysical fullProfile x) : fullIR x<FullHybridLimit := by
  obtain ⟨a,b,z,rfl⟩ := full_cell_decomp x
  exact (full_individual_cert a b z (full_physical_eligible a b z h)).1

theorem full_hybrid_bad : ∀ x, CofinalPhysical fullProfile x → CofinalBad fullProfile x := by
  have H := hybrid_cofinal_rank fullProfile compact fullProject (join_projects compact fullHead29)
    fullIR fullGR FullHybridLimit (join_denial compact fullHead29)
    (by
      intro x hp _
      obtain ⟨a,b,z,rfl⟩ := full_cell_decomp x
      have he := (full_individual_cert a b z (full_physical_eligible a b z hp)).2
      rcases he with hd|he
      · exact Or.inl hd
      · by_cases h1 : (fullWit (pack a b,z)).1=1
        · rw [if_pos h1] at he
          exact Or.inr (Or.inr ⟨witTarget (a,z),full_free_exit a b z he,he.2.2.2⟩)
        · rw [if_neg h1] at he
          by_cases h2 : (fullWit (pack a b,z)).1=2
          · rw [if_pos h2] at he
            exact Or.inr (Or.inr ⟨fullMixedTarget (pack a b,z),full_mixed_exit _ he,he.2.2.2⟩)
          · rw [if_neg h2] at he
            exact Or.inr (Or.inl ⟨fullFullTarget (pack a b,z),full_full_exit _ he,he.2.2.2⟩))
    (by
      intro g _
      rcases g with ⟨a,z⟩
      rcases (full_hybrid_rank_cert a z).2.2 with hd|hg
      · exact Or.inl hd
      · right
        intro x hp hx
        obtain ⟨a',b,z',rfl⟩ := full_cell_decomp x
        rw [full_cell_project] at hx
        have ha : a'=a := congrArg Prod.fst hx
        have hz : z'=z := congrArg Prod.snd hx
        subst a'
        subst z'
        have he := full_physical_eligible a b z hp
        unfold fullGroupMembersCheck at hg
        have h := (List.all_eq_true.mp hg) b he.1
        rw [if_pos he] at h
        exact of_decide_eq_true h)
  intro x hp
  exact H.1 x hp (full_individual_rank_bound x hp)

theorem full_actual_bad : ∃ x, CofinalActual fullProfile x ∧ CofinalBad fullProfile x := by
  obtain ⟨x,hx⟩ := actual_profile_exists fullProfile
  have hp : CofinalPhysical fullProfile x := by
    intro B
    obtain ⟨t,ht,hs,hc⟩ := hx B
    exact ⟨actualWord t,actualWord (t+1),actual_link t,ht,hs,hc⟩
  exact ⟨x,hx,full_hybrid_bad x hp⟩

/-- All state budgets, arbitrary finite exceptions, and arbitrary
    complete first-layer semantic head residual refinements of the fixed
    compact223 profile. Not arbitrary finite DFA/state decorations. -/
theorem no_complete_first_head_profile_repair {J : Nat} (M : DFA J) (B : Nat)
    (hobs : ∀ u v : Word, B≤u.pairs.length → B≤v.pairs.length →
      compact.run compact.start u.pairs=compact.run compact.start v.pairs →
      HeadResidual obs1 u.pairs v.pairs → u.center=v.center → (M.accepts u ↔ M.accepts v)) :
    checkSparseRepair M=false := by
  have H : TailLanguageRefines fullProfile M B := by
    intro u v hu hv he hc
    change (join compact fullHead29).run (join compact fullHead29).start u.pairs=(join compact fullHead29).run (join compact fullHead29).start v.pairs at he
    rw [join_start,join_run,join_run] at he
    have hh := congrArg (unpack fullHead29.positive) he
    rw [unpack_pack,unpack_pack] at hh
    exact hobs u v hu hv (congrArg Prod.fst hh) (full_head1_residual (congrArg Prod.snd hh)) hc
  cases h : checkSparseRepair M with
  | false => rfl
  | true =>
    rw [checkSparseRepair_eq,checkRepair_iff] at h
    have hsub : Includes M fullProfile := fun w hw => (join_accepts compact fullHead29 w).2
      ((compact_language w).2 ((learner_maximal M).1 h.2.2 w hw))
    obtain ⟨a,ha,hb⟩ := full_actual_bad
    exact False.elim (actual_profile_blocks fullProfile M B h.1 h.2.1 hsub H a ha hb)

/-- Arbitrary masks, arbitrary suffix tests, arbitrary family cardinality.
    All such semantic first-layer residual profiles factor through the
    exact multivalued observer. This is stronger than checking each mask. -/
theorem no_complete_first_head_mask_products {J : Nat} {I : Type} (M : DFA J) (B : Nat)
    (mask : I → Option Nat → Bool) (tail : I → List Nat) (cen : I → Option Nat → Option Nat)
    (F : Fin 223 → (I → Bool) → Option Nat → Bool)
    (h : ∀ w : Word, B≤w.pairs.length → (M.accepts w ↔
      F (compact.run compact.start w.pairs) (fun i => (Heads obs1 ⟨w.pairs++tail i,cen i w.center⟩).all (mask i)) w.center=true)) :
    checkSparseRepair M=false := by
  apply no_complete_first_head_profile_repair M B
  intro u v hu hv he hr hc
  have hm : (fun i => (Heads obs1 ⟨u.pairs++tail i,cen i u.center⟩).all (mask i))=
      (fun i => (Heads obs1 ⟨v.pairs++tail i,cen i v.center⟩).all (mask i)) := by
    funext i
    rw [hc]
    apply Bool.eq_iff_iff.mpr
    rw [List.all_eq_true,List.all_eq_true]
    constructor
    · intro H z hz
      exact H z ((hr (tail i) (cen i v.center) z).2 hz)
    · intro H z hz
      exact H z ((hr (tail i) (cen i v.center) z).1 hz)
  rw [h u hu,h v hv,he,hm,hc]

/-- Actual state-products of arbitrary finite families of first-layer
    mask observers are covered whenever their states are genuine semantic
    (right-language-distinguishable) states. Arbitrary decorations are not
    presumed minimal and are not excluded by this corollary. -/
theorem no_complete_head_minimal_mask_state_products {J : Nat} {I : Type} (M : DFA J) (B : Nat)
    (sizes : I → Nat) (P : (i : I) → DFA (sizes i)) (mask : I → Option Nat → Prop)
    (hsem : ∀ i w, (P i).accepts w ↔ allMask (Heads obs1 w) (mask i))
    (hminimal : ∀ (i : I) (a b : Fin (sizes i)),
      (∀ (tail : List Nat) (c : Option Nat), (P i).final ((P i).run a tail) c=true ↔
        (P i).final ((P i).run b tail) c=true) → a=b)
    (F : Fin 223 → ((i : I) → Fin (sizes i)) → Option Nat → Bool)
    (h : ∀ w : Word, B≤w.pairs.length → (M.accepts w ↔
      F (compact.run compact.start w.pairs) (fun i => (P i).run (P i).start w.pairs) w.center=true)) :
    checkSparseRepair M=false := by
  apply no_complete_first_head_profile_repair M B
  intro u v hu hv he hr hc
  have hm : (fun i => (P i).run (P i).start u.pairs)=(fun i => (P i).run (P i).start v.pairs) := by
    funext i
    apply hminimal i
    intro tail c
    have H := (hsem i ⟨u.pairs++tail,c⟩).trans
      (((residual_complete obs1 u.pairs v.pairs).1 hr tail c (mask i)).trans (hsem i ⟨v.pairs++tail,c⟩).symm)
    change (P i).final ((P i).run (P i).start (u.pairs++tail)) c=true ↔
      (P i).final ((P i).run (P i).start (v.pairs++tail)) c=true at H
    rwa [DFA.run_append,DFA.run_append] at H
  rw [h u hu,h v hv,he,hm,hc]

/-- Direct original-certificate conclusion with the same precise semantic
    observer restriction; original Closed, Safe and accepts unchanged. -/
theorem no_original_complete_head_profile {J : Nat} (M : DFA J) (B : Nat)
    (hobs : ∀ u v : Word, B≤u.pairs.length → B≤v.pairs.length →
      compact.run compact.start u.pairs=compact.run compact.start v.pairs →
      HeadResidual obs1 u.pairs v.pairs → u.center=v.center → (M.accepts u ↔ M.accepts v)) :
    Closed M → Safe M → ¬ M.accepts ⟨[7],some 18⟩ := by
  intro hc hsafe hseed
  have him := (image_inclusion M).2 ⟨hc,hseed⟩
  have hs : Safe (image M) := fun L p ha hw => hsafe L p ha (him _ hw)
  have hpass : checkSparseRepair M=true := by rw [checkSparseRepair_eq,checkRepair_iff]; exact ⟨hc,hseed,hs⟩
  exact Bool.false_ne_true ((no_complete_first_head_profile_repair M B hobs).symm.trans hpass)

#print axioms full_cell_decomp
#print axioms full_cell_project
#print axioms full_individual_cert
#print axioms full_free_unique_proof
#print axioms full_free_exit
#print axioms full_mixed_exit
#print axioms full_full_exit
#print axioms full_individual_rank_bound
#print axioms full_hybrid_bad
#print axioms full_actual_bad
#print axioms no_complete_first_head_profile_repair
#print axioms no_complete_first_head_mask_products
#print axioms no_complete_head_minimal_mask_state_products
#print axioms no_original_complete_head_profile
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
