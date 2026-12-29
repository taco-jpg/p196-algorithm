import HCHeadSingletonCofinal
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000
variable {J : Nat}

/-- Original terminal labels on all eleven valid center slots. -/
def AllLegalFinalsFalse (M : DFA J) (s : Fin J) : Prop :=
  ∀ z : Fin 11, M.final s (slotCenter z.val)=false

/-- Exact finite-word transition crossing, independent of the
    arithmetic: from a state with no legal final label to a state
    with some legal final label, some literal edge changes class. -/
theorem legal_terminal_path_crossing (M : DFA J) (s : Fin J) (xs : List Nat)
    (hs : AllLegalFinalsFalse M s)
    (ht : ∃ z : Fin 11, M.final (M.run s xs) (slotCenter z.val)=true) :
    ∃ p r : List Nat, ∃ a : Nat, ∃ z : Fin 11,
      xs=p++a::r ∧ AllLegalFinalsFalse M (M.run s p) ∧
      M.final (M.step (M.run s p) a) (slotCenter z.val)=true := by
  classical
  induction xs generalizing s with
  | nil =>
    obtain ⟨z,hte⟩ := ht
    have hh := hs z
    exact False.elim (Bool.false_ne_true (hh.symm.trans hte))
  | cons a xs ih =>
    by_cases he : ∃ z : Fin 11, M.final (M.step s a) (slotCenter z.val)=true
    · obtain ⟨z,hz⟩ := he
      exact ⟨[],xs,a,z,rfl,hs,hz⟩
    · have hstep : AllLegalFinalsFalse M (M.step s a) := by
        intro z
        cases hz : M.final (M.step s a) (slotCenter z.val)
        · rfl
        · exact False.elim (he ⟨z,hz⟩)
      obtain ⟨p,r,q,z,hxs,hp,hz⟩ := ih (M.step s a) hstep ht
      exact ⟨a::p,r,q,z,by rw [hxs]; rfl,hp,hz⟩

/-- All actual non7-headed growth targets contain a literal prefix
    transition from an all-terminal-rejecting state to a state with
    some accepting legal terminal. It is genuinely on that actual
    word's prefix run, rather than on a permuted virtual suffix. -/
theorem actual_growth_prefix_terminal_crossing (M : DFA J)
    (hc : Closed M) (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩)
    (t : Nat) (hg : (actualWord t).pairs.length<(actualWord (t+1)).pairs.length)
    (h7 : gcActualHead (t+1)≠7) :
    ∃ p r : List Nat, ∃ a : Nat, ∃ z : Fin 11,
      (actualWord (t+1)).pairs=p++a::r ∧ 0<p.length ∧ a<19 ∧
      AllLegalFinalsFalse M (M.run M.start p) ∧
      M.final (M.step (M.run M.start p) a) (slotCenter z.val)=true := by
  obtain ⟨b,xs,hhead,hpos,hsmall⟩ := actual_growth_target_head_small t hg
  have he := gcActual_head_from_pairs (t+1) b xs hhead
  rw [he] at h7
  have hstart : AllLegalFinalsFalse M (M.step M.start b) :=
    non7_growth_head_all_finals_false M hc hsafe hs b hpos hsmall h7
  have hfull := actual_accepts_every M hc hs (t+1)
  have hcen := actual_growth_target_none t hg
  change M.final (M.run M.start (actualWord (t+1)).pairs) (actualWord (t+1)).center=true at hfull
  rw [hhead,hcen] at hfull
  obtain ⟨p,r,a,z,hxs,hp,hz⟩ := legal_terminal_path_crossing M (M.step M.start b) xs hstart ⟨0,hfull⟩
  have hwhole : (actualWord (t+1)).pairs=(b::p)++a::r := by rw [hhead,hxs]; rfl
  have hv := fold_pairs_lt _ _ (actual_admissible (t+1))
  change ∀ x∈(actualWord (t+1)).pairs, x<19 at hv
  have ha : a<19 := hv a (by rw [hwhole]; simp)
  exact ⟨b::p,r,a,z,hwhole,by simp,ha,hp,hz⟩

abbrev ActualTerminalCrossIndex (J : Nat) := Fin J × Fin 19 × Fin 11

/-- Cofinal literal actual prefix-transition witness, with a source
    width lower bound and a fixed M-state/letter/legal-terminal slot.
    The crossing prefix itself is nonempty but NOT claimed unbounded. -/
def ActualTerminalCrossFiber (M : DFA J) (i : ActualTerminalCrossIndex J) (B : Nat) : Prop :=
  ∃ t : Nat, ∃ p r : List Nat,
    B≤(actualWord t).pairs.length ∧
    (actualWord t).pairs.length<(actualWord (t+1)).pairs.length ∧
    gcActualHead (t+1)≠7 ∧
    (actualWord (t+1)).pairs=p++i.2.1.val::r ∧ 0<p.length ∧
    M.run M.start p=i.1 ∧
    AllLegalFinalsFalse M i.1 ∧
    M.final (M.step i.1 i.2.1.val) (slotCenter i.2.2.val)=true

theorem actualTerminalCrossFiber_mono (M : DFA J) (i : ActualTerminalCrossIndex J) (B C : Nat)
    (hBC : B≤C) (h : ActualTerminalCrossFiber M i C) : ActualTerminalCrossFiber M i B := by
  obtain ⟨t,p,r,hC,hrest⟩ := h
  exact ⟨t,p,r,Nat.le_trans hBC hC,hrest⟩

/-- One exact fixed directed transition of the original hypothetical
    M from an all-terminal-rejecting state to a legal-terminal-
    accepting DISTINCT state occurs in actual non7 growth-target
    words of arbitrarily large width. No assumption on finite
    orbit state factorization and no increasing state count. -/
theorem original_cofinal_actual_terminal_transition (M : DFA J)
    (hc : Closed M) (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩) :
    ∃ i : ActualTerminalCrossIndex J,
      (∀ B, ActualTerminalCrossFiber M i B) ∧
      AllLegalFinalsFalse M i.1 ∧
      M.final (M.step i.1 i.2.1.val) (slotCenter i.2.2.val)=true ∧
      i.1≠M.step i.1 i.2.1.val := by
  let L := (List.finRange J).flatMap (fun s =>
    (List.finRange 19).flatMap (fun a =>
      (List.finRange 11).map (fun z => (s,a,z))))
  have hH : ∀ B, ∃ i∈L, ActualTerminalCrossFiber M i B := by
    intro B
    obtain ⟨t,hB,hg,h7⟩ := actual_non7_growth_cofinal B
    obtain ⟨p,r,a,z,hpairs,hpos,ha,hfalse,htrue⟩ :=
      actual_growth_prefix_terminal_crossing M hc hsafe hs t hg h7
    let i : ActualTerminalCrossIndex J := (M.run M.start p,⟨a,ha⟩,z)
    refine ⟨i,?_,t,p,r,hB,hg,h7,hpairs,hpos,rfl,hfalse,htrue⟩
    exact List.mem_flatMap.mpr ⟨i.1,List.mem_ofFn.mpr ⟨_,rfl⟩,
      List.mem_flatMap.mpr ⟨i.2.1,List.mem_ofFn.mpr ⟨_,rfl⟩,
        List.mem_map.mpr ⟨i.2.2,List.mem_ofFn.mpr ⟨_,rfl⟩,rfl⟩⟩⟩
  obtain ⟨i,_,hi⟩ := finite_cofinal_fiber L (ActualTerminalCrossFiber M)
    (actualTerminalCrossFiber_mono M) hH
  obtain ⟨t,p,r,_,_,_,_,_,_,hfalse,htrue⟩ := hi 0
  refine ⟨i,hi,hfalse,htrue,?_⟩
  intro he
  have hf := hfalse i.2.2
  rw [he,htrue] at hf
  contradiction

#print axioms AllLegalFinalsFalse
#print axioms legal_terminal_path_crossing
#print axioms actual_growth_prefix_terminal_crossing
#print axioms ActualTerminalCrossFiber
#print axioms actualTerminalCrossFiber_mono
#print axioms original_cofinal_actual_terminal_transition
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
