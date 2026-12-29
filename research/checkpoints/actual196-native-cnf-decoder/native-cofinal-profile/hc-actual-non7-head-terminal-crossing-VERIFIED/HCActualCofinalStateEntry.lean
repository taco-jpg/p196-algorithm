import HCHeadSingletonCofinal
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000
variable {J : Nat}

/-- Exact full-word state class, genuinely cofinally attained on
    original actual orbit widths. Prefix occurrences do not count. -/
def ActualFullStateCofinal (M : DFA J) (s : Fin J) : Prop :=
  ∀ B, ∃ t, B≤(actualWord t).pairs.length ∧ M.run M.start (actualWord t).pairs=s

/-- Generic finite-word first entry to any state predicate, no
    decidability assumption or original arithmetic hypothesis. -/
theorem state_predicate_entry (M : DFA J) (P : Fin J → Prop)
    (s : Fin J) (xs : List Nat) (hs : ¬P s) (ht : P (M.run s xs)) :
    ∃ p r : List Nat, ∃ q : Nat, xs=p++q::r ∧
      ¬P (M.run s p) ∧ P (M.step (M.run s p) q) := by
  classical
  induction xs generalizing s with
  | nil => exact False.elim (hs ht)
  | cons a xs ih =>
    by_cases he : P (M.step s a)
    · exact ⟨[],xs,a,rfl,hs,he⟩
    · obtain ⟨p,r,q,hxs,hp,hq⟩ := ih (M.step s a) he ht
      exact ⟨a::p,r,q,by rw [hxs]; rfl,hp,hq⟩

abbrev ActualFullEntryIndex (J : Nat) := Fin J × Fin 19

/-- A genuine literal prefix transition on a real non7 growth-target
    word, entering the cofinal FULL actual state class. The prefix
    depth is not asserted unbounded, only the actual word width. -/
def ActualFullEntryFiber (M : DFA J) (i : ActualFullEntryIndex J) (B : Nat) : Prop :=
  ∃ t : Nat, ∃ p r : List Nat,
    B≤(actualWord t).pairs.length ∧
    (actualWord t).pairs.length<(actualWord (t+1)).pairs.length ∧
    gcActualHead (t+1)≠7 ∧
    (actualWord (t+1)).pairs=p++i.2.val::r ∧ 0<p.length ∧
    M.run M.start p=i.1 ∧
    ¬ActualFullStateCofinal M i.1 ∧
    ActualFullStateCofinal M (M.step i.1 i.2.val)

theorem actualFullEntryFiber_mono (M : DFA J) (i : ActualFullEntryIndex J) (B C : Nat)
    (hBC : B≤C) (h : ActualFullEntryFiber M i C) : ActualFullEntryFiber M i B := by
  obtain ⟨t,p,r,hC,hrest⟩ := h
  exact ⟨t,p,r,Nat.le_trans hBC hC,hrest⟩

/-- For every hypothetical original Closed/Safe/seed M, a FIXED
    directed literal transition from outside to inside the set of
    genuine cofinal full actual states occurs on actual growth
    targets of arbitrarily large widths. The source is necessarily
    distinct from the target. This is a forced interaction of two
    disjoint state classes, but not a return to the t28 block orbit
    or an unbounded number of states. -/
theorem original_cofinal_actual_full_entry (M : DFA J)
    (hc : Closed M) (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩) :
    ∃ i : ActualFullEntryIndex J, (∀ B, ActualFullEntryFiber M i B) ∧
      ¬ActualFullStateCofinal M i.1 ∧
      ActualFullStateCofinal M (M.step i.1 i.2.val) ∧
      i.1≠M.step i.1 i.2.val := by
  obtain ⟨j,hpos,h7,hj,hfalse,hnever,hfull,houtside⟩ :=
    original_cofinal_non7_head_all_terminal_disjoint M hc hsafe hs
  have hs0 : ¬ActualFullStateCofinal M (M.step M.start j.1.val) := by
    intro he
    obtain ⟨t,_,ht⟩ := he 0
    exact hnever t ht.symm
  have hfinal : ActualFullStateCofinal M j.2 := by
    intro B
    obtain ⟨t,xs,hB,hg,hcen,hhead,hpositive,hq⟩ := hj B
    exact ⟨t+1,by omega,hq⟩
  let L := (List.finRange J).flatMap (fun s => (List.finRange 19).map (fun a => (s,a)))
  have hH : ∀ B, ∃ i∈L, ActualFullEntryFiber M i B := by
    intro B
    obtain ⟨t,xs,hB,hg,hcen,hhead,hpositive,hq⟩ := hj B
    have he : gcActualHead (t+1)=j.1.val := gcActual_head_from_pairs (t+1) j.1.val xs hhead
    have hgn7 : gcActualHead (t+1)≠7 := by rw [he]; exact h7
    have hgrow : (actualWord t).pairs.length<(actualWord (t+1)).pairs.length := by omega
    have hq' : M.run (M.step M.start j.1.val) xs=j.2 := by
      rw [hhead] at hq
      exact hq
    have hh : ActualFullStateCofinal M (M.run (M.step M.start j.1.val) xs) := by
      rw [hq']; exact hfinal
    obtain ⟨p,r,a,hxs,hp,ht⟩ := state_predicate_entry M (ActualFullStateCofinal M)
      (M.step M.start j.1.val) xs hs0 hh
    have hwhole : (actualWord (t+1)).pairs=(j.1.val::p)++a::r := by rw [hhead,hxs]; rfl
    have hv := fold_pairs_lt _ _ (actual_admissible (t+1))
    change ∀ x∈(actualWord (t+1)).pairs, x<19 at hv
    have ha : a<19 := hv a (by rw [hwhole]; simp)
    let i : ActualFullEntryIndex J := (M.run M.start (j.1.val::p),⟨a,ha⟩)
    refine ⟨i,?_,t,j.1.val::p,r,hB,hgrow,hgn7,hwhole,by simp,rfl,hp,ht⟩
    exact List.mem_flatMap.mpr ⟨i.1,List.mem_ofFn.mpr ⟨_,rfl⟩,
      List.mem_map.mpr ⟨i.2,List.mem_ofFn.mpr ⟨_,rfl⟩,rfl⟩⟩
  obtain ⟨i,_,hi⟩ := finite_cofinal_fiber L (ActualFullEntryFiber M) (actualFullEntryFiber_mono M) hH
  obtain ⟨t,p,r,_,_,_,_,_,_,hs',ht'⟩ := hi 0
  exact ⟨i,hi,hs',ht',fun he => hs' (he.symm ▸ ht')⟩

#print axioms ActualFullStateCofinal
#print axioms state_predicate_entry
#print axioms ActualFullEntryFiber
#print axioms actualFullEntryFiber_mono
#print axioms original_cofinal_actual_full_entry
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
