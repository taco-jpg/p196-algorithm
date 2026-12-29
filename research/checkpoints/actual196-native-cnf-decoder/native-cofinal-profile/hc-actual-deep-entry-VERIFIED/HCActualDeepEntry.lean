import HCActualCofinalStateEntry
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000
variable {J : Nat}

/-- Cofinal actual full-word states restricted to genuine growth targets.
    Their original terminal center is always none. -/
def ActualGrowthFullStateCofinal (M : DFA J) (s : Fin J) : Prop :=
  ∀ B, ∃ t, B≤(actualWord t).pairs.length ∧
    (actualWord t).pairs.length < (actualWord (t+1)).pairs.length ∧
    M.run M.start (actualWord (t+1)).pairs=s

theorem actualGrowthFullStateCofinal_accepts_none (M : DFA J)
    (hc : Closed M) (hs : M.accepts ⟨[7],some 18⟩) {s : Fin J}
    (h : ActualGrowthFullStateCofinal M s) : M.final s none=true := by
  obtain ⟨t,_,hg,hq⟩ := h 0
  have ha := actual_accepts_every M hc hs (t+1)
  change M.final (M.run M.start (actualWord (t+1)).pairs) (actualWord (t+1)).center=true at ha
  rw [hq,actual_growth_target_none t hg] at ha
  exact ha

/-- Uniform threshold for the complete finite state index, not an
    observed finite orbit horizon. -/
theorem actual_growth_full_tail (M : DFA J) :
    ∃ D : Nat, ∀ t, D≤(actualWord t).pairs.length →
      (actualWord t).pairs.length < (actualWord (t+1)).pairs.length →
      ActualGrowthFullStateCofinal M (M.run M.start (actualWord (t+1)).pairs) := by
  let P (s : Fin J) (B : Nat) := ∃ t, B≤(actualWord t).pairs.length ∧
    (actualWord t).pairs.length < (actualWord (t+1)).pairs.length ∧
    M.run M.start (actualWord (t+1)).pairs=s
  have hm : ∀ a l m, l≤m → P a m → P a l := by
    intro a l m hle hp
    obtain ⟨t,ht,hg,hq⟩ := hp
    exact ⟨t,Nat.le_trans hle ht,hg,hq⟩
  obtain ⟨D,hD⟩ := finite_monotone_tail (List.finRange J) P hm
  refine ⟨D,?_⟩
  intro t ht hg
  exact hD _ (List.mem_ofFn.mpr ⟨_,rfl⟩) ⟨t,ht,hg,rfl⟩

/-- Entry at genuinely deep prefix position, rather than a bounded
    first-letter transition on arbitrarily wide words. -/
def ActualDeepGrowthEntryFiber (M : DFA J) (i : ActualFullEntryIndex J) (B : Nat) : Prop :=
  ∃ t : Nat, ∃ p r : List Nat,
    (actualWord t).pairs.length < (actualWord (t+1)).pairs.length ∧
    (actualWord (t+1)).pairs=p++i.2.val::r ∧ B≤p.length ∧
    M.run M.start p=i.1 ∧
    ¬ActualGrowthFullStateCofinal M i.1 ∧
    ActualGrowthFullStateCofinal M (M.step i.1 i.2.val)

theorem actualDeepGrowthEntryFiber_mono (M : DFA J) (i : ActualFullEntryIndex J) (B C : Nat)
    (hBC : B≤C) (h : ActualDeepGrowthEntryFiber M i C) :
    ActualDeepGrowthEntryFiber M i B := by
  obtain ⟨t,p,r,hg,hpairs,hC,hrest⟩ := h
  exact ⟨t,p,r,hg,hpairs,Nat.le_trans hBC hC,hrest⟩

/-- Sharp alternative: either a fixed inter-class transition occurs at
    arbitrarily deep literal prefixes of true actual growth targets,
    or ALL sufficiently deep prefixes of ALL true growth targets
    themselves belong to the cofinal growth-full-word state class.
    Neither alternative follows from observing a finite sample. -/
theorem actual_growth_deep_entry_or_tail (M : DFA J) :
    (∃ i : ActualFullEntryIndex J, (∀ B, ActualDeepGrowthEntryFiber M i B) ∧
      i.1≠M.step i.1 i.2.val) ∨
    (∃ D : Nat, ∀ t (p r : List Nat),
      (actualWord t).pairs.length < (actualWord (t+1)).pairs.length →
      (actualWord (t+1)).pairs=p++r → D≤p.length →
      ActualGrowthFullStateCofinal M (M.run M.start p)) := by
  classical
  by_cases htail : ∃ D : Nat, ∀ t (p r : List Nat),
      (actualWord t).pairs.length < (actualWord (t+1)).pairs.length →
      (actualWord (t+1)).pairs=p++r → D≤p.length →
      ActualGrowthFullStateCofinal M (M.run M.start p)
  · exact Or.inr htail
  · left
    obtain ⟨D,hD⟩ := actual_growth_full_tail M
    let L := (List.finRange J).flatMap (fun s => (List.finRange 19).map (fun a => (s,a)))
    have H : ∀ B, ∃ i∈L, ActualDeepGrowthEntryFiber M i B := by
      intro B
      have hh : ∃ t : Nat, ∃ p r : List Nat,
          (actualWord t).pairs.length < (actualWord (t+1)).pairs.length ∧
          (actualWord (t+1)).pairs=p++r ∧ max B (D+1)≤p.length ∧
          ¬ActualGrowthFullStateCofinal M (M.run M.start p) := by
        apply Classical.byContradiction
        intro hn
        apply htail
        refine ⟨max B (D+1),?_⟩
        intro t p r hg hp hl
        apply Classical.byContradiction
        intro hnot
        exact hn ⟨t,p,r,hg,hp,hl,hnot⟩
      obtain ⟨t,p,r,hg,hpairs,hdepth,hout⟩ := hh
      have hplen : p.length≤(actualWord (t+1)).pairs.length := by rw [hpairs,List.length_append]; omega
      obtain ⟨hd,_,_⟩ := actual_growth_exact t hg
      have hwidth : D≤(actualWord t).pairs.length := by omega
      have hin := hD t hwidth hg
      rw [hpairs,DFA.run_append] at hin
      obtain ⟨u,v,a,hr,hu,hv⟩ := state_predicate_entry M
        (ActualGrowthFullStateCofinal M) (M.run M.start p) r hout hin
      have hw : (actualWord (t+1)).pairs=(p++u)++a::v := by rw [hpairs,hr,List.append_assoc]
      have hletters := fold_pairs_lt _ _ (actual_admissible (t+1))
      change ∀ x∈(actualWord (t+1)).pairs, x<19 at hletters
      have ha := hletters a (by rw [hw]; simp)
      let i : ActualFullEntryIndex J := (M.run M.start (p++u),⟨a,ha⟩)
      have hq : M.run M.start (p++u)=M.run (M.run M.start p) u := DFA.run_append _ _ _ _
      refine ⟨i,?_,t,p++u,v,hg,hw,?_,rfl,?_,?_⟩
      · exact List.mem_flatMap.mpr ⟨i.1,List.mem_ofFn.mpr ⟨_,rfl⟩,
          List.mem_map.mpr ⟨i.2,List.mem_ofFn.mpr ⟨_,rfl⟩,rfl⟩⟩
      · rw [List.length_append]; omega
      · change ¬ActualGrowthFullStateCofinal M (M.run M.start (p++u))
        rw [hq]; exact hu
      · change ActualGrowthFullStateCofinal M (M.step (M.run M.start (p++u)) a)
        rw [hq]; exact hv
    obtain ⟨i,_,hi⟩ := finite_cofinal_fiber L (ActualDeepGrowthEntryFiber M)
      (actualDeepGrowthEntryFiber_mono M) H
    obtain ⟨t,p,r,_,_,_,_,hout,hin⟩ := hi 0
    exact ⟨i,hi,fun he => hout (he.symm ▸ hin)⟩

/-- Under the original Closed/seed assumptions, the tail alternative
    forces every sufficiently deep literal truncated growth word
    with absent center itself accepted, even when that prefix is not
    an actual full word. Thus a cofinal supply of true bad truncated
    prefixes would defeat this branch. -/
theorem original_growth_deep_entry_or_accepting_prefix_tail (M : DFA J)
    (hc : Closed M) (hs : M.accepts ⟨[7],some 18⟩) :
    (∃ i : ActualFullEntryIndex J, (∀ B, ActualDeepGrowthEntryFiber M i B) ∧
      i.1≠M.step i.1 i.2.val) ∨
    (∃ D : Nat, ∀ t (p r : List Nat),
      (actualWord t).pairs.length < (actualWord (t+1)).pairs.length →
      (actualWord (t+1)).pairs=p++r → D≤p.length →
      M.accepts ⟨p,none⟩) := by
  rcases actual_growth_deep_entry_or_tail M with h|⟨D,hD⟩
  · exact Or.inl h
  · exact Or.inr ⟨D,fun t p r hg hp hlen =>
      actualGrowthFullStateCofinal_accepts_none M hc hs (hD t p r hg hp hlen)⟩

#print axioms ActualGrowthFullStateCofinal
#print axioms actualGrowthFullStateCofinal_accepts_none
#print axioms actual_growth_full_tail
#print axioms ActualDeepGrowthEntryFiber
#print axioms actualDeepGrowthEntryFiber_mono
#print axioms actual_growth_deep_entry_or_tail
#print axioms original_growth_deep_entry_or_accepting_prefix_tail
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
