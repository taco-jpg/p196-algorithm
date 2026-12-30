import P196.Bands.Interfaces.InterfaceDictionary.Phases

/-! Actual normalized transitions and the single width-escape state.
Integer normalization shifts label transitions, not dictionary states. -/

namespace PaperInterfaceDictionary

open Agent109 PaperIsolatedInterfaces PaperInterfaceSymmetry PaperInterfaceGrowth

abbrev Outcome := Option (State × Int)

noncomputable def normalizeOutcome (H j : Nat) (o : Bool)
    (u : Profile) (hd : u.low≠u.high) : Outcome :=
  if coreWidth u hd≤H then some ((j,o,coreWord u hd),canonicalCut u hd) else none

theorem normalizeOutcome_none_iff (H j : Nat) (o : Bool)
    (u : Profile) (hd : u.low≠u.high) :
    normalizeOutcome H j o u hd=none ↔ H<coreWidth u hd := by
  by_cases hw : coreWidth u hd≤H <;> simp only [normalizeOutcome,hw,if_true,if_false]
  · simp only [Option.some_ne_none,false_iff]
    omega
  · simp only [true_iff]
    omega

theorem normalizeOutcome_some_iff (H j : Nat) (o : Bool)
    (u : Profile) (hd : u.low≠u.high) (s : State) (v : Int) :
    normalizeOutcome H j o u hd=some (s,v) ↔
      coreWidth u hd≤H ∧ s=(j,o,coreWord u hd) ∧ v=canonicalCut u hd := by
  constructor
  · intro h
    by_cases hw : coreWidth u hd≤H
    · rw [normalizeOutcome,if_pos hw] at h
      have he:=Prod.mk.inj (Option.some.inj h)
      exact ⟨hw,he.1.symm,he.2.symm⟩
    · rw [normalizeOutcome,if_neg hw] at h
      cases h
  · rintro ⟨hw,rfl,rfl⟩
    simp only [normalizeOutcome,if_pos hw]

theorem normalizeOutcome_ext (H j : Nat) (o : Bool)
    (u v : Profile) (hu : u.low≠u.high) (hv : v.low≠v.high) (he : u.row=v.row) :
    normalizeOutcome H j o u hu=normalizeOutcome H j o v hv := by
  simp only [normalizeOutcome,coreWidth_ext u v hu hv he,coreWord_ext u v hu hv he,
    canonicalCut_ext u v hu hv he]

theorem normalizeOutcome_state_mem (p H j : Nat) (hj : j<p) (o : Bool)
    (u : Profile) (hd : u.low≠u.high) :
    (normalizeOutcome H j o u hd).map Prod.fst∈dictionaryStates p H := by
  by_cases hw : coreWidth u hd≤H
  · rw [normalizeOutcome,if_pos hw]
    exact canonical_record_mem p H j hj o u hd hw
  · rw [normalizeOutcome,if_neg hw]
    exact List.mem_cons_self

theorem updated_distinct {p : Nat} (F : Phases p) (j : Nat) (hj : j<p)
    (o : Bool) (u : Profile) (h : AtPhase F j o u) (d : Bool) :
    (u.update d).low≠(u.update d).high :=
  phase_distinct F ((j+1)%p) (Nat.mod_lt _ F.positive) o (u.update d)
    (phase_update F j hj o u h d)

noncomputable def nextOutcome {p : Nat} (F : Phases p) (H j : Nat) (hj : j<p)
    (o : Bool) (u : Profile) (h : AtPhase F j o u) (d : Bool) : Outcome :=
  normalizeOutcome H ((j+1)%p) o (u.update d) (updated_distinct F j hj o u h d)

theorem nextOutcome_none_iff {p : Nat} (F : Phases p) (H j : Nat) (hj : j<p)
    (o : Bool) (u : Profile) (h : AtPhase F j o u) (d : Bool) :
    nextOutcome F H j hj o u h d=none ↔
      H<coreWidth (u.update d) (updated_distinct F j hj o u h d) :=
  normalizeOutcome_none_iff H _ o _ _

theorem nextOutcome_state_mem {p : Nat} (F : Phases p) (H j : Nat) (hj : j<p)
    (o : Bool) (u : Profile) (h : AtPhase F j o u) (d : Bool) :
    (nextOutcome F H j hj o u h d).map Prod.fst∈dictionaryStates p H :=
  normalizeOutcome_state_mem p H _ (Nat.mod_lt _ F.positive) o _ _

theorem nextOutcome_sound {p : Nat} (F : Phases p) (H j : Nat) (hj : j<p)
    (o : Bool) (u : Profile) (h : AtPhase F j o u) (d : Bool) (s : State) (v : Int)
    (he : nextOutcome F H j hj o u h d=some (s,v)) :
    s∈phasedDictionary p H ∧
      (u.update d).row=shiftRow v (stateRow F s) ∧
      IsCut (stateRow F s) (u.update d).low 0 ∧
      ∀ z,(u.update d).row=shiftRow z (stateRow F s) → z=v := by
  let hd:=updated_distinct F j hj o u h d
  have hh:=(normalizeOutcome_some_iff H ((j+1)%p) o (u.update d) hd s v).mp he
  obtain ⟨hw,rfl,rfl⟩:=hh
  have hp:=phase_update F j hj o u h d
  have hc : IsCut (stateRow F ((j+1)%p,o,coreWord (u.update d) hd)) (u.update d).low 0 := by
    have hcut:=decoded_canonical_cut (u.update d) hd
    simpa only [stateRow,hp.1,hp.2] using hcut
  refine ⟨(mem_phasedDictionary p H _ o _).mpr
    ⟨Nat.mod_lt _ F.positive,by rwa [coreWord_length],coreWord_bounded _ _⟩,
    phase_core_reconstruction F _ o (u.update d) hp hd,hc,?_⟩
  intro z hz
  exact canonical_shift_unique (u.update d) hd _ z hc hz

/-- Once the phase, orientation and normalized core agree, both the
successor state and its integer shift agree. No carry bits are state data. -/
theorem nextOutcome_determined {p : Nat} (F : Phases p) (H j : Nat) (hj : j<p)
    (o : Bool) (u v : Profile) (hu : AtPhase F j o u) (hv : AtPhase F j o v)
    (hcu : canonicalCut u (phase_distinct F j hj o u hu)=0)
    (hcv : canonicalCut v (phase_distinct F j hj o v hv)=0)
    (hW : coreWord u (phase_distinct F j hj o u hu)=coreWord v (phase_distinct F j hj o v hv))
    (d : Bool) : nextOutcome F H j hj o u hu d=nextOutcome F H j hj o v hv d := by
  have he:=normalized_rows_equal u v _ _ (hu.1.trans hv.1.symm) (hu.2.trans hv.2.symm)
    hcu hcv hW
  exact normalizeOutcome_ext H ((j+1)%p) o (u.update d) (v.update d) _ _
    (update_ext u v he d)

/-- The finite-word adapter uses the original ordinary clock. Literal
isolation derives the entire updated profile before normalization. -/
theorem ordinary_dictionary_transition {p : Nat} (F : Phases p) (H j : Nat) (hj : j<p)
    (o : Bool) (n : Nat) (u v : Profile) (h : AtPhase F j o u) (a b : Int)
    (ht : IsolatedTransition n u v a b) :
    ∃ hv : v.low≠v.high,
      AtPhase F ((j+1)%p) o v ∧
      normalizeOutcome H ((j+1)%p) o v hv=nextOutcome F H j hj o u h (clock n) ∧
      (normalizeOutcome H ((j+1)%p) o v hv).map Prod.fst∈dictionaryStates p H := by
  have he:=transition_row n u v a b ht
  have hp:=phase_ext F ((j+1)%p) o (u.update (clock n)) v he
    (phase_update F j hj o u h (clock n))
  let hv:=phase_distinct F ((j+1)%p) (Nat.mod_lt _ F.positive) o v hp
  refine ⟨hv,hp,?_,?_⟩
  · exact normalizeOutcome_ext H ((j+1)%p) o v (u.update (clock n)) hv _ he.symm
  · exact normalizeOutcome_state_mem p H _ (Nat.mod_lt _ F.positive) o v hv

end PaperInterfaceDictionary

#print axioms PaperInterfaceDictionary.normalizeOutcome_none_iff
#print axioms PaperInterfaceDictionary.normalizeOutcome_some_iff
#print axioms PaperInterfaceDictionary.normalizeOutcome_ext
#print axioms PaperInterfaceDictionary.nextOutcome_none_iff
#print axioms PaperInterfaceDictionary.nextOutcome_state_mem
#print axioms PaperInterfaceDictionary.nextOutcome_sound
#print axioms PaperInterfaceDictionary.nextOutcome_determined
#print axioms PaperInterfaceDictionary.ordinary_dictionary_transition
