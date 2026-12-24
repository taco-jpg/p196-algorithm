import P196.Bands.Interfaces.InterfaceDictionary.Bulk

/-! A literal finite transition function on the listed coefficient records.
Decoding a record constructs the actual profile and its unique carries.
The escape state is absorbing; accepted shifts remain edge annotations. -/

namespace PaperInterfaceDictionary

open Agent109 PaperIsolatedInterfaces PaperInterfaceSymmetry PaperInterfaceGrowth

def decodeProfile {p : Nat} (F : Phases p) (j : Nat) (hj : j<p) (o : Bool)
    (W : Word) (hW : Bounded W) : Profile where
  row:=stateRow F (j,o,W)
  bounded:=by
    intro i
    have hl:=F.legalA j hj
    have hr:=F.legalB j hj
    have hm:=extend_bound W hW i
    unfold stateRow decode
    split
    · cases o <;> simp only [tailLow,Bool.false_eq_true,Bool.true_eq,if_false,if_true] <;> omega
    · split
      · exact hm
      · cases o <;> simp only [tailHigh,Bool.false_eq_true,Bool.true_eq,if_false,if_true] <;> omega
  lo:=0
  hi:=W.length
  ordered:=by omega
  low:=tailLow (F.A j) (F.B j) o
  high:=tailHigh (F.A j) (F.B j) o
  low_non9:=by
    cases o
    · exact (F.legalA j hj).2
    · exact (F.legalB j hj).2
  high_non9:=by
    cases o
    · exact (F.legalB j hj).2
    · exact (F.legalA j hj).2
  left_tail:=by
    intro i hi
    simp only [stateRow,decode,if_pos hi]
  right_tail:=by
    intro i hi
    simp only [stateRow,decode,if_neg (show ¬i<0 by omega),if_neg (show ¬i<(W.length:Int) by omega)]

def decodeState {p : Nat} (F : Phases p) (H : Nat) (s : State)
    (hs : s∈phasedDictionary p H) : Profile :=
  let h:=(mem_phasedDictionary p H s.1 s.2.1 s.2.2).mp hs
  decodeProfile F s.1 h.1 s.2.1 s.2.2 h.2.2

theorem decodeState_phase {p : Nat} (F : Phases p) (H : Nat) (s : State)
    (hs : s∈phasedDictionary p H) : AtPhase F s.1 s.2.1 (decodeState F H s hs) :=
  ⟨rfl,rfl⟩

theorem decodeState_row {p : Nat} (F : Phases p) (H : Nat) (s : State)
    (hs : s∈phasedDictionary p H) : (decodeState F H s hs).row=stateRow F s := rfl

noncomputable def stepRecord {p : Nat} (F : Phases p) (H : Nat) (s : State)
    (hs : s∈phasedDictionary p H) (d : Bool) : Outcome :=
  nextOutcome F H s.1 ((mem_phasedDictionary p H s.1 s.2.1 s.2.2).mp hs).1
    s.2.1 (decodeState F H s hs) (decodeState_phase F H s hs) d

theorem stepRecord_state_mem {p : Nat} (F : Phases p) (H : Nat) (s : State)
    (hs : s∈phasedDictionary p H) (d : Bool) :
    (stepRecord F H s hs d).map Prod.fst∈dictionaryStates p H :=
  nextOutcome_state_mem F H _ _ _ _ _ d

theorem stepRecord_sound {p : Nat} (F : Phases p) (H : Nat) (s : State)
    (hs : s∈phasedDictionary p H) (d : Bool) (s' : State) (v : Int)
    (he : stepRecord F H s hs d=some (s',v)) :
    s'∈phasedDictionary p H ∧
      ((decodeState F H s hs).update d).row=shiftRow v (stateRow F s') ∧
      IsCut (stateRow F s') ((decodeState F H s hs).update d).low 0 ∧
      ∀ z,((decodeState F H s hs).update d).row=shiftRow z (stateRow F s') → z=v :=
  nextOutcome_sound F H _ _ _ _ _ d s' v he

theorem normalized_step_record {p : Nat} (F : Phases p) (H j : Nat) (hj : j<p)
    (o : Bool) (u : Profile) (h : AtPhase F j o u)
    (hc : canonicalCut u (phase_distinct F j hj o u h)=0)
    (hw : coreWidth u (phase_distinct F j hj o u h)≤H) (d : Bool) :
    ∃ hs : (j,o,coreWord u (phase_distinct F j hj o u h))∈phasedDictionary p H,
      stepRecord F H (j,o,coreWord u (phase_distinct F j hj o u h)) hs d=
        nextOutcome F H j hj o u h d := by
  let hd:=phase_distinct F j hj o u h
  have hs : (j,o,coreWord u hd)∈phasedDictionary p H :=
    (mem_phasedDictionary p H j o _).mpr ⟨hj,by rwa [coreWord_length],coreWord_bounded _ _⟩
  refine ⟨hs,?_⟩
  have hr:=phase_core_reconstruction F j o u h hd
  rw [hc] at hr
  have he : (decodeState F H (j,o,coreWord u hd) hs).row=u.row := by
    funext i
    have hh:=congrFun hr i
    change u.row i=stateRow F (j,o,coreWord u hd) (i-0) at hh
    simpa only [Int.sub_zero] using hh.symm
  exact normalizeOutcome_ext H ((j+1)%p) o _ _ _ _ (update_ext _ _ he d)

noncomputable def finiteStep {p : Nat} (F : Phases p) (H : Nat) (s : Option State)
    (hs : s∈dictionaryStates p H) (d : Bool) : Outcome := by
  cases s with
  | none => exact none
  | some s => exact stepRecord F H s (by simpa [dictionaryStates] using hs) d

theorem finiteStep_state_mem {p : Nat} (F : Phases p) (H : Nat) (s : Option State)
    (hs : s∈dictionaryStates p H) (d : Bool) :
    (finiteStep F H s hs d).map Prod.fst∈dictionaryStates p H := by
  cases s with
  | none => exact List.mem_cons_self
  | some s => exact stepRecord_state_mem F H s _ d

theorem finite_dictionary_machine {p : Nat} (F : Phases p) (H : Nat) :
    (dictionaryStates p H).Nodup ∧
      (dictionaryStates p H).length=p*(2*coreCount H)+1 ∧
      ∀ s,∀ hs : s∈dictionaryStates p H,∀ d,
        (finiteStep F H s hs d).map Prod.fst∈dictionaryStates p H :=
  ⟨dictionaryStates_nodup p H,dictionary_state_count p H,finiteStep_state_mem F H⟩

end PaperInterfaceDictionary

#print axioms PaperInterfaceDictionary.decodeState_row
#print axioms PaperInterfaceDictionary.stepRecord_sound
#print axioms PaperInterfaceDictionary.normalized_step_record
#print axioms PaperInterfaceDictionary.finite_dictionary_machine
