import P196.Bands.Interfaces.InterfaceDictionary.FiniteMachine

/-! Relating the finite machine's relative shift to physical ordinary
coordinates. Translating an interface changes its cut, never its core word. -/

namespace PaperInterfaceDictionary

open Agent109 PaperIsolatedInterfaces PaperInterfaceSymmetry PaperInterfaceGrowth

theorem rightCut_shift (u : Profile) (hd : u.low≠u.high) (v : Int) :
    rightCut (u.shift v) hd=rightCut u hd+v := by
  have hc:=canonicalCut_ext (u.shift v).reflected (u.reflected.shift (-v)) hd.symm hd.symm
    (reflect_shift v u.row)
  rw [canonicalCut_shift] at hc
  unfold rightCut
  omega

theorem coreWidth_shift (u : Profile) (hd : u.low≠u.high) (v : Int) :
    coreWidth (u.shift v) hd=coreWidth u hd := by
  unfold coreWidth
  rw [rightCut_shift,canonicalCut_shift]
  congr 1
  omega

theorem coreWord_shift (u : Profile) (hd : u.low≠u.high) (v : Int) :
    coreWord (u.shift v) hd=coreWord u hd := by
  unfold coreWord
  rw [coreWidth_shift,canonicalCut_shift]
  apply List.map_congr_left
  intro i _
  change u.row (canonicalCut u hd+v+(i:Int)-v)=u.row (canonicalCut u hd+(i:Int))
  congr 1
  omega

def translateOutcome (v : Int) (r : Outcome) : Outcome :=
  r.map (fun x=>(x.1,x.2+v))

theorem normalizeOutcome_shift (H j : Nat) (o : Bool)
    (u : Profile) (hd : u.low≠u.high) (v : Int) :
    normalizeOutcome H j o (u.shift v) hd=translateOutcome v (normalizeOutcome H j o u hd) := by
  unfold normalizeOutcome translateOutcome
  rw [coreWidth_shift,coreWord_shift,canonicalCut_shift]
  by_cases hw : coreWidth u hd≤H <;> simp [hw]

theorem translated_outcome_state (v : Int) (r : Outcome) :
    (translateOutcome v r).map Prod.fst=r.map Prod.fst := by
  cases r with
  | none => rfl
  | some r => rfl

/-- Actual source/target windows give the finite machine's exact
transition, with accepted displacement equal to target cut minus source
cut. The initial width cap is explicit and the actual clock is computed. -/
theorem ordinary_machine_correspondence {p : Nat} (F : Phases p) (H j : Nat) (hj : j<p)
    (o : Bool) (n : Nat) (u v : Profile) (h : AtPhase F j o u) (a b : Int)
    (ht : IsolatedTransition n u v a b)
    (hw : coreWidth u (phase_distinct F j hj o u h)≤H) :
    ∃ hs : (j,o,coreWord u (phase_distinct F j hj o u h))∈phasedDictionary p H,
    ∃ hv : v.low≠v.high,
      AtPhase F ((j+1)%p) o v ∧
      normalizeOutcome H ((j+1)%p) o v hv=
        translateOutcome (canonicalCut u (phase_distinct F j hj o u h))
          (stepRecord F H (j,o,coreWord u (phase_distinct F j hj o u h)) hs (clock n)) ∧
      ∀ s' delta,stepRecord F H (j,o,coreWord u (phase_distinct F j hj o u h)) hs (clock n)=
        some (s',delta) → canonicalCut v hv-canonicalCut u (phase_distinct F j hj o u h)=delta := by
  let hd:=phase_distinct F j hj o u h
  let c:=canonicalCut u hd
  let s : State:=(j,o,coreWord u hd)
  have hs : s∈phasedDictionary p H :=
    (mem_phasedDictionary p H j o _).mpr ⟨hj,by rwa [coreWord_length],coreWord_bounded _ _⟩
  let w:=decodeState F H s hs
  have hwp : AtPhase F j o w:=decodeState_phase F H s hs
  have hrow : u.row=(w.shift c).row:=phase_core_reconstruction F j o u h hd
  have he:=transition_row n u v a b ht
  have hp:=phase_ext F ((j+1)%p) o (u.update (clock n)) v he
    (phase_update F j hj o u h (clock n))
  let hv:=phase_distinct F ((j+1)%p) (Nat.mod_lt _ F.positive) o v hp
  let hdw:=updated_distinct F j hj o w hwp (clock n)
  have he' : v.row=((w.update (clock n)).shift c).row :=
    he.symm.trans ((update_ext u (w.shift c) hrow (clock n)).trans
      (update_translation w c (clock n)))
  have hn : normalizeOutcome H ((j+1)%p) o v hv=
      translateOutcome c (stepRecord F H s hs (clock n)) := by
    calc
      _=normalizeOutcome H ((j+1)%p) o ((w.update (clock n)).shift c) hdw:=
        normalizeOutcome_ext H ((j+1)%p) o v ((w.update (clock n)).shift c) hv hdw he'
      _=translateOutcome c (normalizeOutcome H ((j+1)%p) o (w.update (clock n)) hdw):=
        normalizeOutcome_shift H ((j+1)%p) o (w.update (clock n)) hdw c
      _=translateOutcome c (stepRecord F H s hs (clock n)):=rfl
  refine ⟨hs,hv,hp,hn,?_⟩
  intro s' delta hstep
  have hn':=hn
  rw [hstep] at hn'
  change normalizeOutcome H ((j+1)%p) o v hv=some (s',delta+c) at hn'
  have hh:=(normalizeOutcome_some_iff H ((j+1)%p) o v hv s' (delta+c)).mp hn'
  have hd':=hh.2.2
  dsimp [c] at hd'
  omega

end PaperInterfaceDictionary

#print axioms PaperInterfaceDictionary.rightCut_shift
#print axioms PaperInterfaceDictionary.coreWord_shift
#print axioms PaperInterfaceDictionary.normalizeOutcome_shift
#print axioms PaperInterfaceDictionary.ordinary_machine_correspondence
