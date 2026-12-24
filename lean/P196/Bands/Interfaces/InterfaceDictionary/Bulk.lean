import P196.Bands.Interfaces.InterfaceDictionary.Machine

/-! The source's complementary six- and two-phase cycles, and the actual
positive-return exclusion for every odd starting tail symbol. -/

namespace PaperInterfaceDictionary

open Agent109 PaperIsolatedInterfaces PaperInterfaceSymmetry PaperInterfaceGrowth

def sixCycle : List Nat := [2,4,8,16,14,10]
def twoCycle : List Nat := [6,12]

theorem displayed_phase_cycles :
    sixCycle.map phase=[4,8,16,14,10,2] ∧ twoCycle.map phase=[12,6] ∧
      sixCycle.Nodup ∧ twoCycle.Nodup := by decide +kernel

theorem phase_complement (c : Nat) (hc : c≤18) (hn : c≠9) :
    phase (18-c)=18-phase c := by
  have ht : ∀ k : Fin 19,k.val≠9 → phase (18-k.val)=18-phase k.val := by decide +kernel
  exact ht ⟨c,by omega⟩ hn

theorem complementary_phase_entry (c : Nat) (hl : 0<c) (hh : c<18) (hn : c≠9) :
    (phase c∈sixCycle ∨ phase c∈twoCycle) ∧ phase (18-c)=18-phase c := by
  have ht : ∀ k : Fin 19,0<k.val → k.val<18 → k.val≠9 →
    phase k.val∈sixCycle ∨ phase k.val∈twoCycle := by decide +kernel
  exact ⟨ht ⟨c,by omega⟩ hl hh hn,phase_complement c (by omega) hn⟩

def complementarySchedule (p : Nat) (hp : 0<p) (A : Nat → Nat)
    (hA : ∀ j,j<p → 0<A j ∧ A j<18 ∧ A j≠9)
    (hs : ∀ j,j<p → phase (A j)=A ((j+1)%p)) : Phases p where
  positive:=hp
  A:=A
  B:=fun j=>18-A j
  legalA:=fun j hj=>⟨by have h:=hA j hj; omega,(hA j hj).2.2⟩
  legalB:=by
    intro j hj
    have h:=hA j hj
    exact ⟨by omega,by omega⟩
  distinct:=by
    intro j hj
    have h:=hA j hj
    omega
  nextA:=hs
  nextB:=by
    intro j hj
    have h:=hA j hj
    rw [phase_complement (A j) (by omega) h.2.2,hs j hj]

def sixPhaseValue (j : Nat) : Nat := sixCycle.getD (j%6) 0
def twoPhaseValue (j : Nat) : Nat := twoCycle.getD (j%2) 0

def sixPhases : Phases 6 := complementarySchedule 6 (by decide) sixPhaseValue
  (fun j hj=>(show ∀ k : Fin 6,0<sixPhaseValue k.val ∧ sixPhaseValue k.val<18 ∧
    sixPhaseValue k.val≠9 from by decide +kernel) ⟨j,hj⟩)
  (fun j hj=>(show ∀ k : Fin 6,phase (sixPhaseValue k.val)=sixPhaseValue ((k.val+1)%6)
    from by decide +kernel) ⟨j,hj⟩)

def twoPhases : Phases 2 := complementarySchedule 2 (by decide) twoPhaseValue
  (fun j hj=>(show ∀ k : Fin 2,0<twoPhaseValue k.val ∧ twoPhaseValue k.val<18 ∧
    twoPhaseValue k.val≠9 from by decide +kernel) ⟨j,hj⟩)
  (fun j hj=>(show ∀ k : Fin 2,phase (twoPhaseValue k.val)=twoPhaseValue ((k.val+1)%2)
    from by decide +kernel) ⟨j,hj⟩)

def phaseOrbit : Nat → Nat → Nat
  | c,0=>c
  | c,n+1=>phaseOrbit (phase c) n

theorem phaseOrbit_succ (c n : Nat) : phaseOrbit c (n+1)=phase (phaseOrbit c n) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => exact ih (phase c)

theorem phase_even (c : Nat) : phase c%2=0 := by simp [phase,Nat.mul_mod]

theorem positive_phase_even (c n : Nat) (hn : 0<n) : phaseOrbit c n%2=0 := by
  obtain ⟨t,rfl⟩ : ∃ t,n=t+1:=⟨n-1,by omega⟩
  rw [phaseOrbit_succ]
  exact phase_even _

theorem run_tail_phases (ds : List Bool) (u : Profile) :
    (run ds u).low=phaseOrbit u.low ds.length ∧
      (run ds u).high=phaseOrbit u.high ds.length := by
  induction ds generalizing u with
  | nil => exact ⟨rfl,rfl⟩
  | cons d ds ih => exact ih (u.update d)

theorem positive_profile_return_even (ds : List Bool) (hds : 0<ds.length)
    (u : Profile) (v : Int) (hr : (run ds u).row=shiftRow v u.row) :
    u.low%2=0 ∧ u.high%2=0 := by
  have ht:=row_equal_tails (run ds u) (u.shift v) hr
  have hp:=run_tail_phases ds u
  have hl:=positive_phase_even u.low ds.length hds
  have hh:=positive_phase_even u.high ds.length hds
  change (run ds u).low=u.low ∧ (run ds u).high=u.high at ht
  rw [←hp.1,ht.1] at hl
  rw [←hp.2,ht.2] at hh
  exact ⟨hl,hh⟩

theorem odd_tail_excludes_return (ds : List Bool) (hds : 0<ds.length) (u : Profile)
    (hodd : u.low%2=1 ∨ u.high%2=1) : ¬∃v,(run ds u).row=shiftRow v u.row := by
  rintro ⟨v,hv⟩
  have hh:=positive_profile_return_even ds hds u v hv
  omega

theorem ordinary_positive_return_even (n m : Nat) (hm : 0<m) (u : Profile)
    (hd : u.low≠u.high) (p q : Int) (h : Returning n m u hd p q) :
    u.low%2=0 ∧ u.high%2=0 :=
  positive_profile_return_even (itinerary n m) (by rwa [itinerary_length]) u (q-p)
    (returning_velocity n m u hd p q h)

end PaperInterfaceDictionary

#print axioms PaperInterfaceDictionary.displayed_phase_cycles
#print axioms PaperInterfaceDictionary.phase_complement
#print axioms PaperInterfaceDictionary.complementary_phase_entry
#print axioms PaperInterfaceDictionary.sixPhases
#print axioms PaperInterfaceDictionary.twoPhases
#print axioms PaperInterfaceDictionary.run_tail_phases
#print axioms PaperInterfaceDictionary.positive_profile_return_even
#print axioms PaperInterfaceDictionary.odd_tail_excludes_return
#print axioms PaperInterfaceDictionary.ordinary_positive_return_even
