import P196.ReturnGuardCertificates.SealFamilies.Data

/-! Exact finite phase tables imply ordinary returns and the complete
unbounded itinerary. No later phase recurrence is an input hypothesis. -/

namespace PaperSealFamilies

open Agent120.Neutral

def nextIndex {p : Nat} (hp : 0<p) (i : Fin p) : Fin p :=
  ⟨(i.val+1)%p,Nat.mod_lt _ hp⟩

def CycleEdges (b p : Nat) (hp : 0<p) (S : Fin p → Phase) : Prop :=
  ∀ i,EdgeOK b (S i) (S (nextIndex hp i)) (decide (i.val+1=p))

theorem cycle_prefix (b p : Nat) (hp : 0<p) (S : Fin p → Phase)
    (hl : ∀ i,Legal b (S i)) (he : CycleEdges b p hp S) (n t : Nat) (ht : t<p) :
    orbit b (val b (word (S ⟨0,hp⟩) n)) t=val b (word (S ⟨t,ht⟩) n) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [orbit,ih (by omega)]
      have hh:=edge_ordinary_step b (S ⟨t,by omega⟩) (S (nextIndex hp ⟨t,by omega⟩))
        (decide (t+1=p)) n (hl _) (he _)
      simpa [nextIndex,Nat.mod_eq_of_lt ht,show ¬t+1=p by omega] using hh

theorem cycle_return (b p : Nat) (hp : 0<p) (S : Fin p → Phase)
    (hl : ∀ i,Legal b (S i)) (he : CycleEdges b p hp S) (n : Nat) :
    orbit b (val b (word (S ⟨0,hp⟩) n)) p=val b (word (S ⟨0,hp⟩) (n+1)) := by
  have hh:=edge_ordinary_step b (S ⟨p-1,by omega⟩) (S (nextIndex hp ⟨p-1,by omega⟩))
    (decide (p-1+1=p)) n (hl _) (he _)
  have ht : p-1+1=p := by omega
  calc
    _=orbit b (val b (word (S ⟨0,hp⟩) n)) (p-1+1):=congrArg _ ht.symm
    _=step b (val b (word (S ⟨p-1,by omega⟩) n)):=by
      rw [orbit,cycle_prefix b p hp S hl he n (p-1) (by omega)]
    _=val b (word (S ⟨0,hp⟩) (n+1)):=by simpa [nextIndex,ht] using hh

theorem cycle_rounds (b p : Nat) (hp : 0<p) (S : Fin p → Phase)
    (hl : ∀ i,Legal b (S i)) (he : CycleEdges b p hp S) (n q : Nat) :
    orbit b (val b (word (S ⟨0,hp⟩) n)) (q*p)=val b (word (S ⟨0,hp⟩) (n+q)) := by
  induction q with
  | zero => simp [orbit]
  | succ q ih =>
      rw [Nat.succ_mul,orbit_add,ih,cycle_return b p hp S hl he]
      simp [Nat.add_assoc]

theorem cycle_exact_orbit (b p : Nat) (hp : 0<p) (S : Fin p → Phase)
    (hl : ∀ i,Legal b (S i)) (he : CycleEdges b p hp S) (n t : Nat) :
    orbit b (val b (word (S ⟨0,hp⟩) n)) t=
      val b (word (S ⟨t%p,Nat.mod_lt _ hp⟩) (n+t/p)) := by
  have ht:=Nat.div_add_mod t p
  have hh:=cycle_prefix b p hp S hl he (n+t/p) (t%p) (Nat.mod_lt _ hp)
  rw [←cycle_rounds b p hp S hl he n (t/p),←orbit_add] at hh
  simpa only [Nat.mul_comm (t/p) p,ht] using hh

theorem cycle_lychrel (b p : Nat) (hp : 0<p) (S : Fin p → Phase)
    (hl : ∀ i,Legal b (S i)) (he : CycleEdges b p hp S)
    (hw : ∀ i,∃ k,k<(S i).L.length ∧ (S i).L[k]?≠(S i).R.reverse[k]?) (n : Nat) :
    Lychrel b (val b (word (S ⟨0,hp⟩) n)) := by
  intro t
  rw [cycle_exact_orbit b p hp S hl he n t]
  obtain ⟨k,hk,hn⟩:=hw ⟨t%p,Nat.mod_lt _ hp⟩
  exact word_nonpal b _ _ k (hl _) hk hn

theorem every_phase_lychrel (b p : Nat) (hp : 0<p) (S : Fin p → Phase)
    (hl : ∀ i,Legal b (S i)) (he : CycleEdges b p hp S)
    (hw : ∀ i,∃ k,k<(S i).L.length ∧ (S i).L[k]?≠(S i).R.reverse[k]?)
    (n : Nat) (i : Fin p) : Lychrel b (val b (word (S i) n)) := by
  intro t
  have hh:=cycle_lychrel b p hp S hl he hw n (i.val+t)
  rw [orbit_add,cycle_prefix b p hp S hl he n i.val i.isLt] at hh
  exact hh

end PaperSealFamilies
