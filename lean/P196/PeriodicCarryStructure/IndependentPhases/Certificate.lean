import P196.PeriodicCarryStructure.IndependentPhases.Local

/-! The source's finite cyclic checker with both phase updates, exact trims,
local safety, and original lower-bound inequalities. The first ordinary
realization is an explicit hypothesis, never inferred from these checks. -/

namespace PaperIndependentPhases

open Agent109

structure Row where
  state : State
  trim : Trim
  ell : Nat
  eta : Nat
  deriving Repr, Inhabited

structure Certificate where
  rows : List Row
  deriving Repr

def Certificate.period (C : Certificate) : Nat := C.rows.length
def Certificate.row (C : Certificate) (i : Nat) : Row := C.rows[i]?.getD default
def Certificate.next (C : Certificate) (i : Nat) : Nat := (i+1)%C.period

def Certificate.local (C : Certificate) (i : Nat) : Prop :=
  LocalOK (C.row i).state (C.row (C.next i)).state (C.row i).trim
    (C.row i).ell (C.row i).eta (C.row (C.next i)).ell (C.row (C.next i)).eta

instance (C : Certificate) (i : Nat) : Decidable (C.local i) := by
  unfold Certificate.local
  infer_instance

def Certificate.Valid (C : Certificate) : Prop :=
  0<C.period ∧ ∀ i,i<C.period → C.local i

def Certificate.check (C : Certificate) : Bool :=
  decide (0<C.period) && (List.range C.period).all (fun i=>decide (C.local i))

theorem Certificate.check_iff (C : Certificate) : C.check=true ↔ C.Valid := by
  simp only [Certificate.check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range,Certificate.Valid]

theorem Certificate.representations (C : Certificate) (hc : C.Valid)
    (n G H : Nat) (hG : (C.row 0).ell≤G) (hH : (C.row 0).eta≤H)
    (hn : pairWord n=(C.row 0).state.word G H) :
    ∀ t,∃ G' H',(C.row (t%C.period)).ell≤G' ∧ (C.row (t%C.period)).eta≤H' ∧
      pairWord (Lychrel196.orbit n t)=(C.row (t%C.period)).state.word G' H' := by
  intro t
  induction t with
  | zero => exact ⟨G,H,by simpa,by simpa,by simpa using hn⟩
  | succ t ih =>
    obtain ⟨G',H',hG',hH',hrep⟩:=ih
    let i:=t%C.period
    have hi : i<C.period := Nat.mod_lt _ hc.1
    have hnxt : C.next i<C.period := Nat.mod_lt _ hc.1
    have hlocal:=hc.2 i hi
    have hafter:=hc.2 (C.next i) hnxt
    have hg:=local_guard_propagation (C.row i).state (C.row (C.next i)).state
      (C.row i).trim (C.row i).ell (C.row i).eta
      (C.row (C.next i)).ell (C.row (C.next i)).eta G' H' hlocal hG' hH'
    obtain ⟨hv,hl,_,hloG,hloH,_,_⟩:=hlocal
    have haG : 2≤(C.row (C.next i)).ell := hafter.2.2.2.1
    have haH : 2≤(C.row (C.next i)).eta := hafter.2.2.2.2.1
    have hstep:=Link.ordinary_step (C.row i).state (C.row (C.next i)).state
      (C.row i).trim hl hv G' H'
      (nextG (C.row i).state (C.row i).trim G') (nextH (C.row i).state (C.row i).trim H')
      (Lychrel196.orbit n t) (Nat.le_trans hloG hG') (Nat.le_trans hloH hH')
      (Nat.le_trans haG hg.1) (Nat.le_trans haH hg.2) rfl rfl hrep
    have he : (t+1)%C.period=C.next i := by
      dsimp only [Certificate.next,i]
      rw [Nat.add_mod t 1 C.period,Nat.add_mod (t%C.period) 1 C.period,Nat.mod_mod]
    rw [he]
    exact ⟨_,_,hg.1,hg.2,hstep⟩

theorem Certificate.sound (C : Certificate) (hc : C.check=true)
    (n G H : Nat) (hG : (C.row 0).ell≤G) (hH : (C.row 0).eta≤H)
    (hn : pairWord n=(C.row 0).state.word G H) :
    ∀ t,¬Lychrel196.Palindrome (Lychrel196.orbit (Lychrel196.step n) t) := by
  have hv:=C.check_iff.mp hc
  intro t hp
  obtain ⟨G',H',hg,hh,hrep⟩:=C.representations hv n G H hG hH hn t
  have hj : t%C.period<C.period := Nat.mod_lt _ hv.1
  obtain ⟨hs,_,hsafe,hloG,hloH,_,_⟩:=hv.2 _ hj
  apply hsafe
  apply ((C.row (t%C.period)).state.ordinary_palindrome hs G' H'
    (Lychrel196.orbit n t) (Nat.le_trans hloG hg) (Nat.le_trans hloH hh) hrep).mp
  simpa only [Lychrel196.orbit_from_step,Lychrel196.orbit] using hp

end PaperIndependentPhases

#print axioms PaperIndependentPhases.Certificate.check_iff
#print axioms PaperIndependentPhases.Certificate.representations
#print axioms PaperIndependentPhases.Certificate.sound
