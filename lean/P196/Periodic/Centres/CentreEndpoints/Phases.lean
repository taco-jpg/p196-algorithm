import Std

/-! The complete central-digit dynamics in REPORT_219 section5.
These arithmetic phases are connected to actual normalized words in the
transition modules; no phase recurrence is assumed there. -/

namespace PaperCentreEndpoints

def middleCarry (d : Nat) : Nat := 2*d/10
def digitNext (d : Nat) : Nat := 2*d-9*middleCarry d

def digitIter (d : Nat) : Nat→Nat
  | 0 => d
  | t+1 => digitNext (digitIter d t)

def digitPeriod (d : Nat) : Nat :=
  if d=0 ∨ d=9 then 1 else if d=3 ∨ d=6 then 2 else 6

def SixPhase (d : Nat) : Prop := d∈[1,2,4,8,7,5]
instance (d : Nat) : Decidable (SixPhase d) := by unfold SixPhase; infer_instance

theorem digit_bounds (d : Nat) (hd : d≤9) :
    middleCarry d≤1 ∧ digitNext d≤9 := by
  simp only [digitNext,middleCarry]
  omega

theorem central_reset (d c : Nat) :
    (hd : d≤9) →
    (hc : c≤1) →
    ((2*d+c)/10=middleCarry d) := fun _hd hc => by
  unfold middleCarry
  omega

theorem central_steady (d : Nat) (hd : d≤9) :
    (2*d+middleCarry d)%10=digitNext d := by
  simp only [digitNext,middleCarry]
  omega

theorem central_first_iff (d c : Nat) (hd : d≤9) (hc : c≤1) :
    (2*d+c)%10=digitNext d ↔ c=middleCarry d := by
  simp only [digitNext,middleCarry]
  omega

theorem digit_phase_table :
    digitNext 0=0 ∧ digitNext 9=9 ∧
    [digitNext 3,digitNext 6]=[6,3] ∧
    [digitNext 1,digitNext 2,digitNext 4,digitNext 8,digitNext 7,digitNext 5]=[2,4,8,7,5,1] := by
  decide

theorem digitIter_add (d s t : Nat) : digitIter d (s+t)=digitIter (digitIter d s) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change digitNext (digitIter d (s+t))=digitNext (digitIter (digitIter d s) t)
    rw [ih]

theorem digitIter_bounded (d t : Nat) (hd : d≤9) : digitIter d t≤9 := by
  induction t with
  | zero => exact hd
  | succ t ih => exact (digit_bounds _ ih).2

theorem six_steps (d : Nat) (hd : d≤9) : digitIter d 6=d := by
  have h : ∀ a : Fin 10,digitIter a.val 6=a.val := by decide
  exact h ⟨d,by omega⟩

theorem digitIter_mod_six (d t : Nat) (hd : d≤9) : digitIter d t=digitIter d (t%6) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases ht : t<6
    · rw [Nat.mod_eq_of_lt ht]
    · have he : t=6+(t-6) := by omega
      rw [he,digitIter_add,six_steps d hd]
      have hh:=ih (t-6) (by omega)
      simpa only [show (6+(t-6))%6=(t-6)%6 by omega] using hh

theorem closed_phase_table : ∀ d : Fin 10,∀ r : Fin 6,
    (digitIter d.val r.val=d.val ↔ r.val%digitPeriod d.val=0) := by
  decide

theorem digitPeriod_cases (d : Nat) : digitPeriod d=1 ∨ digitPeriod d=2 ∨ digitPeriod d=6 := by
  unfold digitPeriod
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

theorem digit_return_iff (d t : Nat) (hd : d≤9) :
    digitIter d t=d ↔ digitPeriod d∣t := by
  rw [digitIter_mod_six d t hd]
  have hh:=closed_phase_table ⟨d,by omega⟩ ⟨t%6,Nat.mod_lt _ (by decide)⟩
  change (digitIter d (t%6)=d ↔ (t%6)%digitPeriod d=0) at hh
  rw [hh,Nat.dvd_iff_mod_eq_zero]
  rcases digitPeriod_cases d with h|h|h <;> rw [h] <;> omega

theorem six_phase_period (d : Nat) (hd : SixPhase d) : digitPeriod d=6 := by
  have h : ∀ a : Fin 10,SixPhase a.val → digitPeriod a.val=6 := by decide
  have hb : d≤9 := by unfold SixPhase at hd; simp only [List.mem_cons,List.not_mem_nil,or_false] at hd; omega
  exact h ⟨d,by omega⟩ hd

theorem six_phase_return (d t : Nat) (hd : SixPhase d) (ht : digitIter d t=d) : 6∣t := by
  have hb : d≤9 := by unfold SixPhase at hd; simp only [List.mem_cons,List.not_mem_nil,or_false] at hd; omega
  have hh:=(digit_return_iff d t hb).mp ht
  rwa [six_phase_period d hd] at hh

theorem six_phase_unit (d x : Nat) (hd : SixPhase d) (hx : (x*d)%9=0) : 9∣x := by
  unfold SixPhase at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rw [Nat.dvd_iff_mod_eq_zero]
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

end PaperCentreEndpoints
