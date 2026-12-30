import P196.CarryPreimageTransducers.ParametricRoot.Histories

/-! Public bridges preserve each actual coefficient and each prescribed
high carry. Counted objects are exactly canonical-root TStep histories. -/

namespace P196.PaperParametricRoot

open PaperRepeated101100 PaperRootRun

theorem canonical_column_counted (b r phase : Nat) (hb : 2≤b) (hr : 1≤r)
    (x : Nat → Nat) (hx : 0<x 0)
    (h : CanonicalRootColumn b (2*r+4) (fun t => (rotatedSchedule r phase).getD t false) x) :
    ∃ a, a∈rotatedHistories b r phase ∧ a.1=x 0 ∧
      ∀ t, t≤2*r+4 → trajectory b (rotatedSchedule r phase) a.1 a.2 t=x t := by
  have hc : CanonicalRootColumn b (rotatedSchedule r phase).length
      (fun t => (rotatedSchedule r phase).getD t false) x := by
    simpa only [rotatedSchedule_length] using h
  obtain ⟨cs,hh,hvalue⟩ := canonical_column_has_history b hc
  refine ⟨(x 0,cs),(mem_rotatedHistories b r phase hb hr _).mpr ⟨hx,hh⟩,rfl,?_⟩
  intro t ht
  exact hvalue t (by rwa [rotatedSchedule_length])

theorem carry_path_counted (b r phase : Nat) (hb : 2≤b) (hr : 1≤r)
    (x : Nat → Nat) (cs : List Bool) (hlen : cs.length=2*r+4)
    (hx : 0<x 0) (hclose : x (2*r+4)=x 0)
    (hs : ∀ t, t<2*r+4 → CarryStep b ((rotatedSchedule r phase).getD t false)
      (x t) (cs.getD t false) (x (t+1))) :
    (x 0,cs)∈rotatedHistories b r phase ∧
      ∀ t, t≤2*r+4 → trajectory b (rotatedSchedule r phase) (x 0) cs t=x t := by
  obtain ⟨hh,hvalue⟩ := run_of_carry_path b (rotatedSchedule r phase) cs x
    (by rwa [rotatedSchedule_length]) (by
      intro t ht
      exact hs t (by rwa [rotatedSchedule_length] at ht))
  rw [rotatedSchedule_length,hclose] at hh
  refine ⟨(mem_rotatedHistories b r phase hb hr _).mpr ⟨hx,hh⟩,?_⟩
  intro t ht
  exact hvalue t (by rwa [rotatedSchedule_length])

theorem counted_canonical_column (b r phase : Nat) (hb : 2≤b) (hr : 1≤r)
    (a : Nat × List Bool) (ha : a∈rotatedHistories b r phase) :
    0<trajectory b (rotatedSchedule r phase) a.1 a.2 0 ∧
    CanonicalRootColumn b (2*r+4) (fun t => (rotatedSchedule r phase).getD t false)
      (trajectory b (rotatedSchedule r phase) a.1 a.2) ∧
    ∀ t, t<2*r+4 → CarryStep b ((rotatedSchedule r phase).getD t false)
      (trajectory b (rotatedSchedule r phase) a.1 a.2 t) (a.2.getD t false)
      (trajectory b (rotatedSchedule r phase) a.1 a.2 (t+1)) := by
  obtain ⟨hp,hh⟩ := (mem_rotatedHistories b r phase hb hr a).mp ha
  have hlen : 0<(rotatedSchedule r phase).length := by rw [rotatedSchedule_length]; omega
  refine ⟨by simpa only [trajectory_zero] using hp,?_,?_⟩
  · simpa only [rotatedSchedule_length] using run_canonical_column b hlen hh
  · intro t ht
    exact trajectory_steps hh t (by rwa [rotatedSchedule_length])

theorem canonical_column_exists_iff (b r phase : Nat) (hb : 2≤b) (hr : 1≤r) :
    (∃ x : Nat → Nat, 0<x 0 ∧
      CanonicalRootColumn b (2*r+4) (fun t => (rotatedSchedule r phase).getD t false) x) ↔
    Allowed (2^r) b := by
  constructor
  · rintro ⟨x,hx,h⟩
    obtain ⟨a,ha,_,_⟩ := canonical_column_counted b r phase hb hr x hx h
    exact (history_exists_iff b r phase hb hr).mp
      ⟨a,(mem_rotatedHistories b r phase hb hr a).mp ha⟩
  · intro ha
    obtain ⟨a,hh⟩ := (history_exists_iff b r phase hb hr).mpr ha
    have h := counted_canonical_column b r phase hb hr a
      ((mem_rotatedHistories b r phase hb hr a).mpr hh)
    exact ⟨trajectory b (rotatedSchedule r phase) a.1 a.2,h.1,h.2.1⟩

theorem canonical_all_coefficients_positive (b r phase : Nat) (hb : 2≤b) (hr : 1≤r)
    (x : Nat → Nat) (hx : 0<x 0)
    (h : CanonicalRootColumn b (2*r+4) (fun t => (rotatedSchedule r phase).getD t false) x)
    (t : Nat) (ht : t≤2*r+4) : 0<x t := by
  obtain ⟨a,ha,_,hvalue⟩ := canonical_column_counted b r phase hb hr x hx h
  have hh := (mem_rotatedHistories b r phase hb hr a).mp ha
  rw [← hvalue t ht]
  exact trajectory_positive hb hh.2 hh.1 t (by rwa [rotatedSchedule_length])

theorem parametric_root_exists_iff (b r phase : Nat) (hb : 2≤b) (hr : 1≤r) :
    (∃ x : Nat → Nat, 0<x 0 ∧
      CanonicalRootColumn b (2*r+4) (fun t => (rotatedSchedule r phase).getD t false) x) ↔
      (if r=1 then 4≤b ∧ b≤6 else 2^(r+1)≤b ∧ b+3≤2^(r+2)) :=
  (canonical_column_exists_iff b r phase hb hr).trans (allowed_powers r b hr)

theorem parametric_root_count (b r phase : Nat) (hb : 2≤b) (hr : 1≤r) :
    (rotatedHistories b r phase).Nodup ∧
      (∀ h, h∈rotatedHistories b r phase ↔ ClosedHistory b (rotatedSchedule r phase) h) ∧
      (rotatedHistories b r phase).length=
        if (if r=1 then 4≤b ∧ b≤6 else 2^(r+1)≤b ∧ b+3≤2^(r+2)) then 4 else 0 := by
  have hh := exact_rotated_history_count b r phase hb hr
  simpa only [allowed_powers r b hr] using hh

end P196.PaperParametricRoot
