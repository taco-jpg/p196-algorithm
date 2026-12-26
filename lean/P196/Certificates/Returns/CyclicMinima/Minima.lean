import P196.Boundaries.CyclicReserves.CyclicGuards

/-! REPORT_208 §4.2. The maximum prefix deficit at every cyclic phase is
the componentwise least cyclic bound. This reuses the existing reserve
theorem; feasibility of a translated prefix potential alone is not enough. -/

namespace PaperCyclicMinima

open Agent205.CyclicGuards

def rotated (a : Nat → Int) (P i : Nat) : Nat → Int :=
  fun k => a ((i+k)%P)

theorem partialSum_congr (a b : Nat → Int) (n : Nat)
    (h : ∀ i, i<n → a i=b i) : partialSum a n=partialSum b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [partialSum]
    rw [ih (fun i hi => h i (by omega)),h n (by omega)]

theorem rotated_mod (a : Nat → Int) (P i : Nat) :
    rotated a P (i%P)=rotated a P i := by
  funext k
  simp only [rotated,Nat.add_mod,Nat.mod_mod]

theorem shift_sum (a : Nat → Int) (P i k : Nat) :
    a (i%P)+partialSum (rotated a P (i+1)) k=
      partialSum (rotated a P i) (k+1) := by
  induction k with
  | zero => simp [partialSum,rotated]
  | succ k ih =>
    simp only [partialSum] at ih ⊢
    have he : rotated a P (i+1) k=rotated a P i (k+1) := by
      simp only [rotated,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    rw [he]
    omega

theorem rotated_total (a : Nat → Int) (P i : Nat) :
    partialSum (rotated a P i) P=partialSum a P := by
  induction i with
  | zero =>
    apply partialSum_congr
    intro j hj
    simp only [rotated,Nat.zero_add,Nat.mod_eq_of_lt hj]
  | succ i ih =>
    have hh := shift_sum a P i P
    rw [partialSum,ih] at hh
    simp only [rotated,Nat.add_mod_right] at hh
    omega

def leastAt (a : Nat → Int) (P i : Nat) : Int :=
  reserve (rotated a P i) (fun _ => 2) (P-1)

theorem leastAt_iff (a : Nat → Int) (P i : Nat) (hP : 0<P) (x : Int) :
    leastAt a P i≤x ↔ ∀ k, k<P → 2≤x+partialSum (rotated a P i) k :=
  initial_reserve_iff _ _ P hP x

theorem leastAt_ge_two (a : Nat → Int) (P i : Nat) (hP : 0<P) :
    2≤leastAt a P i := by
  have hh := (leastAt_iff a P i hP (leastAt a P i)).mp (Int.le_refl _) 0 hP
  simpa only [partialSum,Int.add_zero] using hh

theorem leastAt_mod (a : Nat → Int) (P i : Nat) :
    leastAt a P (i%P)=leastAt a P i := by
  simp only [leastAt,rotated_mod]

theorem leastAt_cyclic (a : Nat → Int) (P : Nat) (hP : 0<P)
    (ht : 0≤partialSum a P) (i : Nat) (hi : i<P) :
    leastAt a P ((i+1)%P)≤leastAt a P i+a i := by
  rw [leastAt_mod,leastAt_iff a P (i+1) hP]
  intro k hk
  have he := shift_sum a P i k
  rw [Nat.mod_eq_of_lt hi] at he
  by_cases hlast : k+1<P
  · have hh := (leastAt_iff a P i hP (leastAt a P i)).mp (Int.le_refl _) (k+1) hlast
    omega
  · have hkp : k+1=P := by omega
    rw [hkp,rotated_total] at he
    have hh := leastAt_ge_two a P i hP
    omega

theorem leastAt_feasible (a : Nat → Int) (P : Nat) (hP : 0<P)
    (ht : 0≤partialSum a P) :
    CyclicBounds a (fun _ => 2) P (leastAt a P) :=
  ⟨fun i _ => leastAt_ge_two a P i hP,leastAt_cyclic a P hP ht⟩

theorem cyclic_prefix_bound (a lo : Nat → Int) (P : Nat) (hP : 0<P)
    (h : CyclicBounds a (fun _ => 2) P lo) (i k : Nat) :
    lo ((i+k)%P)≤lo (i%P)+partialSum (rotated a P i) k := by
  induction k with
  | zero => simp [partialSum]
  | succ k ih =>
    have hs := h.2 ((i+k)%P) (Nat.mod_lt _ hP)
    have he : (((i+k)%P)+1)%P=(i+(k+1))%P := by
      rw [Nat.add_mod ((i+k)%P) 1 P,Nat.mod_mod,← Nat.add_mod]
      rw [Nat.add_assoc]
    rw [he] at hs
    simp only [partialSum,rotated]
    omega

theorem leastAt_minimal (a lo : Nat → Int) (P : Nat) (hP : 0<P)
    (h : CyclicBounds a (fun _ => 2) P lo) (i : Nat) (hi : i<P) :
    leastAt a P i≤lo i := by
  rw [leastAt_iff a P i hP]
  intro k _
  have hp := cyclic_prefix_bound a lo P hP h i k
  rw [Nat.mod_eq_of_lt hi] at hp
  have hb := h.1 ((i+k)%P) (Nat.mod_lt _ hP)
  dsimp only at hb
  omega

theorem least_cyclic_bounds (a : Nat → Int) (P : Nat) (hP : 0<P)
    (ht : 0≤partialSum a P) :
    CyclicBounds a (fun _ => 2) P (leastAt a P) ∧
      ∀ lo, CyclicBounds a (fun _ => 2) P lo → ∀ i, i<P → leastAt a P i≤lo i :=
  ⟨leastAt_feasible a P hP ht,fun lo h => leastAt_minimal a lo P hP h⟩

theorem rotated_prefix_floor (a : Nat → Int) (P : Nat) (hP : 0<P)
    (ha : ∀ i, i<P → -2≤a i) (i k : Nat) :
    -2*(k:Int)≤partialSum (rotated a P i) k := by
  induction k with
  | zero => simp [partialSum]
  | succ k ih =>
    have hh := ha ((i+k)%P) (Nat.mod_lt _ hP)
    simp only [partialSum,rotated]
    omega

theorem leastAt_ceiling (a : Nat → Int) (P : Nat) (hP : 0<P)
    (ha : ∀ i, i<P → -2≤a i) (i : Nat) :
    leastAt a P i≤2*(P:Int) := by
  rw [leastAt_iff a P i hP]
  intro k hk
  have hh := rotated_prefix_floor a P hP ha i k
  omega

end PaperCyclicMinima
