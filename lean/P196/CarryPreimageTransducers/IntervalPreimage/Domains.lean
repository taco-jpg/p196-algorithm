import P196.CarryPreimageTransducers.IntervalPreimage.Preimage

/-! Arbitrary temporal words and exact backward suffix feasibility.
The witnesses contain all integer coefficients and all binary carries.
The terminal coefficient is legal; temporal closure is not imposed. -/

namespace P196.PaperIntervalPreimage

def domain (b : Int) (F : Nat → Frame) : Nat → Nat → List Interval
  | _, 0 => [legalRange b]
  | t, n + 1 => preimage b (F t) (domain b F (t + 1) n)

def Feasible (b : Int) (F : Nat → Frame) : Nat → Nat → Int → Prop
  | _, 0, x => (legalRange b).Contains x
  | t, n + 1, x => ∃ c y, Transition b (F t) x c y ∧ Feasible b F (t + 1) n y

def Trajectory (b : Int) (F : Nat → Frame) (t n : Nat)
    (X : Nat → Int) (C : Nat → Bool) : Prop :=
  (∀ j, j ≤ n → (legalRange b).Contains (X j)) ∧
    ∀ j, j < n → Transition b (F (t + j)) (X j) (C j) (X (j + 1))

theorem domain_exact (b : Int) (F : Nat → Frame) (hb : 2 ≤ b) (t n : Nat)
    (hv : ∀ j, j < n → (F (t + j)).Valid b) (x : Int) :
    Contains (domain b F t n) x ↔ Feasible b F t n x := by
  induction n generalizing t x with
  | zero => simp only [domain, Feasible, contains_cons, contains_nil, or_false]
  | succ n ih =>
    have h0 : (F t).Valid b := by simpa only [Nat.add_zero] using hv 0 (by omega)
    have hs : ∀ j, j < n → (F (t + 1 + j)).Valid b := by
      intro j hj
      simpa only [Nat.add_assoc, Nat.add_comm 1 j] using hv (j + 1) (by omega)
    simp only [domain, preimage_exact b (F t) hb h0, Feasible, ih (t + 1) hs]

theorem feasible_iff_trajectory (b : Int) (F : Nat → Frame) (t n : Nat) (x : Int) :
    Feasible b F t n x ↔ ∃ X C, X 0 = x ∧ Trajectory b F t n X C := by
  induction n generalizing t x with
  | zero =>
    constructor
    · intro hx
      refine ⟨fun _ => x, fun _ => false, rfl, ?_, ?_⟩
      · intro j hj
        exact hx
      · intro j hj
        omega
    · rintro ⟨X, C, hX, hbound, _⟩
      simpa only [hX] using hbound 0 (Nat.le_refl 0)
  | succ n ih =>
    constructor
    · rintro ⟨c, y, ht, hs⟩
      obtain ⟨Y, D, hY, hb, hd⟩ := (ih (t + 1) y).mp hs
      let X : Nat → Int | 0 => x | j + 1 => Y j
      let C : Nat → Bool | 0 => c | j + 1 => D j
      refine ⟨X, C, rfl, ?_, ?_⟩
      · intro j hj
        cases j with
        | zero => exact ht.1
        | succ j => exact hb j (by omega)
      · intro j hj
        cases j with
        | zero => simpa only [Nat.add_zero, X, C, hY] using ht
        | succ j =>
          simpa only [X, C, Nat.add_assoc, Nat.add_comm 1 j] using hd j (by omega)
    · rintro ⟨X, C, hX, hb, hd⟩
      refine ⟨C 0, X 1, ?_, (ih (t + 1) (X 1)).mpr ?_⟩
      · simpa only [Nat.add_zero, hX] using hd 0 (by omega)
      · refine ⟨fun j => X (j + 1), fun j => C (j + 1), rfl, ?_, ?_⟩
        · intro j hj
          exact hb (j + 1) (by omega)
        · intro j hj
          simpa only [Nat.add_assoc, Nat.add_comm 1 j] using hd (j + 1) (by omega)

theorem domain_trajectory_iff (b : Int) (F : Nat → Frame) (hb : 2 ≤ b) (t n : Nat)
    (hv : ∀ j, j < n → (F (t + j)).Valid b) (x : Int) :
    Contains (domain b F t n) x ↔ ∃ X C, X 0 = x ∧ Trajectory b F t n X C := by
  rw [domain_exact b F hb t n hv, feasible_iff_trajectory]

theorem domain_valid (b : Int) (F : Nat → Frame) (hb : 2 ≤ b) (t n : Nat) :
    Valid (domain b F t n) := by
  cases n with
  | zero =>
    intro I hI
    have he : I = legalRange b := List.mem_singleton.mp hI
    rw [he]
    dsimp only [legalRange, Interval.Valid]
    omega
  | succ n => exact preimage_valid _ _ _

theorem domain_separated (b : Int) (F : Nat → Frame) (t n : Nat) :
    Separated (domain b F t n) := by
  cases n with
  | zero => simp [domain, Separated]
  | succ n => exact preimage_separated _ _ _

theorem domain_empty_iff (b : Int) (F : Nat → Frame) (hb : 2 ≤ b) (t n : Nat)
    (hv : ∀ j, j < n → (F (t + j)).Valid b) :
    domain b F t n = [] ↔ ¬∃ X C, Trajectory b F t n X C := by
  rw [valid_empty_iff _ (domain_valid b F hb t n)]
  constructor
  · intro h ⟨X, C, ht⟩
    exact h ⟨X 0, (domain_trajectory_iff b F hb t n hv (X 0)).mpr ⟨X, C, rfl, ht⟩⟩
  · intro h ⟨x, hx⟩
    obtain ⟨X, C, _, ht⟩ := (domain_trajectory_iff b F hb t n hv x).mp hx
    exact h ⟨X, C, ht⟩

def suffixDomain (b : Int) (F : Nat → Frame) (p t : Nat) : List Interval :=
  domain b F t (p - t)

theorem terminal_domain (b : Int) (F : Nat → Frame) (p : Nat) :
    suffixDomain b F p p = [legalRange b] := by simp [suffixDomain, domain]

theorem suffix_recurrence (b : Int) (F : Nat → Frame) (p t : Nat) (ht : t < p) :
    suffixDomain b F p t = preimage b (F t) (suffixDomain b F p (t + 1)) := by
  have he : p - t = (p - (t + 1)) + 1 := by omega
  unfold suffixDomain
  rw [he, domain]

/-- Every suffix of every supplied clock/cut sequence has exactly the
computed domain, with its complete binary-carry trajectory as witness. -/
theorem suffix_domain_exact (b : Int) (F : Nat → Frame) (hb : 2 ≤ b) (p t : Nat)
    (ht : t ≤ p) (hv : ∀ j, j < p → (F j).Valid b) (x : Int) :
    Contains (suffixDomain b F p t) x ↔
      ∃ X C, X 0 = x ∧ Trajectory b F t (p - t) X C := by
  apply domain_trajectory_iff b F hb t (p - t)
  intro j hj
  exact hv (t + j) (by omega)

theorem full_domain_empty_iff (b : Int) (F : Nat → Frame) (hb : 2 ≤ b) (p : Nat)
    (hv : ∀ j, j < p → (F j).Valid b) :
    suffixDomain b F p 0 = [] ↔ ¬∃ X C, Trajectory b F 0 p X C := by
  simpa only [suffixDomain, Nat.sub_zero, Nat.zero_add] using
    domain_empty_iff b F hb 0 p (by simpa only [Nat.zero_add] using hv)

theorem empty_excludes_closed (b : Int) (F : Nat → Frame) (hb : 2 ≤ b) (p : Nat)
    (hv : ∀ j, j < p → (F j).Valid b) (he : suffixDomain b F p 0 = []) :
    ¬∃ X C, Trajectory b F 0 p X C ∧ X p = X 0 := by
  rintro ⟨X, C, ht, _⟩
  exact (full_domain_empty_iff b F hb p hv).mp he ⟨X, C, ht⟩

end P196.PaperIntervalPreimage
