import P196.BulkCarryArithmetic.MixedCarries.Basic

/-! Common divisors of actual adjacent bulk differences. -/

namespace PaperMixedCarries

open PaperBulkFixedPoints

def difference (q : Row) (i : Int) : Int := (q i : Int) - (q (i - 1) : Int)

def Common (d : Int) (q : Row) : Prop := ∀ i, d ∣ difference q i

theorem Step.difference_formula {g : Bool} {q v c h : Row}
    (s : Step g q v c h) (hu : UniformCarries c h) (i : Int) :
    difference v i = if g then difference q i + difference q (i - 1)
      else 2 * difference q i := by
  have he := s.uniform_output hu i
  have hp := s.uniform_output hu (i - 1)
  cases g <;> simp only [Bool.false_eq_true,if_false,if_true] at he hp ⊢
  all_goals unfold difference; omega

theorem Step.common_preserved {g : Bool} {q v c h : Row}
    (s : Step g q v c h) (hu : UniformCarries c h)
    (d : Int) (hd : Common d q) : Common d v := by
  intro i
  obtain ⟨a,ha⟩ := hd i
  obtain ⟨b,hb⟩ := hd (i - 1)
  cases g with
  | false =>
    refine ⟨2*a,?_⟩
    rw [s.difference_formula hu i]
    simp only [Bool.false_eq_true,if_false,ha]
    simp [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  | true =>
    refine ⟨a+b,?_⟩
    rw [s.difference_formula hu i]
    simp only [if_true,ha,hb,Int.mul_add]

theorem Step.common_doubles {q v c h : Row}
    (s : Step false q v c h) (hu : UniformCarries c h)
    (d : Int) (hd : Common d q) : Common (2*d) v := by
  intro i
  obtain ⟨a,ha⟩ := hd i
  refine ⟨a,?_⟩
  rw [s.difference_formula hu i]
  simp only [Bool.false_eq_true,if_false,ha,Int.mul_assoc]

def UniformTrajectory (m : Nat) (g : Nat → Bool) (q c h : Nat → Row) : Prop :=
  ∀ t, t < m → Step (g t) (q t) (q (t + 1)) (c t) (h t) ∧
    UniformCarries (c t) (h t)

theorem sequence_common (m : Nat) (g : Nat → Bool) (q c h : Nat → Row)
    (hs : UniformTrajectory m g q c h) (d : Int) (hd : Common d (q 0)) :
    Common d (q m) := by
  induction m with
  | zero => exact hd
  | succ m ih =>
    have hp := ih (fun t ht => hs t (by omega))
    obtain ⟨he,hu⟩ := hs m (by omega)
    exact he.common_preserved hu d hp

/-- A single genuine no-overflow phase multiplies every initial common
factor by two, regardless of the other overflow choices. -/
theorem sequence_amplifies (m : Nat) (g : Nat → Bool) (q c h : Nat → Row)
    (hs : UniformTrajectory m g q c h) (j : Nat) (hj : j < m)
    (hzero : g j = false) (d : Int) (hd : Common d (q 0)) :
    Common (2*d) (q m) := by
  have hprefix := sequence_common j g q c h (fun t ht => hs t (by omega)) d hd
  obtain ⟨he,hu⟩ := hs j hj
  rw [hzero] at he
  have hcut := he.common_doubles hu d hprefix
  have tail (n : Nat) : j + 1 + n ≤ m → Common (2*d) (q (j + 1 + n)) := by
    induction n with
    | zero => intro _; simpa using hcut
    | succ n ih =>
      intro hn
      have hp := ih (by omega)
      obtain ⟨se,su⟩ := hs (j + 1 + n) (by omega)
      have hv := se.common_preserved su (2*d) hp
      simpa only [Nat.add_assoc] using hv
  have heq : j + 1 + (m - (j + 1)) = m := by omega
  have ht := tail (m - (j + 1)) (by omega)
  simpa only [heq] using ht

/-- A return may rotate or reflect the spatial word. -/
def Returned (q v : Row) : Prop :=
  ∃ a : Int, (∀ i, v i = q (i + a)) ∨ (∀ i, v i = q (a - i))

theorem return_common {q v : Row} (hr : Returned q v) (d : Int)
    (hd : Common d v) : Common d q := by
  obtain ⟨a,hr | hr⟩ := hr
  · intro i
    obtain ⟨k,hk⟩ := hd (i - a)
    refine ⟨k,?_⟩
    have h0 := hr (i - a)
    have h1 := hr (i - a - 1)
    have e0 : i - a + a = i := by omega
    have e1 : i - a - 1 + a = i - 1 := by omega
    rw [e0] at h0
    rw [e1] at h1
    unfold difference at hk ⊢
    rw [h0,h1] at hk
    exact hk
  · intro i
    obtain ⟨k,hk⟩ := hd (a - i + 1)
    refine ⟨-k,?_⟩
    have h0 := hr (a - i + 1)
    have h1 := hr (a - i + 1 - 1)
    have e0 : a - (a - i + 1) = i - 1 := by omega
    have e1 : a - (a - i + 1 - 1) = i := by omega
    rw [e0] at h0
    rw [e1] at h1
    unfold difference at hk ⊢
    rw [h0,h1] at hk
    rw [Int.mul_neg]
    omega

theorem common_thirty_two_constant (q : Row) (hb : ∀ i, q i ≤ 18)
    (hd : Common 32 q) : ∀ i, q i = q 0 := by
  apply constant_of_next
  intro i
  obtain ⟨k,hk⟩ := hd (i + 1)
  have h0 := hb i
  have h1 := hb (i + 1)
  have ei : i + 1 - 1 = i := by omega
  unfold difference at hk
  rw [ei] at hk
  omega

end PaperMixedCarries
