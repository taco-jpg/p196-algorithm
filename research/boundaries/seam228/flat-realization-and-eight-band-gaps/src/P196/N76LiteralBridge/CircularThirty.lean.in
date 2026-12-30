import Std

/-! A cyclic counting lemma for three comparisons per phase. -/
namespace N76LiteralBridge.FlatComplete
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000

def total (w : Nat → Nat) (s : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total w s n + w (s+n)

def four (w : Nat → Nat) (s : Nat) :=
  w s + w (s+1) + w (s+2) + w (s+3)

private theorem slide (w : Nat → Nat) (s n : Nat) :
    total w (s+1) n + w s = total w s n + w (s+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : s+1+n=s+(n+1) := by omega
    simp only [total, h]
    omega

private theorem periodic_total (w : Nat → Nat) (p : ∀ i, w (i+38) = w i) (s : Nat) :
    total w s 38 = total w 0 38 := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have h := slide w s 38
    rw [p, ih] at h
    omega

private theorem expand_four (w : Nat → Nat) (s n : Nat) :
    total (four w) s n = total w s n + total w (s+1) n +
      total w (s+2) n + total w (s+3) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total, ih]
    rw [four]
    rw [show s+1+n=s+n+1 by omega, show s+2+n=s+n+2 by omega, show s+3+n=s+n+3 by omega]
    omega

private theorem count_four (w : Nat → Nat) (p : ∀ i, w (i+38) = w i) (s : Nat) :
    total (four w) s 38 = 4 * total w 0 38 := by
  rw [expand_four, periodic_total w p s, periodic_total w p (s+1),
    periodic_total w p (s+2), periodic_total w p (s+3)]
  omega

private theorem lower (w : Nat → Nat) (h : ∀ i, 3 ≤ four w i)
    (s a n : Nat) :
    total (four w) s a + 3*n ≤ total (four w) s (a+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e := h (s+(a+n))
    rw [← Nat.add_assoc a n 1]
    simp only [total]
    omega

/-- A single weight two raises the required block sum from three to four
in all four blocks containing it. Otherwise the total is a multiple of three. -/
theorem circular_thirty (w : Nat → Nat) (p : ∀ i, w (i+38) = w i)
    (values : ∀ i, w i = 0 ∨ w i = 2 ∨ w i = 3)
    (cover : ∀ i, 3 ≤ four w i) : 30 ≤ total w 0 38 := by
  by_cases h : ∃ i, w i = 2
  · obtain ⟨i, hi⟩ := h
    let s := i+35
    have hs : w (s+3) = 2 := (p i).trans hi
    have boost : ∀ k, w k = 2 ∨ w (k+1) = 2 ∨ w (k+2) = 2 ∨ w (k+3) = 2 →
        4 ≤ four w k := by
      intro k hk
      have a := values k
      have b := values (k+1)
      have c := values (k+2)
      have d := values (k+3)
      have e := cover k
      unfold four at *
      omega
    have a := boost s (Or.inr (Or.inr (Or.inr hs)))
    have b := boost (s+1) (Or.inr (Or.inr (Or.inl hs)))
    have c := boost (s+2) (Or.inr (Or.inl hs))
    have d := boost (s+3) (Or.inl hs)
    have e : 16 ≤ total (four w) s 4 := by
      simp only [total, Nat.add_zero]
      omega
    have f := lower w cover s 4 34
    change total (four w) s 4 + 102 ≤ total (four w) s 38 at f
    rw [count_four w p s] at f
    omega
  · have mul : ∀ n, total w 0 n % 3 = 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        have hn : w n ≠ 2 := fun he => h ⟨n, he⟩
        have en := values n
        rw [total, Nat.zero_add]
        omega
    have e := lower w cover 0 0 38
    change 114 ≤ total (four w) 0 38 at e
    rw [count_four w p 0] at e
    have m := mul 38
    omega

#print axioms circular_thirty
end N76LiteralBridge.FlatComplete
