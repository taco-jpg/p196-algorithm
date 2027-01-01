import P196.Foundations.LychrelDigitSums

/-! A periodic full physical carry forcing cannot acquire a larger
    raw-coefficient temporal period by repeating the same forcing.
    This abstract theorem is independent of radix and of the true
    center; its hypotheses are the ordinary-column difference laws. -/
namespace Fusion196.PeriodicCarryForcing
set_option autoImplicit false
set_option warningAsError true

private theorem posMono (D : Nat → Int)
    (hs : ∀ t, D (t+1) = D t ∨ D (t+1) = 2 * D t)
    (t : Nat) (hp : 0 < D t) :
    ∀ n : Nat, D t ≤ D (t+n) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hd := hs (t+n)
    rw [Nat.add_succ]
    simp only [Nat.succ_eq_add_one]
    rcases hd with hd | hd <;> omega

private theorem notPositive (D : Nat → Int) (B : Nat)
    (hs : ∀ t, D (t+1) = D t ∨ D (t+1) = 2 * D t)
    (hf : ∀ t, ∃ u : Nat, t ≤ u ∧ D (u+1) = 2 * D u)
    (hb : ∀ t, D t ≤ (B : Int))
    (t : Nat) : ¬ 0 < D t := by
  intro hp
  have hg : ∀ n : Nat, ∃ s : Nat, t ≤ s ∧ D t + (n : Int) ≤ D s := by
    intro n
    induction n with
    | zero => exact ⟨t, by omega, by omega⟩
    | succ n ih =>
      obtain ⟨s, hts, hds⟩ := ih
      obtain ⟨u, hsu, hdu⟩ := hf s
      have hp' : 0 < D s := by omega
      have hm := posMono D hs s hp' (u-s)
      have hu : s + (u-s) = u := by omega
      rw [hu] at hm
      exact ⟨u+1, by omega, by omega⟩
  obtain ⟨s, _, hds⟩ := hg (B+1)
  have hbs := hb s
  omega

theorem bounded_doubling_zero (D : Nat → Int) (B : Nat)
    (hs : ∀ t, D (t+1) = D t ∨ D (t+1) = 2 * D t)
    (hf : ∀ t, ∃ u : Nat, t ≤ u ∧ D (u+1) = 2 * D u)
    (hb : ∀ t, -(B : Int) ≤ D t ∧ D t ≤ (B : Int)) :
    ∀ t, D t = 0 := by
  intro t
  have hp := notPositive D B hs hf (fun u => (hb u).2) t
  have hs' : ∀ u, (-D (u+1)) = -D u ∨ (-D (u+1)) = 2 * (-D u) := by
    intro u
    rcases hs u with h | h
    · left; omega
    · right; omega
  have hf' : ∀ u, ∃ v : Nat, u ≤ v ∧ (-D (v+1)) = 2 * (-D v) := by
    intro u
    obtain ⟨v, huv, hv⟩ := hf u
    exact ⟨v, huv, by omega⟩
  have hn := notPositive (fun u => -D u) B hs' hf'
    (fun u => by
      change -D u ≤ (B : Int)
      have h := (hb u).1
      omega) t
  omega

/-- Bounded difference stream with zero forcing: infinitely many
    flats double the difference at each fixed ordinary column, after
    the preceding column has been shown equal. -/
theorem triangular_difference_zero
    (D : Nat → Nat → Int) (g : Nat → Bool) (B : Nat)
    (hb : ∀ t i, -(B : Int) ≤ D t i ∧ D t i ≤ (B : Int))
    (hf : ∀ t, ∃ u : Nat, t ≤ u ∧ g u = false)
    (hs : ∀ t i, D (t+1) i =
      if g t then D t i + (if i = 0 then 0 else D t (i-1))
      else 2 * D t i) :
    ∀ i t, D t i = 0 := by
  intro i
  induction i with
  | zero =>
    apply bounded_doubling_zero (fun t => D t 0) B
    · intro t
      have h := hs t 0
      cases hg : g t
      · right; simpa [hg] using h
      · left; simpa [hg] using h
    · intro t
      obtain ⟨u, htu, hgu⟩ := hf t
      exact ⟨u, htu, by simpa [hgu] using hs u 0⟩
    · exact fun t => hb t 0
  | succ i ih =>
    apply bounded_doubling_zero (fun t => D t (i+1)) B
    · intro t
      have h := hs t (i+1)
      cases hg : g t
      · right; simpa [hg] using h
      · left; simpa [hg, ih t] using h
    · intro t
      obtain ⟨u, htu, hgu⟩ := hf t
      exact ⟨u, htu, by simpa [hgu] using hs u (i+1)⟩
    · exact fun t => hb t (i+1)

/-- If the full ordinary-column forcing and growth bits are periodic,
    the bounded raw coefficients have the same period (not a
    subharmonic multiple). This uses only infinitely many flats. -/
theorem periodic_coefficients_of_forcing
    (q b : Nat → Nat → Int) (g : Nat → Bool) (P B : Nat)
    (hq : ∀ t i, 0 ≤ q t i ∧ q t i ≤ (B : Int))
    (hg : ∀ t, g (t+P) = g t)
    (hc : ∀ t i, b (t+P) i = b t i)
    (hf : ∀ t, ∃ u : Nat, t ≤ u ∧ g u = false)
    (hs : ∀ t i, q (t+1) i =
      (if g t then q t i + (if i = 0 then 0 else q t (i-1))
        else 2 * q t i) + b t i) :
    ∀ t i, q (t+P) i = q t i := by
  let D := fun t i => q (t+P) i - q t i
  have hb : ∀ t i, -(B : Int) ≤ D t i ∧ D t i ≤ (B : Int) := by
    intro t i
    have h1 := hq (t+P) i
    have h0 := hq t i
    dsimp [D]
    omega
  have hd : ∀ t i, D (t+1) i =
      if g t then D t i + (if i=0 then 0 else D t (i-1))
      else 2 * D t i := by
    intro t i
    have h1 := hs (t+P) i
    have h0 := hs t i
    rw [hg t, hc t i] at h1
    have ht : t+1+P = t+P+1 := by omega
    dsimp [D]
    rw [ht]
    cases hgt : g t
    · simp [hgt] at h1 h0 ⊢
      omega
    · by_cases hi : i=0
      · subst i
        simp [hgt] at h1 h0 ⊢
        omega
      · simp [hgt,hi] at h1 h0 ⊢
        omega
  intro t i
  have hz := triangular_difference_zero D g B hb hf hd i t
  dsimp [D] at hz
  omega

#print axioms Fusion196.PeriodicCarryForcing.bounded_doubling_zero
#print axioms Fusion196.PeriodicCarryForcing.triangular_difference_zero
#print axioms Fusion196.PeriodicCarryForcing.periodic_coefficients_of_forcing
end Fusion196.PeriodicCarryForcing
