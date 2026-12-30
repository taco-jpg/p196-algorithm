import P196.Bands.MultiCounterJunction.Transducer

/-!
# Exact zero-partner reset

Formalizes `reports/automata/exterior-position/zero-partner-reset-and-no-carry-barrier.md` against the existing
`MultiCounterJunction.TStep`, rather than an assumed scalar recurrence.
The bound concerns every finite nonoverflow continuation and every radix;
no enumeration of root-reachable cuts is asserted.
-/
namespace P196.PaperZeroPartnerReset

open MultiCounterJunction

/-- The two prescribed physical carry columns force the coefficient to zero. -/
theorem zero_partner_reset {b x y z : Nat} (hb : 2 ≤ b)
    {s s' v v' : TState}
    (hfirst : TStep b 1 x y s s') (ha : s.a = 0) (hz : s.z = 0)
    (hsecond : TStep b 0 y z v v') (va : v.a = 1) (vh : v.h = 1) :
    y = b - 1 ∧ z = 0 := by
  obtain ⟨c, hc, hcarry, hy, hs⟩ := hfirst
  obtain ⟨d, hd, hcarry', hnext, hv⟩ := hsecond
  have hy' : y = x % b := by simpa [ha, hz] using hy
  have hylt : y < b := by rw [hy']; exact Nat.mod_lt _ (by omega)
  have hdiv : (y + d) / b = 1 := by simpa [vh] using hcarry'
  have hge : b ≤ y + d := by
    have h := ((Nat.div_eq_iff (show 0 < b by omega)).1 hdiv).1
    simpa using h
  have hyd : y + d = b := by omega
  have hyb : y + 1 = b := by omega
  have hn : z = 0 := by
    simpa [va, hyb, hyd] using hnext
  exact ⟨by omega, hn⟩

/-- Exact zero-overflow columns obey the sharp affine upper bound. -/
theorem nongrowth_bound {b x y : Nat} {s s' : TState}
    (hs : s.a ≤ 1) (h : TStep b 0 x y s s') : y ≤ 2 * x + 2 := by
  obtain ⟨c, hc, hcarry, hy, hout⟩ := h
  have hl := Nat.mod_le (x + s.a) b
  have hr := Nat.mod_le (x + c) b
  have hy' : y = (x + s.a) % b + (x + c) % b := by simpa using hy
  omega

/-- All q subsequent nonoverflow steps after a reset, with no temporal cap. -/
theorem reset_growth_bound (b q : Nat) (x : Nat → Nat) (s u : Nat → TState)
    (hzero : x 0 = 0)
    (hports : ∀ j, j < q → (s j).a ≤ 1)
    (hsteps : ∀ j, j < q → TStep b 0 (x j) (x (j + 1)) (s j) (u j)) :
    x q + 2 ≤ 2 ^ (q + 1) := by
  have h : ∀ j, j ≤ q → x j + 2 ≤ 2 ^ (j + 1) := by
    intro j
    induction j with
    | zero => intro _; simp [hzero]
    | succ j ih =>
      intro hj
      have hp := ih (by omega)
      have he := nongrowth_bound (hports j (by omega)) (hsteps j (by omega))
      rw [Nat.pow_succ]
      omega
  exact h q (by omega)

/-- A demanded carry one is impossible at or above the exponential threshold. -/
theorem no_carry_at_threshold {b q : Nat} (_hb : 2 ≤ b)
    (hthreshold : 2 ^ (q + 1) ≤ b)
    (x : Nat → Nat) (s u : Nat → TState)
    (hzero : x 0 = 0)
    (hports : ∀ j, j < q → (s j).a ≤ 1)
    (hsteps : ∀ j, j < q → TStep b 0 (x j) (x (j + 1)) (s j) (u j))
    (c : Nat) (hc : c ≤ 1) : (x q + c) / b ≠ 1 := by
  have h := reset_growth_bound b q x s u hzero hports hsteps
  have hlt : x q + c < b := by omega
  rw [Nat.div_eq_of_lt hlt]
  decide

/-- The q=0 barrier is independent of the radix and all earlier coefficients. -/
theorem reset_cannot_carry {b c : Nat} (hb : 2 ≤ b) (hc : c ≤ 1) :
    c / b = 0 := Nat.div_eq_of_lt (by omega)

end P196.PaperZeroPartnerReset
