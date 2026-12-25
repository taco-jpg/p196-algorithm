import P196.Foundations.LychrelDigitSums

namespace P196.Actual196NongrowthAdjacency.OuterSevenFourNineFifthPredecessorArithmetic

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem growing_zero_profile_gap
    (x y b z w : Nat) (hx : x ≤ 18) (hb : b ≤ 1)
    (hz : z = x % 10 + (x + b) / 10)
    (hw : w = (y + x / 10) % 10 + (x + b) % 10)
    (hzsmall : z ≤ 9) :
    z ≤ w + 1 ∧ w ≤ z + 10 := by
  have hfirst : (y + x / 10) % 10 < 10 := Nat.mod_lt _ (by decide)
  by_cases hxlow : x < 10
  · by_cases hsum : x + b < 10
    · rw [Nat.mod_eq_of_lt hxlow, Nat.div_eq_of_lt hsum] at hz
      rw [Nat.mod_eq_of_lt hsum] at hw
      omega
    · have hx9 : x = 9 := by omega
      have hb1 : b = 1 := by omega
      rw [hx9, hb1] at hz
      change z = 10 at hz
      omega
  · have hxdiv : x / 10 = 1 := by omega
    have hsumdiv : (x + b) / 10 = 1 := by omega
    have hxrep := Nat.mod_add_div x 10
    have hsumrep := Nat.mod_add_div (x + b) 10
    rw [hxdiv] at hxrep
    rw [hsumdiv] at hsumrep hz
    omega

private theorem growing_nine_profile_gap
    (x y b z w : Nat) (hx : x ≤ 18) (hb : b ≤ 1)
    (hcut : (x + b) / 10 = 1)
    (hz : z = (x + 1) % 10)
    (hw : w = (y + (x + 1) / 10) % 10 + (x + b) % 10) :
    z ≤ w + 1 ∧ w ≤ z + 10 := by
  have hfirst : (y + (x + 1) / 10) % 10 < 10 := Nat.mod_lt _ (by decide)
  have hxge : 9 ≤ x := by omega
  by_cases hx9 : x = 9
  · have hb1 : b = 1 := by omega
    have hfront : (x + 1) % 10 = 0 := by rw [hx9]
    have hback : (x + b) % 10 = 0 := by rw [hx9, hb1]
    rw [hfront] at hz
    rw [hback] at hw
    omega
  · have hx10 : 10 ≤ x := by omega
    have hnextdiv : (x + 1) / 10 = 1 := by omega
    have hnextrep := Nat.mod_add_div (x + 1) 10
    have hbackrep := Nat.mod_add_div (x + b) 10
    rw [hnextdiv] at hnextrep
    rw [hcut] at hbackrep
    omega

/-- The two actual Head749 predecessor profiles bound adjacent R columns.
The high cut is its supplied quotient; the zero profile does not set it
independently to zero. No initial-fifth premise is used. -/
theorem growing_adjacent_column_bounds
    (x y b t z w : Nat) (hx : x ≤ 18) (hb : b ≤ 1)
    (ht : t = 0 ∨ (t = 9 ∧ (x + b) / 10 = 1))
    (hz : z = (x + (t + 1) / 10) % 10 + (t + (x + b) / 10) % 10)
    (hw : w = (y + (x + (t + 1) / 10) / 10) % 10 + (x + b) % 10)
    (hzsmall : z ≤ 9) :
    z ≤ w + 1 ∧ w ≤ z + 10 := by
  rcases ht with ht0 | ⟨ht9, hcut⟩
  · have hquotSmall : (x + b) / 10 < 10 := by omega
    rw [ht0] at hz hw
    change z = x % 10 + (0 + (x + b) / 10) % 10 at hz
    rw [Nat.zero_add, Nat.mod_eq_of_lt hquotSmall] at hz
    change w = (y + x / 10) % 10 + (x + b) % 10 at hw
    exact growing_zero_profile_gap x y b z w hx hb hz hw hzsmall
  · rw [ht9, hcut] at hz
    rw [ht9] at hw
    change z = (x + 1) % 10 at hz
    change w = (y + (x + 1) / 10) % 10 + (x + b) % 10 at hw
    exact growing_nine_profile_gap x y b z w hx hb hcut hz hw

/-- A final nongrowth step turns the adjacent-column bounds into the
necessary fifth-column filter. The input cut is coupled to w and e. -/
theorem nongrowth_adjacent_fifth_filter
    (r w e p q : Nat) (hr : r ≤ 9) (hw : w ≤ 18) (he : e ≤ 1)
    (hcarry : (r + (w + e) / 10) / 10 = 0)
    (hp : p = (r + 1) % 10 + (r + (w + e) / 10) % 10)
    (hq : q = (w + (r + 1) / 10) % 10 + (w + e) % 10)
    (hlow : r ≤ w + 1) (hup : w ≤ r + 10) :
    ((p = 2 ∨ p = 4 ∨ p = 6 ∨ p = 8) → q < p ∨ q = 9) ∧
      (p = 9 → 6 ≤ q) := by
  have hbit : (w + e) / 10 ≤ 1 := by omega
  have hfront : r + (w + e) / 10 < 10 := by omega
  by_cases hr9 : r = 9
  · have hcut : (w + e) / 10 = 0 := by omega
    have hsmall : w + e < 10 := by omega
    rw [hr9, hcut] at hp
    change p = 9 at hp
    rw [Nat.mod_eq_of_lt hsmall] at hq
    constructor
    · intro h
      rcases h with h2 | h4 | h6 | h8 <;> omega
    · intro _
      omega
  · have hincsmall : r + 1 < 10 := by omega
    have hincdiv : (r + 1) / 10 = 0 := Nat.div_eq_of_lt hincsmall
    rw [Nat.mod_eq_of_lt hincsmall, Nat.mod_eq_of_lt hfront] at hp
    rw [hincdiv, Nat.add_zero] at hq
    have hcases : (w + e) / 10 = 0 ∨ (w + e) / 10 = 1 := by omega
    rcases hcases with hc0 | hc1
    · have hsum : w + e < 10 := by omega
      have hwsmall : w < 10 := by omega
      rw [Nat.mod_eq_of_lt hwsmall, Nat.mod_eq_of_lt hsum] at hq
      rw [hc0] at hp
      constructor
      · intro h
        rcases h with h2 | h4 | h6 | h8 <;> omega
      · intro hp9
        omega
    · rw [hc1] at hp
      constructor
      · intro _
        by_cases hw9 : w = 9
        · have he1 : e = 1 := by omega
          rw [hw9, he1] at hq
          change q = 9 at hq
          exact Or.inr hq
        · have hw10 : 10 ≤ w := by omega
          have hwdiv : w / 10 = 1 := by omega
          have hwrep := Nat.mod_add_div w 10
          have hsumrep := Nat.mod_add_div (w + e) 10
          rw [hwdiv] at hwrep
          rw [hc1] at hsumrep
          exact Or.inl (by omega)
      · intro hp9
        omega

#print axioms P196.Actual196NongrowthAdjacency.OuterSevenFourNineFifthPredecessorArithmetic.growing_adjacent_column_bounds
#print axioms P196.Actual196NongrowthAdjacency.OuterSevenFourNineFifthPredecessorArithmetic.nongrowth_adjacent_fifth_filter
end P196.Actual196NongrowthAdjacency.OuterSevenFourNineFifthPredecessorArithmetic
