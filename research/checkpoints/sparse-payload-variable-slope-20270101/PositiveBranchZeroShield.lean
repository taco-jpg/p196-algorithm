import P196.Foundations.LychrelDigitSums

/-! Source-only Lean 4.19 draft. Arithmetic sublemmas and a concrete original-step
example, not the full parametric carry bridge. No local kernel replay performed. -/
namespace SparsePositiveZeroShield

theorem quotient_candidates (m a e k : Nat)
    (ha : 4 ≤ a) (hab : 2*a ≤ m+1)
    (he : m+3 ≤ e) (he' : e ≤ 2*m+4)
    (hk : k*e = 4*m+4+2*a) : k = 3 ∨ k = 4 := by
  by_cases h : k ≤ 2
  · have h' : k*e ≤ 2*e := Nat.mul_le_mul_right e h
    omega
  · by_cases h' : 5 ≤ k
    · have h'' : 5*e ≤ k*e := Nat.mul_le_mul_right e h'
      omega
    · omega

theorem exceptional_fold (x y A : Nat) (hx : x ≤ 18)
    (hA : 1 ≤ A) (hy : y + A = 18) :
    x + 0 + y ≤ 35 := by omega

theorem zero_cell (c digit out : Nat) (hc : c ≤ 1)
    (h : digit + 10*out = c) : out = 0 ∧ digit = c := by omega

theorem eighteen_cell (c digit out : Nat) (hc : c ≤ 1)
    (hd : digit ≤ 9) (h : digit + 10*out = 18+c) :
    out = 1 ∧ 8 ≤ digit := by omega

theorem zero_fold (c prev : Nat) (hprev : prev ≤ 4)
    (h : 10*c = prev) : c = 0 ∧ prev = 0 := by omega

theorem outer_zero_preimage_impossible (c high q : Nat)
    (hh : high ≤ 1) (h : 10*c+high = 1)
    (hq : q = 10*c) : q = 0 := by omega

theorem rank_three_capacity (u v : Int)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v=3)
    (h0 : 0 ≤ 10*u-v) (h1 : 0 ≤ 10*v-u) :
    10*u-v=19 ∨ 10*v-u=19 := by omega

theorem rank_four_capacity (u v : Int)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v=4)
    (h0 : 0 ≤ 10*u-v) (h1 : 0 ≤ 10*v-u)
    (h2 : 10*u-v ≤ 27) (h3 : 10*v-u ≤ 27) :
    u=2 ∧ v=2 := by omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem concrete_step :
    Lychrel196.step 100000999989998890011100110998889999000009999 =
    1099901000989987789022101221097789988999010000 := by decide

end SparsePositiveZeroShield
