import P196.Dynamics.RepunitQuotients.Predecessors.Definitions

/-! Exact signed-digit and borrow arithmetic for the finite inverse program. -/

namespace PaperX07Predecessors

theorem prefix_ext {r s : Prefix} (h0 : r.r0 = s.r0) (h1 : r.r1 = s.r1)
    (h2 : r.r2 = s.r2) (h3 : r.r3 = s.r3) : r = s := by
  cases r
  cases s
  simp_all

def negBit (x : Int) : Bool := decide (x < 0)

theorem bit_bounds (b : Bool) : 0 ≤ bit b ∧ bit b ≤ 1 := by
  cases b <;> decide

theorem bit_injective (a b : Bool) (he : bit a = bit b) : a = b := by
  cases a <;> cases b <;> simp_all [bit]

theorem borrow_digit (x : Int) (hl : -10 ≤ x) (hh : x < 10) :
    x % 10 = x + 10 * bit (negBit x) := by
  by_cases hx : x < 0
  · simp [negBit,bit,hx]
    omega
  · simp [negBit,bit,hx]
    omega

theorem digit_bounds (x : Int) : 0 ≤ x % 10 ∧ x % 10 < 10 := by omega

theorem low_block_balance (r : Prefix) (l1 l2 l3 l4 : Bool)
    (h0 : (r.r0 - 1) % 10 = r.r0 - 1 + 10 * bit l1)
    (h1 : (r.r1 - bit l1) % 10 = r.r1 - bit l1 + 10 * bit l2)
    (h2 : (r.r2 - bit l2) % 10 = r.r2 - bit l2 + 10 * bit l3)
    (h3 : (r.r3 - bit l3) % 10 = r.r3 - bit l3 + 10 * bit l4) :
    (r.low - 1) % 10000 = (r.r0 - 1) % 10 +
      10 * ((r.r1 - bit l1) % 10) + 100 * ((r.r2 - bit l2) % 10) +
      1000 * ((r.r3 - bit l3) % 10) := by
  have h4 := bit_bounds l4
  unfold Prefix.low
  omega

theorem high_block_balance (r : Prefix) (inner g u0 u1 u2 u3 : Bool)
    (hg0 : 0 ≤ -r.high - bit inner + 10000 * bit g)
    (hg1 : -r.high - bit inner + 10000 * bit g < 10000)
    (h0 : (-r.r0 - bit u1) % 10 = -r.r0 - bit u1 + 10 * bit u0)
    (h1 : (-r.r1 - bit u2) % 10 = -r.r1 - bit u2 + 10 * bit u1)
    (h2 : (-r.r2 - bit u3) % 10 = -r.r2 - bit u3 + 10 * bit u2)
    (h3 : (-r.r3 - bit inner) % 10 = -r.r3 - bit inner + 10 * bit u3) :
    u0 = g ∧ -r.high - bit inner + 10000 * bit g =
      1000 * ((-r.r0 - bit u1) % 10) + 100 * ((-r.r1 - bit u2) % 10) +
      10 * ((-r.r2 - bit u3) % 10) + (-r.r3 - bit inner) % 10 := by
  have hb0 := bit_bounds u0
  have hbg := bit_bounds g
  unfold Prefix.high at *
  have he : bit u0 = bit g := by omega
  exact ⟨bit_injective u0 g he,by omega⟩

theorem packed_digits (a0 a1 a2 a3 b0 b1 b2 b3 : Int) (g : Bool)
    (ha0 : 0 ≤ a0 ∧ a0 < 10) (ha1 : 0 ≤ a1 ∧ a1 < 10)
    (ha2 : 0 ≤ a2 ∧ a2 < 10) (ha3 : 0 ≤ a3 ∧ a3 < 10)
    (hb0 : 0 ≤ b0 ∧ b0 < 10) (hb1 : 0 ≤ b1 ∧ b1 < 10)
    (hb2 : 0 ≤ b2 ∧ b2 < 10) (hb3 : 0 ≤ b3 ∧ b3 < 10) :
    ofBlocks (a0 + 10*a1 + 100*a2 + 1000*a3)
      (if g then 8000 + (1000*b0 + 100*b1 + 10*b2 + b3)/10
        else 1000*b0 + 100*b1 + 10*b2 + b3) =
      ⟨a0 - (if g then 8 else b0),
       a1 - (if g then b0 else b1),
       a2 - (if g then b1 else b2),
       a3 - (if g then b2 else b3)⟩ := by
  cases g <;> apply prefix_ext <;> simp only [ofBlocks,Bool.false_eq_true,if_false,if_true]
  all_goals omega

end PaperX07Predecessors
