import P196.Dynamics.RepunitQuotients.Predecessors.Definitions
import P196.Dynamics.RepunitQuotients.Rigidity.Padded

/-! Literal outer four-digit blocks and their signed differences. -/

namespace PaperX07Predecessors

open X07GuardBridge PaperX07Rigidity DecimalDigits ExactLengthResidues

def reverseFour (x : Int) : Int :=
  1000 * (x % 10) + 100 * (x / 10 % 10) + 10 * (x / 100 % 10) + x / 1000 % 10

def outer (m A : Nat) : Prefix :=
  ofBlocks ((A % 10000 : Nat) : Int) ((A / 10 ^ (m - 4) : Nat) : Int)

theorem four_expansion (x : Int) (hl : 0 ≤ x) (hh : x < 10000) :
    x = x % 10 + 10 * (x / 10 % 10) + 100 * (x / 100 % 10) +
      1000 * (x / 1000 % 10) := by omega

theorem ofBlocks_low (a b : Int) (ha0 : 0 ≤ a) (ha : a < 10000) :
    (ofBlocks a b).low = a - reverseFour b := by
  have he := four_expansion a ha0 ha
  simp only [ofBlocks, Prefix.low, reverseFour]
  omega

theorem ofBlocks_high (a b : Int) (hb0 : 0 ≤ b) (hb : b < 10000) :
    (ofBlocks a b).high = reverseFour a - b := by
  have he := four_expansion b hb0 hb
  simp only [ofBlocks, Prefix.high, reverseFour]
  omega

theorem ofBlocks_valid (a b : Int) :
    (ha0 : 0 ≤ a) →
    (ha : a < 10000) →
    (hb0 : 0 ≤ b) →
    (hb : b < 9000) →
    (Valid (ofBlocks a b)) := fun _ha0 _ha hb0 hb => by
  simp only [Valid, ofBlocks]
  omega

theorem reverse_four_nat (a : Nat) :
    (paddedReverse 4 a : Int) = reverseFour (a : Int) := by
  rw [show 4 = 3 + 1 by rfl, reverse_succ,
    show 3 = 2 + 1 by rfl, reverse_succ,
    show 2 = 1 + 1 by rfl, reverse_succ, reverse_one]
  simp only [Int.natCast_add, Int.natCast_mul, Int.ofNat_emod, Int.ofNat_ediv]
  simp only [reverseFour]
  omega

theorem outer_blocks (m A : Nat) (hm : 4 ≤ m) (hA : A < 10 ^ m) :
    A % 10000 < 10000 ∧ A / 10 ^ (m - 4) < 10000 ∧
    paddedReverse m A % 10000 = paddedReverse 4 (A / 10 ^ (m - 4)) ∧
    paddedReverse m A / 10 ^ (m - 4) = paddedReverse 4 (A % 10000) := by
  have hsplit : (m - 4) + 4 = m := by omega
  have hsplit' : 4 + (m - 4) = m := by omega
  have hA' : A < 10 ^ ((m - 4) + 4) := by rwa [hsplit]
  have hhi := quotient_block_lt (m - 4) 4 A hA'
  have hlow : A % 10000 < 10000 := Nat.mod_lt _ (by decide)
  have htop : A / 10000 < 10 ^ (m - 4) := by
    have h := quotient_block_lt 4 (m - 4) A (by rwa [hsplit'])
    simpa only [show 10 ^ 4 = 10000 by decide] using h
  have hD : 0 < 10 ^ (m - 4) := Nat.pow_pos (by decide)
  have h1 := reverse_blocks (m - 4) 4 (A % 10 ^ (m - 4)) (A / 10 ^ (m - 4))
    (Nat.mod_lt _ hD) hhi
  rw [Nat.mod_add_div, hsplit] at h1
  have h2 := reverse_blocks 4 (m - 4) (A % 10000) (A / 10000) hlow htop
  simp only [show 10 ^ 4 = 10000 by decide] at h2
  rw [Nat.mod_add_div, hsplit'] at h2
  have hrhi := paddedReverse_lt 4 (A / 10 ^ (m - 4))
  have hrlow := paddedReverse_lt (m - 4) (A / 10000)
  refine ⟨hlow, hhi, ?_, ?_⟩
  · rw [h1]
    simp only [show 10 ^ 4 = 10000 by decide, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hrhi
  · rw [h2, Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt hrlow, Nat.zero_add]

theorem outer_encoding (m A : Nat) (hm : 4 ≤ m) (hA : A < 10 ^ m) :
    (outer m A).low = ((A % 10000 : Nat) : Int) -
      ((paddedReverse m A % 10000 : Nat) : Int) ∧
    (outer m A).high = ((paddedReverse m A / 10 ^ (m - 4) : Nat) : Int) -
      ((A / 10 ^ (m - 4) : Nat) : Int) := by
  obtain ⟨ha, hb, hrlo, hrhi⟩ := outer_blocks m A hm hA
  constructor
  · rw [outer, ofBlocks_low _ _ (by omega) (by omega), ← reverse_four_nat, ← hrlo]
  · rw [outer, ofBlocks_high _ _ (Int.ofNat_zero_le _) (by omega),
      ← reverse_four_nat, ← hrhi]

theorem outer_valid (m A : Nat) (hm : 4 ≤ m) (hA : A < 9 * 10 ^ (m - 1)) :
    Valid (outer m A) := by
  have hp : 10 ^ (m - 1) = 1000 * 10 ^ (m - 4) := by
    rw [show m - 1 = (m - 4) + 3 by omega, Nat.pow_add]
    simp [Nat.mul_comm]
  have htop : A / 10 ^ (m - 4) < 9000 := by
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
    rw [hp] at hA
    omega
  apply ofBlocks_valid
  · exact Int.ofNat_zero_le _
  · omega
  · exact Int.ofNat_zero_le _
  · omega

end PaperX07Predecessors
