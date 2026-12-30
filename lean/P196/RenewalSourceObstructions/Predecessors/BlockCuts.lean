import P196.RenewalSourceObstructions.Predecessors.Digits
import P196.RenewalSourceObstructions.Predecessors.ShortTest
import P196.RenewalSourceObstructions.SourceRigidity.Valuation

/-! Arbitrary outer block cuts and the three-digit palindrome condition. -/

namespace PaperX07Predecessors

open X07GuardBridge PaperX07Rigidity DecimalDigits ExactLengthResidues Lychrel196

theorem reverse_outer_cut (m k A : Nat) (hk : k ≤ m) (hA : A < 10 ^ m) :
    paddedReverse m A % 10 ^ k = paddedReverse k (A / 10 ^ (m - k)) ∧
    paddedReverse m A / 10 ^ (m - k) = paddedReverse k (A % 10 ^ k) := by
  have hsplit : (m - k) + k = m := by omega
  have hsplit' : k + (m - k) = m := by omega
  have hk0 : 0 < 10 ^ k := Nat.pow_pos (by decide)
  have hD : 0 < 10 ^ (m - k) := Nat.pow_pos (by decide)
  have hhi := quotient_block_lt (m - k) k A (by rwa [hsplit])
  have htop := quotient_block_lt k (m - k) A (by rwa [hsplit'])
  have h1 := reverse_blocks (m - k) k (A % 10 ^ (m - k)) (A / 10 ^ (m - k))
    (Nat.mod_lt _ hD) hhi
  rw [Nat.mod_add_div, hsplit] at h1
  have h2 := reverse_blocks k (m - k) (A % 10 ^ k) (A / 10 ^ k)
    (Nat.mod_lt _ hk0) htop
  rw [Nat.mod_add_div, hsplit'] at h2
  have hrhi := paddedReverse_lt k (A / 10 ^ (m - k))
  have hrlow := paddedReverse_lt (m - k) (A / 10 ^ k)
  constructor
  · rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrhi]
  · rw [h2, Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt hrlow, Nat.zero_add]

theorem reverse_three_nat (a : Nat) :
    (paddedReverse 3 a : Int) = reverseThree (a : Int) := by
  rw [show 3 = 2 + 1 by rfl, reverse_succ,
    show 2 = 1 + 1 by rfl, reverse_succ, reverse_one]
  simp only [Int.natCast_add, Int.natCast_mul, Int.ofNat_emod, Int.ofNat_ediv, reverseThree]
  omega

theorem palindrome_three_blocks (m x : Nat) (hm : 3 ≤ m)
    (hlo : 10 ^ (m - 1) ≤ x) (hhi : x < 10 ^ m) (hx : Palindrome x) :
    x % 10 ≠ 0 ∧
    ((x % 1000 : Nat) : Int) = reverseThree ((x / 10 ^ (m - 3) : Nat) : Int) := by
  have hr : paddedReverse m x = x := by
    rw [← reverse_canonical m x (by omega) hlo hhi]
    exact hx
  have hu : x % 10 ≠ 0 := by
    have hs := reverse_leading_bounds (m - 1) x
    rw [show m - 1 + 1 = m by omega, hr] at hs
    intro hz
    rw [hz] at hs
    omega
  have hb := (reverse_outer_cut m 3 x (by omega) hhi).1
  rw [hr] at hb
  have hcast := congrArg (fun n : Nat => (n : Int)) hb
  change ((x % 1000 : Nat) : Int) =
    (paddedReverse 3 (x / 10 ^ (m - 3)) : Int) at hcast
  rw [reverse_three_nat] at hcast
  exact ⟨hu, hcast⟩

end PaperX07Predecessors
