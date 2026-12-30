import P196.Dynamics.RepunitQuotients.Predecessors.BlockCuts
import P196.Dynamics.RepunitQuotients.Predecessors.Borrow

/-! The two window borrows in the necessary shortest-return test are obtained
from actual padded-reversal differences and the actual canonical palindrome. -/

namespace PaperX07Predecessors

open X07GuardBridge PaperX07Rigidity Lychrel196

theorem actual_delta_windows (m A δ : Nat) (hm : 4 ≤ m) (hA : A < 10 ^ m)
    (hδ : δ + A = paddedReverse m A) :
    ∃ b : Bool,
      ((δ % 10000 : Nat) : Int) = deltaLow (outer m A) ∧
      ((δ / 10 ^ (m - 4) : Nat) : Int) = deltaHigh (outer m A) b := by
  have henc := outer_encoding m A hm hA
  have he : (δ : Int) + A + 0 = (paddedReverse m A : Int) +
      ((10 ^ (m - 4) : Nat) : Int) * 0 := by omega
  have hD : (0 : Int) < ((10 ^ (m - 4) : Nat) : Int) := by
    have := Nat.pow_pos (by decide : 0 < 10) (n := m - 4)
    omega
  obtain ⟨b, hb⟩ := borrow_at_cut_general (paddedReverse m A : Int) (A : Int) (δ : Int)
    ((10 ^ (m - 4) : Nat) : Int) 0 0 hD (by decide) (by decide) he
  have he0 : (δ : Int) + A + 0 = (paddedReverse m A : Int) + 10000 * 0 := by omega
  have hl := subtraction_remainder_general (paddedReverse m A : Int) (A : Int)
    (δ : Int) 10000 0 0 he0
  refine ⟨b, ?_, ?_⟩
  · rw [deltaLow, henc.1]
    change (δ : Int) % 10000 = (-((A : Int) % 10000 -
      (paddedReverse m A : Int) % 10000)) % 10000
    have heq : -((A : Int) % 10000 - (paddedReverse m A : Int) % 10000) =
        (paddedReverse m A : Int) % 10000 - (A : Int) % 10000 - 0 := by omega
    rw [heq]
    exact hl
  · rw [deltaHigh, henc.2]
    change (δ : Int) / ((10 ^ (m - 4) : Nat) : Int) =
      (paddedReverse m A : Int) / ((10 ^ (m - 4) : Nat) : Int) -
        (A : Int) / ((10 ^ (m - 4) : Nat) : Int) - bit b
    omega

theorem actual_y_windows (m δ : Nat) (r : Prefix) (b : Bool)
    (hl : ((δ % 10000 : Nat) : Int) = deltaLow r)
    (hh : ((δ / 10 ^ (m - 4) : Nat) : Int) = deltaHigh r b) :
    (((δ / 10) % 1000 : Nat) : Int) = yLow r ∧
    (((δ / 10) / 10 ^ (m - 4) : Nat) : Int) = yHigh r b := by
  constructor
  · rw [yLow, ← hl]
    have he : δ / 10 % 1000 = (δ % 10000) / 10 := by omega
    rw [he]
    rfl
  · rw [yHigh, ← hh]
    have he : δ / 10 / 10 ^ (m - 4) = δ / 10 ^ (m - 4) / 10 := by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
    rw [he]
    rfl

theorem actual_x_windows (m y x : Nat) (hm : 4 ≤ m) (hy : y < 10 ^ (m - 1))
    (he : x + paddedReverse (m - 1) y = 10 ^ (m - 1) + y) :
    ∃ c : Bool,
      ((x % 1000 : Nat) : Int) =
        (((y % 1000 : Nat) : Int) - reverseThree ((y / 10 ^ (m - 4) : Nat) : Int)) % 1000 ∧
      ((x / 10 ^ (m - 4) : Nat) : Int) =
        ((y / 10 ^ (m - 4) : Nat) : Int) - reverseThree ((y % 1000 : Nat) : Int) - bit c + 1000 := by
  have hp : 10 ^ (m - 1) = 1000 * 10 ^ (m - 4) := by
    rw [show m - 1 = (m - 4) + 3 by omega, Nat.pow_add]
    simp [Nat.mul_comm]
  have hD : (0 : Int) < ((10 ^ (m - 4) : Nat) : Int) := by
    have := Nat.pow_pos (by decide : 0 < 10) (n := m - 4)
    omega
  have heI : (x : Int) + paddedReverse (m - 1) y + 0 =
      (y : Int) + ((10 ^ (m - 4) : Nat) : Int) * 1000 := by
    rw [hp] at he
    omega
  obtain ⟨c, hc⟩ := borrow_at_cut_general (y : Int) (paddedReverse (m - 1) y : Int)
    (x : Int) ((10 ^ (m - 4) : Nat) : Int) 1000 0 hD (by decide) (by decide) heI
  have heJ : (x : Int) + paddedReverse (m - 1) y + 0 =
      (y : Int) + 1000 * ((10 ^ (m - 4) : Nat) : Int) := by omega
  have hl := subtraction_remainder_general (y : Int) (paddedReverse (m - 1) y : Int)
    (x : Int) 1000 ((10 ^ (m - 4) : Nat) : Int) 0 heJ
  have hrev := reverse_outer_cut (m - 1) 3 y (by omega) hy
  rw [show m - 1 - 3 = m - 4 by omega] at hrev
  have hlrev : ((paddedReverse (m - 1) y % 1000 : Nat) : Int) =
      reverseThree ((y / 10 ^ (m - 4) : Nat) : Int) := by
    rw [hrev.1, reverse_three_nat]
  have hgrev : ((paddedReverse (m - 1) y / 10 ^ (m - 4) : Nat) : Int) =
      reverseThree ((y % 1000 : Nat) : Int) := by
    rw [hrev.2, reverse_three_nat]
  refine ⟨c, ?_, ?_⟩
  · change ((x % 1000 : Nat) : Int) =
      (((y % 1000 : Nat) : Int) - reverseThree ((y / 10 ^ (m - 4) : Nat) : Int)) % 1000
    rw [← hlrev]
    simpa only [Int.sub_zero] using hl
  · rw [← hgrev]
    change (x : Int) / ((10 ^ (m - 4) : Nat) : Int) =
      (y : Int) / ((10 ^ (m - 4) : Nat) : Int) -
        (paddedReverse (m - 1) y : Int) / ((10 ^ (m - 4) : Nat) : Int) - bit c + 1000
    omega

theorem actual_short_test (m A δ x : Nat) (hm : 8 ≤ m) (hA : A < 10 ^ m)
    (hδ : δ + A = paddedReverse m A) (hδ5 : δ % 10 = 5)
    (hxlo : 10 ^ (m - 2) ≤ x) (hxhi : x < 10 ^ (m - 1)) (hxpal : Palindrome x)
    (hx : x + paddedReverse (m - 1) (δ / 10) = 10 ^ (m - 1) + δ / 10) :
    ∃ b c : Bool, ShortTest (outer m A) b c := by
  have hδbound : δ < 10 ^ m := by have := paddedReverse_lt m A; omega
  have hy : δ / 10 < 10 ^ (m - 1) := by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr
    have hp : 10 ^ m = 10 ^ (m - 1) * 10 := by
      rw [show m = (m - 1) + 1 by omega, Nat.pow_succ]
      simp only [show m - 1 + 1 - 1 = m - 1 by omega]
    omega
  obtain ⟨b, hbLo, hbHi⟩ := actual_delta_windows m A δ (by omega) hA hδ
  obtain ⟨hyLo, hyHi⟩ := actual_y_windows m δ (outer m A) b hbLo hbHi
  obtain ⟨c, hcLo, hcHi⟩ := actual_x_windows m (δ / 10) x (by omega) hy hx
  have hpal := palindrome_three_blocks (m - 1) x (by omega)
    (by simpa only [show m - 1 - 1 = m - 2 by omega] using hxlo) hxhi hxpal
  rw [show m - 1 - 3 = m - 4 by omega] at hpal
  have hdh : deltaHigh (outer m A) b < 10000 := by
    rw [← hbHi]
    have hb : δ / 10 ^ (m - 4) < 10000 := by
      have h := quotient_block_lt (m - 4) 4 δ (by rwa [show m - 4 + 4 = m by omega])
      exact h
    omega
  have hxl : ((x % 1000 : Nat) : Int) = xLow (outer m A) b := by
    rw [xLow, ← hyLo, ← hyHi]
    exact hcLo
  have hxh : ((x / 10 ^ (m - 4) : Nat) : Int) = xHigh (outer m A) b c := by
    rw [xHigh, ← hyLo, ← hyHi]
    exact hcHi
  refine ⟨b, c, ?_⟩
  unfold ShortTest
  refine ⟨?_, hdh, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hbHi]
    exact Int.ofNat_zero_le _
  · rw [← hbLo]
    have he : δ % 10000 % 10 = 5 := by omega
    exact congrArg (fun n : Nat => (n : Int)) he
  · rw [← hxh]
    exact Int.ofNat_zero_le _
  · rw [← hxh]
    have hh : x / 10 ^ (m - 4) < 1000 := by
      have h := quotient_block_lt (m - 4) 3 x (by rwa [show m - 4 + 3 = m - 1 by omega])
      exact h
    omega
  · rw [← hxl]
    have hu : x % 1000 % 10 ≠ 0 := by have := hpal.1; omega
    intro hz
    exact hu (by omega)
  · rw [← hxl, ← hxh]
    exact hpal.2

end PaperX07Predecessors
