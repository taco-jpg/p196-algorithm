import P196.Foundations.LychrelDigitSums
import P196.Direct196Nongrowth.Double
import P196.Direct196Nongrowth.GrowingElevenTwoSevenHighPrefix

/-!
SOURCE_ONLY_UNCOMPILED.
A local obstruction on the SAME growing G row and its literal E and Q
successors. The displayed guard is exactly the actual E-column-four guard.
All future reflected carries remain actual variables. No original196
occurrence, seed, global exclusion or native acceptance is claimed.
-/
namespace P196.Direct196Nongrowth.GrowingSeventeenNineFutureObstruction
open DecimalDigits FoldedDecimal Direct196Nongrowth
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem lower_one_guard_excludes_seven_eight
    (x a b : Nat) (hValue : x = 7 ∨ x = 8)
    (hGuard : DoubleLowGuard x (1 + a) b) : False := by
  rcases hValue with hSeven | hEight
  · rw [hSeven] at hGuard
    unfold DoubleLowGuard at hGuard
    omega
  · have hNotThree := double_guard_excludes_three x (1 + a) b hGuard
    rw [hEight] at hNotThree
    exact hNotThree (by decide)

theorem growing_seventeen_nine_future_guard_impossible
    (g : Nat → Nat) (W : Nat)
    (hg : Admissible W g) (hRoom : 4 ≤ W)
    (hGrow : carry g W = 1)
    (hPrefix : g 0 = 11 ∧ g 1 = 2 ∧ g 2 = 7)
    (hSeventeen : g 3 = 17) (hNine : g 4 = 9)
    (hGuard : DoubleLowGuard (nextColumns g W 4)
      (carry (nextColumns g W) 4 +
        carry (nextColumns g W) ((W + 1) - 5))
      (carry (nextColumns (nextColumns g W) (W + 1)) 4 +
        carry (nextColumns (nextColumns g W) (W + 1)) ((W + 1) - 5))) :
    False := by
  let e := nextColumns g W
  let q := nextColumns e (W + 1)
  have hWNeFour : W ≠ 4 := by
    intro hW
    have hs := hg.2.2.2.1 0 (by omega : 0 < W)
    rw [hW] at hs
    have hs' : g 0 = g 3 := by simpa using hs
    have hG0 := hPrefix.1
    omega
  have hRoom4 : 4 < W := by omega
  have hEPrefix :=
    GrowingElevenTwoSevenHighPrefix.growing_eleven_two_seven_high_prefix
      g W hg hRoom hGrow hPrefix (by omega)
  have hE0 : e 0 = 2 := hEPrefix.1
  have hE1 : e 1 = 4 := hEPrefix.2.1
  have hE2 : e 2 = 9 := hEPrefix.2.2.1
  have hE3 : e 3 = 15 := by
    have hBalance := hEPrefix.2.2.2
    change e 3 + 2 = g 3 at hBalance
    omega
  have hELow1 : carry e 1 = 0 := by
    change (e 0 + 0) / 10 = 0
    rw [hE0]
  have hELow2 : carry e 2 = 0 := by
    change (e 1 + carry e 1) / 10 = 0
    rw [hE1, hELow1]
  have hELow3 : carry e 3 = 0 := by
    change (e 2 + carry e 2) / 10 = 0
    rw [hE2, hELow2]
  have hELow4 : carry e 4 = 1 := by
    change (e 3 + carry e 3) / 10 = 1
    rw [hE3, hELow3]
  have hGLow1 : carry g 1 = 1 := by
    change (g 0 + 0) / 10 = 1
    rw [hPrefix.1]
  have hGLow2 : carry g 2 = 0 := by
    change (g 1 + carry g 1) / 10 = 0
    rw [hPrefix.2.1, hGLow1]
  have hGLow3 : carry g 3 = 0 := by
    change (g 2 + carry g 2) / 10 = 0
    rw [hPrefix.2.2, hGLow2]
  have hGLow4 : carry g 4 = 1 := by
    change (g 3 + carry g 3) / 10 = 1
    rw [hSeventeen, hGLow3]
  have hGLow5 : carry g 5 = 1 := by
    change (g 4 + carry g 4) / 10 = 1
    rw [hNine, hGLow4]
  have hInner := carry_bounded g W hg.2.2.1 (W - 4) (Nat.sub_le _ _)
  have hIndex3 : W - 1 - 3 = W - 4 := by omega
  have hGBack3raw :=
    (folded_carry_transition g W 3 (by omega) hg.2.2.2.1).2
  rw [hIndex3, hSeventeen] at hGBack3raw
  have hGBack3 : carry g (W - 3) = 1 := by omega
  have hMap := next_column_overflow_interior g W 4 (by decide)
    hRoom4 hg.2.2.2.1 hGrow
  have hBefore4 : W - 4 + 1 = W - 3 := by omega
  change e 4 + 10 * (carry g 5 + carry g (W - 4 + 1)) =
    g 4 + g 3 + carry g 4 + carry g (W - 4) at hMap
  rw [hBefore4, hGLow5, hGBack3, hNine, hSeventeen, hGLow4] at hMap
  have hE4 : e 4 = 7 ∨ e 4 = 8 := by omega
  change DoubleLowGuard (e 4)
    (carry e 4 + carry e ((W + 1) - 5))
    (carry q 4 + carry q ((W + 1) - 5)) at hGuard
  rw [hELow4] at hGuard
  exact lower_one_guard_excludes_seven_eight (e 4)
    (carry e ((W + 1) - 5))
    (carry q 4 + carry q ((W + 1) - 5)) hE4 hGuard

#print axioms growing_seventeen_nine_future_guard_impossible
end P196.Direct196Nongrowth.GrowingSeventeenNineFutureObstruction
