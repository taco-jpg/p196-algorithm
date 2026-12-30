import P196.Orbit196.ArbitraryZeroReset.GrowingTenth.NineInterval.Core

open Direct196Overflow
open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Overflow.AZeroGrowingTenthNineIntervalCore

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (q a : Nat → Nat) (K j : Nat)
    (hAd : Admissible K q) (hG : carry q K = 1)
    (hMap : ∀ i, i < K + 1 → nextColumns q K i = a i)
    (hj : 0 < j) (hfit : j + 4 < K)
    (hFront : a j = 1 ∧ a (j + 1) = 9 ∧
      a (j + 2) = 10 ∧ a (j + 3) = 9) :
  5 ≤ a (j + 4) := by
  exact growing_one_nine_ten_nine_lower q a K j hAd hG hMap hj hfit hFront

example
    (Q Z R P V W H : Nat → Nat) (J j : Nat)
    (hc : Chain Q Z R P V W H J)
    (hj : 3 ≤ j) (hfit : j + 4 < J)
    (hZ : Z (j - 2) = 1 ∧ Z (j - 1) = 9 ∧ Z j = 10)
    (hStart : InteriorStart R P V W J j)
    (hOne : H (j + 1) = 9)
    (hTwo : H (j + 2) = 9 ∨ H (j + 2) = 16) :
  False := by
  exact joint_nine_second_escape Q Z R P V W H J j hc hj hfit hZ hStart hOne hTwo

example
    (Q Z R P V W H : Nat → Nat) (J j n : Nat)
    (hc : Chain Q Z R P V W H J)
    (hj : 3 ≤ j) (hfit : j + 4 < J)
    (hZ : Z (j - 2) = 1 ∧ Z (j - 1) = 9 ∧ Z j = 10)
    (hStart : InteriorStart R P V W J j)
    (hBand : ∀ k, 0 < k → k < n → H (j + k) = 9)
    (hBoundary : H (j + n) = 16) :
  n ≤ 1 := by
  exact joint_nine_interval_bound Q Z R P V W H J j n hc hj hfit hZ hStart hBand hBoundary

#print axioms Direct196Overflow.AZeroGrowingTenthNineIntervalCore.growing_one_nine_ten_nine_lower
#print axioms Direct196Overflow.AZeroGrowingTenthNineIntervalCore.joint_nine_second_escape
#print axioms Direct196Overflow.AZeroGrowingTenthNineIntervalCore.joint_nine_interval_bound
