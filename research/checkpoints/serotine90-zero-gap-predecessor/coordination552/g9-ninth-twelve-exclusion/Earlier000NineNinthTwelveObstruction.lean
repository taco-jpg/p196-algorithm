import P196.Direct196Nongrowth.Earlier000NineUpperNinthPhysical
import P196.Direct196Nongrowth.Earlier000TenFourthFiveObstruction
import P196.Actual196BSecondNongrowingRootOneGrowingRestriction

/-! SOURCE_ONLY_UNCOMPILED. SAME ninth input12 forces U10<=1 by the
accepted triple-zero bound; SAME Q9=4/13 gives U10>=3 by the A4 bound. -/
namespace P196.Direct196Nongrowth.Earlier000NineNinthTwelveObstruction
open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000NineUpperNinthPhysical
open P196.Direct196Nongrowth.Earlier000NineUpperNinthScalar
open P196.Direct196Nongrowth.Earlier000TenFourthFiveObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

private theorem twelve_profile_ports
    (a b c x y z : Nat) (hA : a = 12)
    (hProfile : NinthUpperProfile a b c x y z) :
    b = 4 ∧ c = 9 ∧ x = 0 ∧ y = 0 ∧ z = 0 := by
  rcases hProfile.2 with hNine | hMiddle | hFourteen <;> omega

private theorem four_thirteen_normalized
    (a x y z : Nat) (hA : a = 4 ∨ a = 13)
    (hx : x ≤ 1) (hy : y ≤ 1) (hZ : z = (a + y) / 10) :
    a = 4 + 9 * z ∧ (a + x) / 10 = z := by
  rcases hA with hFour | hThirteen <;> omega

theorem physical_ninth_twelve_impossible
    (q u : Nat → Nat) (K L : Nat)
    (hq : Admissible K q) (hu : Admissible L u)
    (hLK : L = K + 1) (hL : 12 ≤ L)
    (hQU : ∀ i, i < L → nextColumns q K i = u i)
    (hcQ : carry q K = 1)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hUpper : NineUpperNinthPorts u L)
    (hQ9 : q 9 = 4 ∨ q 9 = 13) (hU9 : u 9 = 12) :
    False := by
  let v := nextColumns u L
  let r := nextColumns v L
  have hcVNamed : carry v L = 0 := hcV
  have hv : Admissible L v := by
    simpa only [nextWidth, hcU, if_true] using admissible_next u L hu
  have hr : Admissible L r := by
    simpa only [nextWidth, hcVNamed, if_true] using admissible_next v L hv
  have hK11 : 11 ≤ K := by omega
  have h9K : 9 < K := Nat.lt_of_lt_of_le (by decide : 9 < 11) hK11
  have h10K : 10 < K := Nat.lt_of_lt_of_le (by decide : 10 < 11) hK11
  have h10L : 10 < L := Nat.lt_of_lt_of_le (by decide : 10 < 12) hL
  have hState : NinthUpperState u L 9 := hUpper.2.2.2.1
  have hProfile : NinthUpperProfile (u 9) (v 9) (r 9)
      (carry u (L - 10)) (carry v (L - 10)) (carry r (L - 10)) :=
    hUpper.2.2.2.2
  obtain ⟨hV9, _hR9, hUB10, hVB10, hRB10⟩ :=
    twelve_profile_ports (u 9) (v 9) (r 9)
      (carry u (L - 10)) (carry v (L - 10)) (carry r (L - 10))
      hU9 hProfile
  have hUL9 : carry u 9 = 0 := hState.1
  have hVL9 : carry v 9 = 1 := hState.2.1
  have hUL10 : carry u 10 = 1 := by
    change (u 9 + carry u 9) / 10 = 1
    simp only [hU9, hUL9, Nat.add_zero, Nat.reduceDiv]
  have hVL10 : carry v 10 = 0 := by
    change (v 9 + carry v 9) / 10 = 0
    simp only [hV9, hVL9, Nat.reduceAdd, Nat.reduceDiv]
  have hA : 0 = (u 10 + carry u (L - 11)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUB10] using
      (folded_carry_transition u L 10 h10L hu.2.2.2.1).2
  have hB : 0 = (v 10 + carry v (L - 11)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVB10] using
      (folded_carry_transition v L 10 h10L hv.2.2.2.1).2
  have hC : 0 = (r 10 + carry r (L - 11)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hRB10] using
      (folded_carry_transition r L 10 h10L hr.2.2.2.1).2
  have hUV : v 10 = (u 10 + 1) % 10 +
      (u 10 + carry u (L - 11)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUL10] using
      folded_emission_no_overflow u L 10 h10L hu.2.2.2.1 hcU
  have hVR : r 10 = v 10 % 10 +
      (v 10 + carry v (L - 11)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVL10, Nat.add_zero] using
      folded_emission_no_overflow v L 10 h10L hv.2.2.2.1 hcVNamed
  have hUpperOne : u 10 ≤ 1 :=
    three_reverse_zero_sixth_upper (u 10) (v 10) (r 10)
      (carry u (L - 11)) (carry v (L - 11)) (carry r (L - 11))
      hA hB hC hUV hVR
  have hQL9Bound := carry_bounded q K hq.2.2.1 9 (Nat.le_of_lt h9K)
  have hQB9Bound := carry_bounded q K hq.2.2.1 (K - 9) (Nat.sub_le K 9)
  have hQB10Bound := carry_bounded q K hq.2.2.1 (K - 10) (Nat.sub_le K 10)
  have hReverse9 : carry q (K - 9) =
      (q 9 + carry q (K - 10)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition q K 9 h9K hq.2.2.2.1).2
  have hNormal := four_thirteen_normalized (q 9) (carry q 9)
    (carry q (K - 10)) (carry q (K - 9))
    hQ9 hQL9Bound hQB10Bound hReverse9
  have hQL10 : carry q 10 = carry q (K - 9) := by
    change (q 9 + carry q 9) / 10 = carry q (K - 9)
    exact hNormal.2
  have hPrevious : SevenColumn.carry (4 + 9 * carry q (K - 9))
      (carry q (K - 10)) = carry q (K - 9) := by
    simpa only [SevenColumn.carry, hNormal.1] using hReverse9.symm
  have hDelay : extended q K (K - 10) =
      (q 9 + carry q (K - 10)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      folded_delay_update q K 9 h9K hq.2.2.2.1
  have hEmit : u 10 =
      SevenColumn.lowDigit (q 10) (carry q (K - 9)) +
      SevenColumn.lowDigit (4 + 9 * carry q (K - 9)) (carry q (K - 10)) := by
    simpa only [SevenColumn.lowDigit, hQL10, hDelay, hNormal.1] using
      (hQU 10 h10L).symm.trans
        (folded_emission_overflow q K 10 h10K hcQ)
  have hBounds :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
      4 (carry q (K - 9)) (u 10) (q 10) (carry q (K - 10))
      (Nat.lt_succ_of_le hQB9Bound) (Nat.lt_succ_of_le hQB10Bound)
      hPrevious hEmit
  have hImpossible : (4 : Nat) ≤ 2 :=
    Nat.le_trans hBounds.1 (Nat.add_le_add_right hUpperOne 1)
  exact (by decide : ¬ ((4 : Nat) ≤ 2)) hImpossible

#print axioms physical_ninth_twelve_impossible
end P196.Direct196Nongrowth.Earlier000NineNinthTwelveObstruction
