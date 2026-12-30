import P196.Direct196Nongrowth.TerminalNeutralNineTransfer
import P196.Direct196Nongrowth.Earlier000NineUpperNinthPhysical
import P196.Direct196Nongrowth.TerminalNineFourSeventhGlobal
import P196.Direct196Nongrowth.Earlier000HighThirteenFifthObstruction
import P196.Actual196BSecondNongrowingRootOneGrowingRestriction

/-! SOURCE_ONLY_UNCOMPILED.
Version2: SAME upper value10 with either growing predecessor value2/11
cannot extend the retained neutral terminal history to an all-low D row.
The original full28 endpoint is retained through the new full27 endpoint.
The existing terminal proof and generic bounds are shared at index10. -/
namespace P196.Direct196Nongrowth.Earlier000NineThirteenFifteenGlobalPhysical

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.TerminalNeutralNineTransfer
open P196.Direct196Nongrowth.TerminalNineFourSixthPorts
open P196.Direct196Nongrowth.TerminalNineFourSeventhGlobal
open P196.Direct196Nongrowth.Earlier000NineUpperNinthScalar
open P196.Direct196Nongrowth.Earlier000NineUpperNinthPhysical
open P196.Direct196Nongrowth.Earlier000HighThirteenFifthObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

private theorem nine_flat_outputs (a t : Nat) (ht : t ≤ 1)
    (h : a = (9 + t) % 10 + 9) : a = 9 ∨ a = 18 := by
  omega

private theorem nine_flat_low_one (t : Nat) (ht : t ≤ 1)
    (h : 9 = (9 + t) % 10 + 9) : t = 1 := by
  omega

private theorem ten_profile_output
    (b c g x y z : Nat) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hProfile : NinthUpperProfile 10 b c x y z)
    (hEmit : g = (c + 1) % 10 + (c + z) % 10) :
    g ≤ 10 ∧ (g = 9 → x = 1 ∧ y = 1) := by
  rcases hProfile.2 with hNine | hMiddle | hFourteen
  · have hWrong := hNine.1
    omega
  · obtain ⟨_hLower, _hUpper, hB, hC, _hB4, _hCZ⟩ := hMiddle
    have hBX : b = x := by omega
    have hC4 : c ≤ 4 := by omega
    have hG : g = 2 * c + 1 + z := by omega
    refine ⟨by omega, ?_⟩
    intro hG9
    constructor <;> omega
  · have hWrong := hFourteen.1
    omega

private theorem small_zero_terminal_reverse_impossible
    (b x y : Nat) (hx : x ≤ 1) (hy : y ≤ 1)
    (hB : b = 1 + x) (hReverse : 1 = (b + y) / 10) : False := by
  omega

private theorem two_eleven_normalized
    (a x y z : Nat) (hA : a = 2 ∨ a = 11)
    (hx : x ≤ 1) (hy : y ≤ 1) (hZ : z = (a + y) / 10) :
    a = 2 + 9 * z ∧ (a + x) / 10 = z := by
  rcases hA with hTwo | hEleven <;> omega

theorem physical_nine_ten_terminal_impossible
    (q u g : Nat → Nat) (K L : Nat)
    (hq : Admissible K q) (hu : Admissible L u) (hg : Admissible L g)
    (hLK : L = K + 1) (hL : 12 ≤ L)
    (hQU : ∀ i, i < L → nextColumns q K i = u i)
    (hcQ : carry q K = 1)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hcG : carry g L = 1)
    (hcE : carry (nextColumns g L) (L + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g L) (L + 1)) (L + 1) = 0)
    (hRG : ∀ i, i < L →
      nextColumns (nextColumns (nextColumns u L) L) L i = g i)
    (hTerminal : NineFourSixthPorts g L)
    (hG6 : g 6 = 9)
    (hR7 : nextColumns (nextColumns u L) L 7 = 9)
    (hRB8 : carry (nextColumns (nextColumns u L) L) (L - 8) = 0)
    (hUpper : NineUpperNinthPorts u L)
    (hQ9 : q 9 = 2 ∨ q 9 = 11) (hU9 : u 9 = 10)
    (hLow : ∀ i, i < L + 1 →
      nextColumns (nextColumns (nextColumns g L) (L + 1)) (L + 1) i ≤ 9) :
    False := by
  let v := nextColumns u L
  let r := nextColumns v L
  let e := nextColumns g L
  let b := nextColumns e (L + 1)
  let d := nextColumns b (L + 1)
  have hVFlat : carry v L = 0 := hcV
  have hRFlat : carry r L = 0 := hcR
  have hEFlat : carry e (L + 1) = 0 := hcE
  have hBFlat : carry b (L + 1) = 0 := hcB
  have hv : Admissible L v := by
    simpa only [nextWidth, hcU, if_true] using admissible_next u L hu
  have hr : Admissible L r := by
    simpa only [nextWidth, hVFlat, if_true] using admissible_next v L hv
  have he : Admissible (L + 1) e := by
    simpa only [nextWidth, hcG, Nat.one_ne_zero, if_false] using admissible_next g L hg
  have hb : Admissible (L + 1) b := by
    simpa only [nextWidth, hEFlat, if_true] using admissible_next e (L + 1) he
  have h10L : 10 < L := by omega
  have h9L : 9 < L := by omega
  have h8L : 8 < L := by omega
  have h7L : 7 < L := by omega
  have h6L : 6 < L := by omega
  have h10K : 10 < K := by omega
  have h9K : 9 < K := by omega
  have h7Out : 7 < L + 1 := by omega
  have h9Out : 9 < L + 1 := by omega
  obtain ⟨hG5, _hE4, _hB4, _hE5, _hB5,
    _hGL5, _hEL5, _hBL5, hGL6, hEL6, hBL6,
    _hGB4, _hEB4, _hBB4, _hEB5, _hBB5, _hGB5, hGB6, _hEB6, _hBB6⟩ :=
    hTerminal
  have hState6 : TerminalNeutralNineState g L 6 := ⟨hGL6, hGB6, hEL6, hBL6⟩
  have hStep6 := physical_terminal_neutral_nine_step g L 6 hg (by decide) h6L
    hcG hcE hcB hG5 hG6 hState6 (hLow 6 (by omega))
  have hState7 : TerminalNeutralNineState g L 7 := hStep6.2.2.2.2.2
  have hGL7 : carry g 7 = 0 := hState7.1
  have hGB7 : carry g (L - 7) = 1 := hState7.2.1
  have hEL7 : carry e 7 = 1 := hState7.2.2.1
  have hBL7 : carry b 7 = 0 := hState7.2.2.2
  have hR7Named : r 7 = 9 := hR7
  have hRB8Named : carry r (L - 8) = 0 := hRB8
  have hRL7Bit := carry_bounded r L hr.2.2.1 7 (Nat.le_of_lt h7L)
  have hRG7 : g 7 = (9 + carry r 7) % 10 + 9 := by
    have hMap7 : nextColumns r L 7 = g 7 := hRG 7 h7L
    simpa only [Nat.sub_sub, Nat.reduceAdd, hR7Named, hRB8Named,
      Nat.add_zero, Nat.reduceMod] using hMap7.symm.trans
        (folded_emission_no_overflow r L 7 h7L hr.2.2.2.1 hRFlat)
  have hG7Cases := nine_flat_outputs (g 7) (carry r 7) hRL7Bit hRG7
  have hDelay7 : extended g L (L - 7) = 0 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hG6, hGB7, Nat.reduceMod] using
      folded_delay_update g L 6 h6L hg.2.2.2.1
  have hE7 : e 7 = g 7 % 10 := by
    simpa only [hGL7, hDelay7, Nat.add_zero] using
      folded_emission_overflow g L 7 h7L hcG
  have hEB7 : b 7 = (e 7 + 1) % 10 + (e 7 + carry e (L - 7)) % 10 := by
    simpa only [Nat.add_sub_cancel, hEL7] using
      folded_emission_no_overflow e (L + 1) 7 h7Out he.2.2.2.1 hEFlat
  have hBD7 : d 7 = b 7 % 10 + (b 7 + carry b (L - 7)) % 10 := by
    simpa only [Nat.add_sub_cancel, hBL7, Nat.add_zero] using
      folded_emission_no_overflow b (L + 1) 7 h7Out hb.2.2.2.1 hBFlat
  have hEB7Bit := carry_bounded e (L + 1) he.2.2.1 (L - 7) (by omega)
  have hBB7Bit := carry_bounded b (L + 1) hb.2.2.1 (L - 7) (by omega)
  have hG7Not18 : g 7 ≠ 18 := by
    intro h18
    have hE8 : e 7 = 8 := by simpa only [h18, Nat.reduceMod] using hE7
    have hHigh := two_flat_one_zero_seven_eight_high (e 7) (b 7) (d 7)
      (carry e (L - 7)) (carry b (L - 7)) hEB7Bit hBB7Bit
      (Or.inr hE8) hEB7 hBD7
    exact (by decide : ¬ (10 ≤ 9)) (Nat.le_trans hHigh (hLow 7 h7Out))
  have hG7 : g 7 = 9 := hG7Cases.resolve_right hG7Not18
  have hRL7 : carry r 7 = 1 := nine_flat_low_one (carry r 7) hRL7Bit
    (by simpa only [hG7] using hRG7)
  have hRL8 : carry r 8 = 1 := by
    change (r 7 + carry r 7) / 10 = 1
    rw [hR7Named, hRL7]
  have hR8 : r 8 = 9 := hUpper.2.2.1
  have hUpperState : NinthUpperState u L 9 := hUpper.2.2.2.1
  have hRB9 : carry r (L - 9) = 0 := hUpperState.2.2.2.2
  have hG8 : g 8 = 9 := by
    have hMap8 : nextColumns r L 8 = g 8 := hRG 8 h8L
    simpa only [Nat.sub_sub, Nat.reduceAdd, hR8, hRL8, hRB9,
      Nat.add_zero, Nat.reduceMod, Nat.zero_add] using hMap8.symm.trans
        (folded_emission_no_overflow r L 8 h8L hr.2.2.2.1 hRFlat)
  have hStep7 := physical_terminal_neutral_nine_step g L 7 hg (by decide) h7L
    hcG hcE hcB hG6 hG7 hState7 (hLow 7 h7Out)
  have hState8 : TerminalNeutralNineState g L 8 := hStep7.2.2.2.2.2
  have hStep8 := physical_terminal_neutral_nine_step g L 8 hg (by decide) h8L
    hcG hcE hcB hG7 hG8 hState8 (hLow 8 (by omega))
  have hState9 : TerminalNeutralNineState g L 9 := hStep8.2.2.2.2.2
  have hBB9 : carry b (L - 8) = 1 := hStep8.2.2.2.2.1
  have hGL9 : carry g 9 = 0 := hState9.1
  have hGB9 : carry g (L - 9) = 1 := hState9.2.1
  have hEL9 : carry e 9 = 1 := hState9.2.2.1
  have hRL9 : carry r 9 = 1 := by
    change (r 8 + carry r 8) / 10 = 1
    rw [hR8, hRL8]
  have hUB10Bit := carry_bounded u L hu.2.2.1 (L - 10) (Nat.sub_le L 10)
  have hVB10Bit := carry_bounded v L hv.2.2.1 (L - 10) (Nat.sub_le L 10)
  have hRB10Bit := carry_bounded r L hr.2.2.1 (L - 10) (Nat.sub_le L 10)
  have hProfile10 : NinthUpperProfile 10 (v 9) (r 9)
      (carry u (L - 10)) (carry v (L - 10)) (carry r (L - 10)) := by
    simpa only [hU9] using hUpper.2.2.2.2
  have hRG9 : g 9 =
      (r 9 + 1) % 10 + (r 9 + carry r (L - 10)) % 10 := by
    have hMap9 : nextColumns r L 9 = g 9 := hRG 9 h9L
    simpa only [Nat.sub_sub, Nat.reduceAdd, hRL9] using hMap9.symm.trans
      (folded_emission_no_overflow r L 9 h9L hr.2.2.2.1 hRFlat)
  have hSmall := ten_profile_output (v 9) (r 9) (g 9)
    (carry u (L - 10)) (carry v (L - 10)) (carry r (L - 10))
    hUB10Bit hVB10Bit hRB10Bit hProfile10 hRG9
  have hGB10Bit := carry_bounded g L hg.2.2.1 (L - 10) (Nat.sub_le L 10)
  have hGReverse9 : 1 = (g 9 + carry g (L - 10)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hGB9] using
      (folded_carry_transition g L 9 h9L hg.2.2.2.1).2
  have hG9Lower : 9 ≤ g 9 := by omega
  have hG9Cases : g 9 = 9 ∨ g 9 = 10 := by
    have hUpperBound := hSmall.1
    omega
  have hDelay9 : extended g L (L - 9) = 0 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hG8, hGB9, Nat.reduceMod] using
      folded_delay_update g L 8 h8L hg.2.2.2.1
  have hE9 : e 9 = g 9 % 10 := by
    simpa only [hGL9, hDelay9, Nat.add_zero] using
      folded_emission_overflow g L 9 h9L hcG
  have hEB9 : b 9 = (e 9 + 1) % 10 + (e 9 + carry e (L - 9)) % 10 := by
    simpa only [Nat.add_sub_cancel, hEL9] using
      folded_emission_no_overflow e (L + 1) 9 h9Out he.2.2.2.1 hEFlat
  have hEB9Bit := carry_bounded e (L + 1) he.2.2.1 (L - 9) (by omega)
  have hBB9Bit := carry_bounded b (L + 1) hb.2.2.1 (L - 9) (by omega)
  have hBReverse9 : 1 = (b 9 + carry b (L - 9)) / 10 := by
    have hIndex : L + 1 - 9 = L - 8 := by omega
    simpa only [hIndex, Nat.add_sub_cancel, hBB9] using
      (folded_carry_transition b (L + 1) 9 h9Out hb.2.2.2.1).2
  have hG9Not10 : g 9 ≠ 10 := by
    intro h10
    have hEZero : e 9 = 0 := by simpa only [h10, Nat.reduceMod] using hE9
    have hBValue : b 9 = 1 + carry e (L - 9) := by
      simpa only [hEZero, Nat.zero_add, Nat.reduceAdd, Nat.reduceMod,
        Nat.mod_eq_of_lt (by omega : carry e (L - 9) < 10)] using hEB9
    exact small_zero_terminal_reverse_impossible (b 9)
      (carry e (L - 9)) (carry b (L - 9)) hEB9Bit hBB9Bit hBValue hBReverse9
  have hG9 : g 9 = 9 := hG9Cases.resolve_right hG9Not10
  have hNextReverse := hSmall.2 hG9
  have hUB10 : carry u (L - 10) = 1 := hNextReverse.1
  have hVB10 : carry v (L - 10) = 1 := hNextReverse.2
  have hUL9 : carry u 9 = 0 := hUpperState.1
  have hUL10 : carry u 10 = 1 := by
    change (u 9 + carry u 9) / 10 = 1
    rw [hU9, hUL9]
  have hQL9Bit := carry_bounded q K hq.2.2.1 9 (Nat.le_of_lt h9K)
  have hQB9Bit := carry_bounded q K hq.2.2.1 (K - 9) (Nat.sub_le K 9)
  have hQB10Bit := carry_bounded q K hq.2.2.1 (K - 10) (Nat.sub_le K 10)
  have hQReverse9 : carry q (K - 9) =
      (q 9 + carry q (K - 10)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition q K 9 h9K hq.2.2.2.1).2
  have hNormalized := two_eleven_normalized (q 9) (carry q 9)
    (carry q (K - 10)) (carry q (K - 9))
    hQ9 hQL9Bit hQB10Bit hQReverse9
  have hQL10 : carry q 10 = carry q (K - 9) := by
    change (q 9 + carry q 9) / 10 = carry q (K - 9)
    exact hNormalized.2
  have hPrevious : SevenColumn.carry (2 + 9 * carry q (K - 9))
      (carry q (K - 10)) = carry q (K - 9) := by
    simpa only [SevenColumn.carry, hNormalized.1] using hQReverse9.symm
  have hQDelay10 : extended q K (K - 10) =
      (q 9 + carry q (K - 10)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      folded_delay_update q K 9 h9K hq.2.2.2.1
  have hOutput10 : u 10 =
      SevenColumn.lowDigit (q 10) (carry q (K - 9)) +
      SevenColumn.lowDigit (2 + 9 * carry q (K - 9)) (carry q (K - 10)) := by
    have hMap10 : nextColumns q K 10 = u 10 := hQU 10 h10L
    simpa only [SevenColumn.lowDigit, hQL10, hQDelay10, hNormalized.1] using
      hMap10.symm.trans (folded_emission_overflow q K 10 h10K hcQ)
  have hUpper10 := Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
    2 (carry q (K - 9)) (u 10) (q 10) (carry q (K - 10))
    (Nat.lt_succ_of_le hQB9Bit) (Nat.lt_succ_of_le hQB10Bit)
    hPrevious hOutput10
  have hUB11Bit := carry_bounded u L hu.2.2.1 (L - 11) (Nat.sub_le L 11)
  have hVB11Bit := carry_bounded v L hv.2.2.1 (L - 11) (Nat.sub_le L 11)
  have hA : 1 = (u 10 + carry u (L - 11)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUB10] using
      (folded_carry_transition u L 10 h10L hu.2.2.2.1).2
  have hB : 1 = (v 10 + carry v (L - 11)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVB10] using
      (folded_carry_transition v L 10 h10L hv.2.2.2.1).2
  have hUL11 : carry u 11 = (u 10 + 1) / 10 := by
    change (u 10 + carry u 10) / 10 = (u 10 + 1) / 10
    rw [hUL10]
  have hAB : v 10 + 10 * ((u 10 + 1) / 10 + 1) =
      2 * u 10 + 1 + carry u (L - 11) := by
    have hBalance := next_column_no_overflow u L 10 h10L hu.2.2.2.1 hcU
    change v 10 + 10 * (carry u 11 + carry u (L - 10)) =
      2 * u 10 + carry u 10 + carry u (L - 1 - 10) at hBalance
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUL11, hUB10, hUL10] using hBalance
  have hLower10 := reverse_one_fifth_lower (u 10) (v 10)
    (carry u (L - 11)) (carry v (L - 11)) hUB11Bit hVB11Bit hA hB hAB
  have hImpossible : 14 ≤ 12 := Nat.le_trans hLower10 hUpper10.2
  exact (by decide : ¬ (14 ≤ 12)) hImpossible

theorem physical_nine_maximum_terminal_impossible
    (q u g : Nat → Nat) (K L : Nat)
    (hq : Admissible K q) (hu : Admissible L u) (hg : Admissible L g)
    (hLK : L = K + 1) (hL : 12 ≤ L)
    (hQU : ∀ i, i < L → nextColumns q K i = u i)
    (hcQ : carry q K = 1)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hcG : carry g L = 1)
    (hcE : carry (nextColumns g L) (L + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g L) (L + 1)) (L + 1) = 0)
    (hRG : ∀ i, i < L →
      nextColumns (nextColumns (nextColumns u L) L) L i = g i)
    (hTerminal : NineFourSixthPorts g L)
    (hG6 : g 6 = 9)
    (hR7 : nextColumns (nextColumns u L) L 7 = 9)
    (hRB8 : carry (nextColumns (nextColumns u L) L) (L - 8) = 0)
    (hUpper : NineUpperNinthPorts u L)
    (hQ8 : q 8 = 8) (hQ9 : q 9 = 11) (hU9 : u 9 = 10)
    (hLow : ∀ i, i < L + 1 →
      nextColumns (nextColumns (nextColumns g L) (L + 1)) (L + 1) i ≤ 9) :
    False := by
  have _ : q 8 = 8 := hQ8
  exact physical_nine_ten_terminal_impossible q u g K L hq hu hg hLK hL hQU hcQ hcU hcV hcR hcG hcE hcB hRG hTerminal hG6 hR7 hRB8 hUpper (Or.inr hQ9) hU9 hLow

#print axioms physical_nine_ten_terminal_impossible
#print axioms physical_nine_maximum_terminal_impossible
end P196.Direct196Nongrowth.Earlier000NineThirteenFifteenGlobalPhysical
