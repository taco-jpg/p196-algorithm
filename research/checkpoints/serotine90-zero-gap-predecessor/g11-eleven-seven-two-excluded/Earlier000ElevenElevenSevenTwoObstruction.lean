import P196.Direct196Nongrowth.Earlier000ElevenElevenSixthPorts
import P196.Direct196Nongrowth.Earlier000GeneralGrowingNineTail

/-! SOURCE_ONLY_UNCOMPILED.
On the retained G3=11,G4=11,G5=7 branch, G6=2 forces the SAME Q6=9
seed with lowQ7=1, reverseQ7=reverseU7=0. Consume the existing
general growing-nine-tail obstruction at start6; no recurrence is copied. -/
namespace P196.Direct196Nongrowth.Earlier000ElevenElevenSevenTwoObstruction

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.Earlier000ElevenElevenSixthPorts
open P196.Direct196Nongrowth.Earlier000GeneralGrowingNineTail

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

private theorem seven_selected
    (u : Nat → Nat) (L : Nat) (h : ElevenElevenSixthCases u L 7) :
    let v := nextColumns u L
    let r := nextColumns v L
    u 5 = 5 ∧ v 5 = 11 ∧ r 5 = 3 ∧
    carry u (L - 6) = 0 ∧ carry v (L - 6) = 1 ∧ carry r (L - 6) = 0 := by
  rcases h with hSeven | hSixteen
  · exact hSeven.2
  · exact ((by decide : (7 : Nat) ≠ 16) hSixteen.1).elim

private theorem low_five_zero (x : Nat) (hx : x ≤ 1) :
    (5 + x) / 10 = 0 := by omega

private theorem low_eleven_one (x : Nat) (hx : x ≤ 1) :
    (11 + x) / 10 = 1 := by omega

private theorem low_three_zero (x : Nat) (hx : x ≤ 1) :
    (3 + x) / 10 = 0 := by omega

private theorem next_two_seed
    (a b c x y z : Nat) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hA : 0 = (a + x) / 10)
    (hB : 1 = (b + y) / 10)
    (hC : 0 = (c + z) / 10)
    (hAB : b = a % 10 + (a + x) % 10)
    (hBC : c = (b + 1) % 10 + (b + y) % 10)
    (hCG : 2 = c % 10 + (c + z) % 10) :
    a = 5 ∧ b = 10 ∧ c = 1 ∧ x = 0 ∧ y = 0 ∧ z = 0 := by
  have hABLinear : b = 2 * a + x := by omega
  have hCGLinear : 2 = 2 * c + z := by omega
  have hC1 : c = 1 := by omega
  have hZ0 : z = 0 := by omega
  have hB10 : 10 ≤ b := by
    by_cases hB9 : b = 9
    · have hY1 : y = 1 := by omega
      have hC0 : c = 0 := by
        simpa only [hB9, hY1, Nat.reduceAdd, Nat.reduceMod] using hBC
      omega
    · omega
  have hB18 : b ≤ 18 := by omega
  have hBCLinear : c + 20 = 2 * b + 1 + y := by omega
  exact ⟨by omega, by omega, hC1, by omega, by omega, hZ0⟩

/-- Keep the supplied sixth profile and expose the new SAME seventh seed. -/
theorem physical_seven_two_next_seed
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 7 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hSixth : ElevenElevenSixthCases u L 7)
    (hG6 : nextColumns (nextColumns (nextColumns u L) L) L 6 = 2) :
    let v := nextColumns u L
    let r := nextColumns v L
    ElevenElevenSixthCases u L 7 ∧
    u 6 = 5 ∧ v 6 = 10 ∧ r 6 = 1 ∧
    carry u (L - 7) = 0 ∧ carry v (L - 7) = 0 ∧ carry r (L - 7) = 0 := by
  have hSaved := hSixth
  let v := nextColumns u L
  let r := nextColumns v L
  have hcV0 : carry v L = 0 := hcV
  have hcR0 : carry r L = 0 := hcR
  have hv : Admissible L v := by
    simpa only [nextWidth, hcU, if_true] using admissible_next u L hu
  have hr : Admissible L r := by
    simpa only [nextWidth, hcV0, if_true] using admissible_next v L hv
  obtain ⟨hU5, hV5Raw, hR5Raw, hBU6, hBV6Raw, hBR6Raw⟩ := seven_selected u L hSixth
  have hV5 : v 5 = 11 := hV5Raw
  have hR5 : r 5 = 3 := hR5Raw
  have hBV6 : carry v (L - 6) = 1 := hBV6Raw
  have hBR6 : carry r (L - 6) = 0 := hBR6Raw
  have h5L : 5 ≤ L := Nat.le_trans (by decide : 5 ≤ 7) hL
  have hi : 6 < L := Nat.lt_of_lt_of_le (by decide : 6 < 7) hL
  have hUL6 : carry u 6 = 0 := by
    change (u 5 + carry u 5) / 10 = 0
    rw [hU5]
    exact low_five_zero _ (carry_bounded u L hu.2.2.1 5 h5L)
  have hVL6 : carry v 6 = 1 := by
    change (v 5 + carry v 5) / 10 = 1
    rw [hV5]
    exact low_eleven_one _ (carry_bounded v L hv.2.2.1 5 h5L)
  have hRL6 : carry r 6 = 0 := by
    change (r 5 + carry r 5) / 10 = 0
    rw [hR5]
    exact low_three_zero _ (carry_bounded r L hr.2.2.1 5 h5L)
  have hA6 : 0 = (u 6 + carry u (L - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hBU6] using
      (folded_carry_transition u L 6 hi hu.2.2.2.1).2
  have hB6 : 1 = (v 6 + carry v (L - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hBV6] using
      (folded_carry_transition v L 6 hi hv.2.2.2.1).2
  have hC6 : 0 = (r 6 + carry r (L - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hBR6] using
      (folded_carry_transition r L 6 hi hr.2.2.2.1).2
  have hAB6 : v 6 = u 6 % 10 + (u 6 + carry u (L - 7)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUL6, Nat.add_zero] using
      folded_emission_no_overflow u L 6 hi hu.2.2.2.1 hcU
  have hBC6 : r 6 = (v 6 + 1) % 10 + (v 6 + carry v (L - 7)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVL6] using
      folded_emission_no_overflow v L 6 hi hv.2.2.2.1 hcV0
  have hRawG6 : nextColumns r L 6 = 2 := hG6
  have hCG6 : 2 = r 6 % 10 + (r 6 + carry r (L - 7)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hRL6, Nat.add_zero, hRawG6] using
      folded_emission_no_overflow r L 6 hi hr.2.2.2.1 hcR0
  have hSeed := next_two_seed (u 6) (v 6) (r 6)
    (carry u (L - 7)) (carry v (L - 7)) (carry r (L - 7))
    (carry_bounded u L hu.2.2.1 (L - 7) (Nat.sub_le L 7))
    (carry_bounded v L hv.2.2.1 (L - 7) (Nat.sub_le L 7))
    (carry_bounded r L hr.2.2.1 (L - 7) (Nat.sub_le L 7))
    hA6 hB6 hC6 hAB6 hBC6 hCG6
  exact ⟨hSaved, hSeed⟩

private theorem fifteen_growing_five
    (a x A : Nat) (hA : A ≤ 1)
    (hBack : A = (a + x) / 10)
    (hEmit : 5 = (a + 1) % 10 + (15 + A) % 10) :
    a = 9 ∧ A = 0 ∧ x = 0 := by
  have hDelay : (15 + A) % 10 = 5 + A := by omega
  have hA0 : A = 0 := by omega
  have hA9 : a = 9 := by omega
  exact ⟨hA9, hA0, by omega⟩

/-- The SAME retained Q history makes the G5=7,G6=2 branch impossible.
The existing general nine-tail theorem is called at the original index6. -/
theorem physical_eleven_eleven_seven_two_impossible
    (s q u : Nat → Nat) (J K L : Nat)
    (hq : Admissible K q) (hu : Admissible L u) (hK : 7 ≤ K)
    (hAncestor : ElevenElevenAncestorSixth s q u J K L)
    (hSixth : ElevenElevenSixthCases u L 7)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hG6 : nextColumns (nextColumns (nextColumns u L) L) L 6 = 2) : False := by
  obtain ⟨hHistory, _hOldPorts, _hS4, _hQ4, _hS5,
    _hSBack5, _hQBack5, _hSLow6, hQLow6, hCases⟩ := hAncestor
  obtain ⟨_hK3, _hJ3, hLK, _hKJ, hMapQ, _hMapS,
    _hIterWidth, _hIterMap, hQ, _hS⟩ := hHistory
  have hL7 : 7 ≤ L := by
    rw [hLK]
    exact Nat.le_trans hK (Nat.le_succ K)
  obtain ⟨_hSavedSixth, hU6, _hV6, _hR6, hUBack7, _hVBack7, _hRBack7⟩ :=
    physical_seven_two_next_seed u L hu hL7 hcU hcV hcR hSixth hG6
  have hU5 : u 5 = 5 := (seven_selected u L hSixth).1
  have hQ5 : q 5 = 15 := by
    rcases hCases with hFive | hSix
    · exact hFive.2.1
    · exact ((by decide : (5 : Nat) ≠ 6) (hU5.symm.trans hSix.1)).elim
  have hQGrow : carry q K = 1 := hQ.1
  have hQHead : q 0 = 10 := hQ.2.2.1
  have h5K : 5 < K := Nat.lt_of_lt_of_le (by decide : 5 < 7) hK
  have h6K : 6 < K := Nat.lt_of_lt_of_le (by decide : 6 < 7) hK
  have h6L : 6 < L := Nat.lt_of_lt_of_le (by decide : 6 < 7) hL7
  have hDelay5 : extended q K (K - 6) =
      (15 + carry q (K - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hQ5] using
      folded_delay_update q K 5 h5K hq.2.2.2.1
  have hQBack6 : carry q (K - 6) = (q 6 + carry q (K - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition q K 6 h6K hq.2.2.2.1).2
  have hMapQ6 : nextColumns q K 6 = u 6 := hMapQ 6 h6L
  have hEmitQ6 : 5 = (q 6 + 1) % 10 + (15 + carry q (K - 6)) % 10 := by
    have hEmit := folded_emission_overflow q K 6 h6K hQGrow
    simpa only [hU6, hQLow6, hDelay5] using hMapQ6.symm.trans hEmit
  obtain ⟨hQ6, _hBackQ6, hQBack7⟩ :=
    fifteen_growing_five (q 6) (carry q (K - 7)) (carry q (K - 6))
      (carry_bounded q K hq.2.2.1 (K - 6) (Nat.sub_le K 6))
      hQBack6 hEmitQ6
  have hQLow7 : carry q 7 = 1 := by
    change (q 6 + carry q 6) / 10 = 1
    rw [hQ6, hQLow6]
  have hHead : q 0 ≠ 9 := by
    intro hHeadNine
    exact (by decide : (10 : Nat) ≠ 9) (hQHead.symm.trans hHeadNine)
  exact growing_nine_tail_from_index q u K L 6 hq hu hLK h6K hQGrow hMapQ
    hHead hQ6 hQLow7 hQBack7 hUBack7

#print axioms physical_seven_two_next_seed
#print axioms physical_eleven_eleven_seven_two_impossible
end P196.Direct196Nongrowth.Earlier000ElevenElevenSevenTwoObstruction
