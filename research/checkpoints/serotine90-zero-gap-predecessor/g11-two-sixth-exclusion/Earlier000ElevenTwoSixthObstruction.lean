import P196.Direct196Nongrowth.Earlier000TenElevenFifth
import P196.Direct196Nongrowth.Earlier000TenElevenAncestorFifth
import P196.Direct196Nongrowth.TerminalElevenGlobalFifth

/-! SOURCE_ONLY_UNCOMPILED.
The SAME Q -> U history supplies a sixth-column lower bound when U4=12.
The G11/G4=2 profile then forces G5=17 or18, which is incompatible with
the already retained terminal fifth ports. No generic inverse is reproved. -/
namespace P196.Direct196Nongrowth.Earlier000ElevenTwoSixthObstruction

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.Earlier000TenElevenFifth
open P196.Direct196Nongrowth.Earlier000TenElevenAncestorFifth
open P196.Direct196Nongrowth.TerminalElevenGlobalFifth

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

private theorem twelve_ancestor_ports
    (a q s x y z low : Nat)
    (h : TenElevenAncestorCases a q s x y z low) (ha : a = 12) :
    q = 9 + 9 * low ∧ x = low := by
  rcases h with h9 | h10 | h11 | h12 | h13
  · have hA := h9.1
    omega
  · have hA := h10.1
    omega
  · have hA := h11.1
    omega
  · rcases h12.2 with hNine | hEighteen
    · obtain ⟨hq, _hs, hx, _hy, _hz, hLow⟩ := hNine
      exact ⟨by omega, by omega⟩
    · obtain ⟨hq, _hs, hx, _hz, hLow⟩ := hEighteen
      exact ⟨by omega, by omega⟩
  · have hA := h13.1
    omega

/-- Retain both complete ancestor inputs. The new bound uses the existing
A=9 growing-output theorem on their SAME supplied U row. -/
theorem twelve_output_sixth_lower
    (s q u : Nat → Nat) (J K L : Nat)
    (hq : Admissible K q) (hK : 6 ≤ K)
    (hHistory : AncestorHistory s q u J K L)
    (hPorts : TenElevenAncestorFifth s q u J K)
    (hU4 : u 4 = 12) :
    AncestorHistory s q u J K L ∧
    TenElevenAncestorFifth s q u J K ∧ 8 ≤ u 5 := by
  have hSavedHistory := hHistory
  have hSavedPorts := hPorts
  obtain ⟨_hS3, _hQ3, _hSLow4, _hQLow4, _hSBack4, _hSLow5,
    hQBack, _hFlat, _hEmit, hCases, _hHigh⟩ := hPorts
  obtain ⟨hQ4, hBackSame⟩ := twelve_ancestor_ports
    (u 4) (q 4) (s 4) (carry q (K - 4)) (carry q (K - 5))
    (carry s (J - 5)) (carry q 5) hCases hU4
  obtain ⟨_hK3, _hJ3, hLK, _hKJ, hMapQ, _hMapS,
    _hIterSQ, _hWholeSQ, hQ, _hS⟩ := hHistory
  have h4K : 4 < K := Nat.lt_of_lt_of_le (by decide : 4 < 6) hK
  have h5K : 5 < K := Nat.lt_of_lt_of_le (by decide : 5 < 6) hK
  have h5L : 5 < L := by
    rw [hLK]
    exact Nat.lt_trans h5K (Nat.lt_succ_self K)
  have hLowBit := carry_bounded q K hq.2.2.1 5 (Nat.le_of_lt h5K)
  have hBackBit := carry_bounded q K hq.2.2.1 (K - 5) (Nat.sub_le K 5)
  have hDelay : extended q K (K - 5) = (q 4 + carry q (K - 5)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      folded_delay_update q K 4 h4K hq.2.2.2.1
  have hEmit : u 5 =
      (q 5 + carry q 5) % 10 + (q 4 + carry q (K - 5)) % 10 := by
    simpa only [hDelay, hMapQ 5 h5L] using
      folded_emission_overflow q K 5 h5K hQ.1
  have hPrev : SevenColumn.carry (9 + 9 * carry q 5) (carry q (K - 5)) =
      carry q 5 := by
    change (9 + 9 * carry q 5 + carry q (K - 5)) / 10 = carry q 5
    rw [← hQ4]
    exact hQBack.symm.trans hBackSame
  have hValue : u 5 = SevenColumn.lowDigit (q 5) (carry q 5) +
      SevenColumn.lowDigit (9 + 9 * carry q 5) (carry q (K - 5)) := by
    simpa only [SevenColumn.lowDigit, hQ4] using hEmit
  have hBound := Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
    9 (carry q 5) (u 5) (q 5) (carry q (K - 5))
    (Nat.lt_of_le_of_lt hLowBit (by decide : 1 < 2))
    (Nat.lt_of_le_of_lt hBackBit (by decide : 1 < 2)) hPrev hValue
  exact ⟨hSavedHistory, hSavedPorts, Nat.le_of_succ_le_succ hBound.1⟩

private theorem fifth_two_ports
    (a b c x y z : Nat) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hAB : b + 20 = 2 * a + 1 + x)
    (hBC : c = 2 * b + y) (hCG : 22 = 2 * c + 1 + z) :
    a = 12 ∧ b = 5 ∧ c = 10 ∧ x = 0 ∧ y = 0 ∧ z = 1 := by
  omega

private theorem sixth_two_core
    (a b c g x y z : Nat)
    (ha : 8 ≤ a) (_hx : x ≤ 1) (_hy : y ≤ 1) (hz : z ≤ 1)
    (hA : 0 = (a + x) / 10) (hB : 0 = (b + y) / 10)
    (hAB : b = (a + 1) % 10 + (a + x) % 10)
    (hBC : c = b % 10 + (b + y) % 10)
    (hCG : g = (c + 1) % 10 + (c + z) % 10) :
    a = 9 ∧ b = 9 ∧ c = 18 ∧ x = 0 ∧ y = 0 ∧
    g = 17 + z ∧ (17 ≤ g ∧ g ≤ 18) := by
  have hCases : a = 8 ∨ a = 9 := by omega
  rcases hCases with hEight | hNine
  · subst a
    have hAFirst : (8 + 1) % 10 = 9 := by decide
    rw [hAFirst] at hAB
    omega
  · subst a
    have hX : x = 0 := by omega
    subst x
    simp only [Nat.reduceAdd, Nat.reduceMod] at hAB
    subst b
    have hY : y = 0 := by omega
    subst y
    simp only [Nat.reduceAdd, Nat.reduceMod] at hBC
    subst c
    simp only [Nat.reduceAdd, Nat.reduceMod] at hCG
    exact ⟨rfl, rfl, rfl, rfl, rfl, by omega, ⟨by omega, by omega⟩⟩

/-- The whole old fifth result is retained. Its conditional SAME U lower
bound is derived from the retained history by the actual consumer. -/
theorem physical_eleven_two_sixth
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 6 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hF : TenElevenFifthResult u L 11 2)
    (hLower : u 4 = 12 → 8 ≤ u 5) :
    let v := nextColumns u L
    let r := nextColumns v L
    TenElevenFifthResult u L 11 2 ∧ u 4 = 12 ∧
    u 5 = 9 ∧ v 5 = 9 ∧ r 5 = 18 ∧
    carry u (L - 6) = 0 ∧ carry v (L - 6) = 0 ∧
    nextColumns r L 5 = 17 + carry r (L - 6) ∧
    (17 ≤ nextColumns r L 5 ∧ nextColumns r L 5 ≤ 18) := by
  have hSaved := hF
  let v := nextColumns u L
  let r := nextColumns v L
  have hcV0 : carry v L = 0 := hcV
  have hcR0 : carry r L = 0 := hcR
  have hv : Admissible L v := by
    simpa only [nextWidth, hcU, if_true] using admissible_next u L hu
  have hr : Admissible L r := by
    simpa only [nextWidth, hcV0, if_true] using admissible_next v L hv
  obtain ⟨_hU3, _hV3, _hR3, _hBackU4, _hBackV4, _hBackR4,
    _hLowU4, _hLowV4, _hLowR4, hLowU5, hLowV5, _hRange,
    _hVBound, _hRBound, _hA, _hB, _hC, hAB4, hBC4, hCG4, _hTen, hEleven⟩ := hF
  have hLowR5 : carry r 5 = 1 := (hEleven rfl).2.2
  have hCG22 : 22 = 2 * r 4 + 1 + carry r (L - 5) := by
    simpa only [hLowR5, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] using hCG4
  obtain ⟨hU4, _hV4, _hR4, hBackU5, hBackV5, _hBackR5⟩ :=
    fifth_two_ports (u 4) (v 4) (r 4)
      (carry u (L - 5)) (carry v (L - 5)) (carry r (L - 5))
      (carry_bounded u L hu.2.2.1 (L - 5) (Nat.sub_le L 5))
      (carry_bounded v L hv.2.2.1 (L - 5) (Nat.sub_le L 5))
      (carry_bounded r L hr.2.2.1 (L - 5) (Nat.sub_le L 5))
      hAB4 hBC4 hCG22
  have hi : 5 < L := Nat.lt_of_lt_of_le (by decide : 5 < 6) hL
  have hA5 : 0 = (u 5 + carry u (L - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hBackU5] using
      (folded_carry_transition u L 5 hi hu.2.2.2.1).2
  have hB5 : 0 = (v 5 + carry v (L - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hBackV5] using
      (folded_carry_transition v L 5 hi hv.2.2.2.1).2
  have hAB5 : v 5 =
      (u 5 + 1) % 10 + (u 5 + carry u (L - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hLowU5] using
      folded_emission_no_overflow u L 5 hi hu.2.2.2.1 hcU
  have hBC5 : r 5 = v 5 % 10 + (v 5 + carry v (L - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hLowV5, Nat.add_zero] using
      folded_emission_no_overflow v L 5 hi hv.2.2.2.1 hcV0
  have hCG5 : nextColumns r L 5 =
      (r 5 + 1) % 10 + (r 5 + carry r (L - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hLowR5] using
      folded_emission_no_overflow r L 5 hi hr.2.2.2.1 hcR0
  have hSixth := sixth_two_core (u 5) (v 5) (r 5) (nextColumns r L 5)
    (carry u (L - 6)) (carry v (L - 6)) (carry r (L - 6))
    (hLower hU4)
    (carry_bounded u L hu.2.2.1 (L - 6) (Nat.sub_le L 6))
    (carry_bounded v L hv.2.2.1 (L - 6) (Nat.sub_le L 6))
    (carry_bounded r L hr.2.2.1 (L - 6) (Nat.sub_le L 6))
    hA5 hB5 hAB5 hBC5 hCG5
  exact ⟨hSaved, hU4, hSixth⟩

private theorem seventeen_reverse (g x : Nat) (hLo : 17 ≤ g) (hHi : g ≤ 18)
    (hx : x ≤ 1) : (g + x) / 10 = 1 := by omega

private theorem succ_sub_five (N : Nat) : N + 1 - 5 = N - 4 := by omega

private theorem terminal_two_contradiction
    (g e b y z : Nat) (hLo : 17 ≤ g) (hHi : g ≤ 18)
    (hy : y ≤ 1) (hz : z ≤ 1)
    (hE : e = g % 10 + 3)
    (hB : b = e % 10 + (e + y) % 10)
    (hReverse : 1 = (b + z) / 10) : False := by
  have hCases : g = 17 ∨ g = 18 := by omega
  rcases hCases with rfl | rfl
  all_goals simp only [Nat.reduceMod, Nat.reduceAdd] at hE
  all_goals subst e
  all_goals simp only [Nat.reduceMod] at hB
  all_goals omega

/-- The retained terminal G4=2 profile cannot coexist with the SAME
G5 in [17,18]. Only its existing reflected-B5 port is needed. -/
theorem terminal_eleven_two_sixth_impossible
    (g d : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 6 ≤ N)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hOld : ElevenGlobalFifthResult g d N)
    (hG4 : g 4 = 2) (hG5 : 17 ≤ g 5 ∧ g 5 ≤ 18) : False := by
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  have hEFlat : carry e (N + 1) = 0 := hcE
  have he : Admissible (N + 1) e := by
    simpa only [nextWidth, hcG, Nat.one_ne_zero, if_false] using
      admissible_next g N hg
  have hb : Admissible (N + 1) b := by
    simpa only [nextWidth, hEFlat, if_true] using admissible_next e (N + 1) he
  obtain ⟨hLowG4, _hGBack3, _hE3, hLowE4, _hLowB4,
    _hReverseG4, _hEmitE4, _hReverseE4, _hEmitB4, _hReverseB4,
    _hEmitD4, hScalars, _hD3⟩ := hOld
  have hSelected := hScalars.2.2.2.2.2.1 (Or.inl hG4)
  have hE4 : e 4 = 4 := hSelected.2.2.1
  have hBBack5 : carry b (N - 4) = 1 := hSelected.2.1
  have h4N : 4 < N := Nat.lt_of_lt_of_le (by decide : 4 < 6) hN
  have h5N : 5 < N := Nat.lt_of_lt_of_le (by decide : 5 < 6) hN
  have h5Next : 5 < N + 1 := Nat.lt_trans h5N (Nat.lt_succ_self N)
  have hLowG5 : carry g 5 = 0 := by
    change (g 4 + carry g 4) / 10 = 0
    rw [hG4, hLowG4]
  have hLowE5 : carry e 5 = 0 := by
    change (e 4 + carry e 4) / 10 = 0
    rw [hE4, hLowE4]
  have hBackG5 : carry g (N - 5) = 1 := by
    have hEq : carry g (N - 5) = (g 5 + carry g (N - 6)) / 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd] using
        (folded_carry_transition g N 5 h5N hg.2.2.2.1).2
    exact hEq.trans (seventeen_reverse (g 5) (carry g (N - 6)) hG5.1 hG5.2
      (carry_bounded g N hg.2.2.1 (N - 6) (Nat.sub_le N 6)))
  have hDelay : extended g N (N - 5) = 3 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, Nat.reduceMod, hG4, hBackG5] using
      folded_delay_update g N 4 h4N hg.2.2.2.1
  have hEmitE5 : e 5 = g 5 % 10 + 3 := by
    simpa only [hDelay, hLowG5, Nat.add_zero] using
      folded_emission_overflow g N 5 h5N hcG
  have hEmitB5 : b 5 = e 5 % 10 + (e 5 + carry e (N - 5)) % 10 := by
    simpa only [Nat.add_sub_cancel, hLowE5, Nat.add_zero] using
      folded_emission_no_overflow e (N + 1) 5 h5Next he.2.2.2.1 hEFlat
  have hReverseB5 : 1 = (b 5 + carry b (N - 5)) / 10 := by
    simpa only [succ_sub_five, Nat.add_sub_cancel, hBBack5] using
      (folded_carry_transition b (N + 1) 5 h5Next hb.2.2.2.1).2
  exact terminal_two_contradiction (g 5) (e 5) (b 5)
    (carry e (N - 5)) (carry b (N - 5)) hG5.1 hG5.2
    (carry_bounded e (N + 1) he.2.2.1 (N - 5)
      (Nat.le_trans (Nat.sub_le N 5) (Nat.le_succ N)))
    (carry_bounded b (N + 1) hb.2.2.1 (N - 5)
      (Nat.le_trans (Nat.sub_le N 5) (Nat.le_succ N)))
    hEmitE5 hEmitB5 hReverseB5

#print axioms twelve_output_sixth_lower
#print axioms physical_eleven_two_sixth
#print axioms terminal_eleven_two_sixth_impossible
end P196.Direct196Nongrowth.Earlier000ElevenTwoSixthObstruction
