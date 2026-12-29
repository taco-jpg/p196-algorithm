import Lean
import P196.Direct196Nongrowth.Earlier000NineFollowingFourth
import P196.Direct196Nongrowth.Earlier000NineThirteenAncestorFifth

/-! SOURCE_ONLY_UNCOMPILED.
Use the SAME output9 exit and its existing matched ancestors. U4=7
forces U5>=5; the original B->S bounds then exclude S5=9 in both
matched seven branches. No actual terminal-column premise is added. -/
namespace P196.Direct196Nongrowth.Earlier000NineThirteenSevenSixth

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.TerminalElevenNineThirdScalar
open P196.Direct196Nongrowth.Earlier000NeutralFlatSpatial
open P196.Direct196Nongrowth.Earlier000NeutralFlatExitStates
open P196.Direct196Nongrowth.Earlier000NineFollowingFourth
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.Earlier000NineThirteenAncestorFifth

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

macro "savedNineFollowing[" n:ident "]" : term => do
  let supplier := `P196.Direct196Nongrowth.Earlier000NineFollowingFourth
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩

private theorem seven_zero_profile
    (c g y z : Nat) (hy : y ≤ 1) (hz : z ≤ 1)
    (hC : c = 15 % 10 + (15 + y) % 10)
    (hG : g = (c + 1) % 10 + (c + z) % 10) (hLower : 4 ≤ g) :
    c = 11 ∧ y = 1 ∧ z = 1 := by
  rcases bit_cases y hy with rfl | rfl
  all_goals simp only [Nat.reduceAdd, Nat.reduceMod] at hC
  all_goals subst c
  all_goals rcases bit_cases z hz with rfl | rfl
  all_goals simp only [Nat.reduceAdd, Nat.reduceMod] at hG
  all_goals subst g
  all_goals simp_all

private theorem small_sixth_impossible
    (a b c x y z : Nat) (ha : a ≤ 4)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hB : 1 = (b + y) / 10) (hC : 1 = (c + z) / 10)
    (hAB : b = a % 10 + (a + x) % 10)
    (hBC : c = (b + 1) % 10 + (b + y) % 10) : False := by
  have hAM : a % 10 = a := Nat.mod_eq_of_lt (by omega)
  have hAX : (a + x) % 10 = a + x := Nat.mod_eq_of_lt (by omega)
  rw [hAM, hAX] at hAB
  have hBNine : b = 9 := by omega
  have hYOne : y = 1 := by omega
  have hCZero : c = 0 := by
    simpa only [hBNine, hYOne, Nat.reduceAdd, Nat.reduceMod] using hBC
  rw [hCZero] at hC
  omega

/-- The original output9 U3=13 exit with U4=7 cannot have U5<=4. -/
theorem physical_thirteen_seven_sixth_lower
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 6 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hState : NeutralFlatState u L 3) (hU3 : u 3 = 13)
    (hG3 : nextColumns (nextColumns (nextColumns u L) L) L 3 = 9)
    (hG4 : 4 ≤ nextColumns (nextColumns (nextColumns u L) L) L 4)
    (hU4 : u 4 = 7) : 5 ≤ u 5 := by
  by_cases hSmall : u 5 ≤ 4
  · let v := nextColumns u L
    let r := nextColumns v L
    have hVFlat : carry v L = 0 := hcV
    have hRFlat : carry r L = 0 := hcR
    have hv : Admissible L v := by
      simpa only [nextWidth, hcU, if_true] using admissible_next u L hu
    have hr : Admissible L r := by
      simpa only [nextWidth, hVFlat, if_true] using admissible_next v L hv
    have h3L : 3 < L := Nat.lt_of_lt_of_le (by decide : 3 < 6) hL
    have h4L : 4 < L := Nat.lt_of_lt_of_le (by decide : 4 < 6) hL
    have h5L : 5 < L := Nat.lt_of_lt_of_le (by decide : 5 < 6) hL
    have hExit : u 3 ≠ 9 := by
      intro h9
      exact (by decide : (13 : Nat) ≠ 9) (hU3.symm.trans h9)
    have hExisting := neutral_flat_output_nine_exit
      u L 3 hu h3L hcU hcV hcR hState hExit hG3
    have hPorts : OutputNineExitPorts (u 3) (v 3) (r 3)
        (carry u 4) (carry v 4) (carry r 4)
        (carry u (L - 4)) (carry v (L - 4)) (carry r (L - 4)) :=
      hExisting.2.2
    obtain ⟨hULow4, hVLow4, hRLow4, _hUBack4, _hVBack4, _hRBack4⟩ :=
      savedNineFollowing[thirteen_exit_ports]
        (u 3) (v 3) (r 3) (carry u 4) (carry v 4) (carry r 4)
        (carry u (L - 4)) (carry v (L - 4)) (carry r (L - 4)) hPorts hU3
    have hUInner := carry_bounded u L hu.2.2.1 (L - 6) (Nat.sub_le L 6)
    have hUReverse5 : carry u (L - 5) =
        (u 5 + carry u (L - 6)) / 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd] using
        (folded_carry_transition u L 5 h5L hu.2.2.2.1).2
    have hUBack5 : carry u (L - 5) = 0 := by
      rw [hUReverse5]
      exact Nat.div_eq_of_lt (Nat.lt_of_le_of_lt
        (Nat.add_le_add hSmall hUInner) (by decide : 4 + 1 < 10))
    have hV4 : v 4 = 15 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd, hULow4, hU4, hUBack5,
        Nat.add_zero, Nat.reduceMod] using
        folded_emission_no_overflow u L 4 h4L hu.2.2.2.1 hcU
    have hVR4 : r 4 = 15 % 10 + (15 + carry v (L - 5)) % 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd, hVLow4, hV4, Nat.add_zero] using
        folded_emission_no_overflow v L 4 h4L hv.2.2.2.1 hVFlat
    have hRG4 : nextColumns r L 4 =
        (r 4 + 1) % 10 + (r 4 + carry r (L - 5)) % 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd, hRLow4] using
        folded_emission_no_overflow r L 4 h4L hr.2.2.2.1 hRFlat
    obtain ⟨_hR4, hVBack5, hRBack5⟩ := seven_zero_profile
      (r 4) (nextColumns r L 4) (carry v (L - 5)) (carry r (L - 5))
      (carry_bounded v L hv.2.2.1 (L - 5) (Nat.sub_le L 5))
      (carry_bounded r L hr.2.2.1 (L - 5) (Nat.sub_le L 5)) hVR4 hRG4 hG4
    have hULow5 : carry u 5 = 0 := by
      change (u 4 + carry u 4) / 10 = 0
      rw [hU4, hULow4]
    have hVLow5 : carry v 5 = 1 := by
      change (v 4 + carry v 4) / 10 = 1
      rw [hV4, hVLow4]
    have hVReverse5 : 1 = (v 5 + carry v (L - 6)) / 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd, hVBack5] using
        (folded_carry_transition v L 5 h5L hv.2.2.2.1).2
    have hRReverse5 : 1 = (r 5 + carry r (L - 6)) / 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd, hRBack5] using
        (folded_carry_transition r L 5 h5L hr.2.2.2.1).2
    have hUV5 : v 5 = u 5 % 10 + (u 5 + carry u (L - 6)) % 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd, hULow5, Nat.add_zero] using
        folded_emission_no_overflow u L 5 h5L hu.2.2.2.1 hcU
    have hVR5 : r 5 = (v 5 + 1) % 10 + (v 5 + carry v (L - 6)) % 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd, hVLow5] using
        folded_emission_no_overflow v L 5 h5L hv.2.2.2.1 hVFlat
    exact False.elim (small_sixth_impossible
      (u 5) (v 5) (r 5) (carry u (L - 6)) (carry v (L - 6)) (carry r (L - 6))
      hSmall hUInner
      (carry_bounded v L hv.2.2.1 (L - 6) (Nat.sub_le L 6))
      (carry_bounded r L hr.2.2.1 (L - 6) (Nat.sub_le L 6))
      hVReverse5 hRReverse5 hUV5 hVR5)
  · exact Nat.lt_of_not_ge hSmall

private theorem matched_nine_small
    (q4 low back q5 z x y a : Nat)
    (hCase : (q4 = 4 ∧ low = 0 ∧ back = 1) ∨
      (q4 = 13 ∧ low = 1 ∧ back = 0))
    (hx : x ≤ 1) (hy : y ≤ 1)
    (hSBack : back = (9 + x) / 10)
    (hQEmit : q5 = (9 + 1) % 10 + (9 + x) % 10)
    (hQBack : z = (q5 + y) / 10)
    (hUEmit : a = (q5 + low) % 10 + (q4 + z) % 10) : a ≤ 4 := by
  rcases hCase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals rcases bit_cases x hx with rfl | rfl
  all_goals simp only [Nat.reduceAdd, Nat.reduceMod] at hQEmit
  all_goals subst q5
  all_goals rcases bit_cases y hy with rfl | rfl
  all_goals simp only [Nat.reduceAdd, Nat.reduceDiv] at hQBack
  all_goals subst z
  all_goals simp only [Nat.reduceAdd, Nat.reduceMod] at hUEmit
  all_goals subst a
  all_goals simp_all

private theorem eleven_bounds
    (a x : Nat) (hx : x ≤ 1) (hBack : 1 = (a + x) / 10)
    (hTop : a ≤ 12) (hNine : a ≠ 9) : 10 ≤ a ∧ a ≤ 12 := by omega

private theorem sixteen_bounds
    (a x : Nat) (hx : x ≤ 1) (hBack : 0 = (a + x) / 10)
    (hLow : 16 ≤ a + 10) (hNine : a ≠ 9) : 6 ≤ a ∧ a ≤ 8 := by omega

def SevenSixthAncestorBounds (s q u : Nat → Nat) : Prop :=
  u 4 = 7 →
    5 ≤ u 5 ∧
    ((q 4 = 4 ∧ s 4 = 11 ∧ 10 ≤ s 5 ∧ s 5 ≤ 12) ∨
     (q 4 = 13 ∧ s 4 = 16 ∧ 6 ≤ s 5 ∧ s 5 ≤ 8))

/-- Intersect SAME growing-source bounds with the upper U5>=5 consequence.
All history, matched ports, and the supplied B->S inequalities remain. -/
theorem physical_thirteen_seven_ancestor_bounds
    (s q u : Nat → Nat) (J K L : Nat)
    (hs : Admissible J s) (hq : Admissible K q) (hJ : 6 ≤ J)
    (hHistory : AncestorHistory s q u J K L)
    (hPrior : NineThirteenAncestorFifth s q u J K)
    (hBounds : s 4 ≤ s 5 + 10 ∧ s 5 ≤ s 4 + 1)
    (hLower : u 4 = 7 → 5 ≤ u 5) :
    AncestorHistory s q u J K L ∧
    NineThirteenAncestorFifth s q u J K ∧
    (s 4 ≤ s 5 + 10 ∧ s 5 ≤ s 4 + 1) ∧
    SevenSixthAncestorBounds s q u := by
  have hSavedHistory := hHistory
  have hSavedPrior := hPrior
  obtain ⟨_hK3, _hJ3, hLK, hKJ, hMapU, hMapQ,
    _hIter, _hWhole, hQContract, hSContract⟩ := hHistory
  obtain ⟨_hS3, _hQ3, _hLowS4, _hLowQ4, _hBackS4,
    hLowS5, _hBackQ4, _hFlat4, _hEmit4, hCases⟩ := hPrior
  refine ⟨hSavedHistory, hSavedPrior, hBounds, ?_⟩
  intro hU7
  have hLow := hLower hU7
  have hSevenCases :
      (q 4 = 4 ∧ s 4 = 11 ∧ carry s (J - 5) = 1 ∧ carry q 5 = 0) ∨
      (q 4 = 13 ∧ s 4 = 16 ∧ carry s (J - 5) = 0 ∧ carry q 5 = 1) := by
    rcases hCases with hFirst | hSecond | hThird | hFourth
    · exact Or.inl ⟨hFirst.2.1, hFirst.2.2.1,
        hFirst.2.2.2.2.1, hFirst.2.2.2.2.2⟩
    · exact Or.inr ⟨hSecond.2.1, hSecond.2.2.1,
        hSecond.2.2.2.2.1, hSecond.2.2.2.2.2⟩
    · exact False.elim ((by decide : (7 : Nat) ≠ 8) (hU7.symm.trans hThird.1))
    · exact False.elim ((by decide : (7 : Nat) ≠ 8) (hU7.symm.trans hFourth.1))
  have hK6 : 6 ≤ K := by simpa only [hKJ] using hJ
  have h4K : 4 < K := Nat.lt_of_lt_of_le (by decide : 4 < 6) hK6
  have h5K : 5 < K := Nat.lt_of_lt_of_le (by decide : 5 < 6) hK6
  have h5J : 5 < J := Nat.lt_of_lt_of_le (by decide : 5 < 6) hJ
  have h5L : 5 < L := by
    rw [hLK]
    exact Nat.lt_trans h5K (Nat.lt_succ_self K)
  have hSInner := carry_bounded s J hs.2.2.1 (J - 6) (Nat.sub_le J 6)
  have hQInner := carry_bounded q K hq.2.2.1 (K - 6) (Nat.sub_le K 6)
  have hSReverse5 : carry s (J - 5) =
      (s 5 + carry s (J - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition s J 5 h5J hs.2.2.2.1).2
  have hQ5 : q 5 = (s 5 + 1) % 10 + (s 5 + carry s (J - 6)) % 10 := by
    have h := folded_emission_no_overflow s J 5 h5J hs.2.2.2.1 hSContract.1
    simpa only [Nat.sub_sub, Nat.reduceAdd, hLowS5] using (hMapQ 5 h5K).symm.trans h
  have hQReverse5 : carry q (K - 5) =
      (q 5 + carry q (K - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition q K 5 h5K hq.2.2.2.1).2
  have hDelay4 : extended q K (K - 5) = (q 4 + carry q (K - 5)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      folded_delay_update q K 4 h4K hq.2.2.2.1
  have hU5 : u 5 = (q 5 + carry q 5) % 10 +
      (q 4 + carry q (K - 5)) % 10 := by
    have h := folded_emission_overflow q K 5 h5K hQContract.1
    simpa only [hDelay4] using (hMapU 5 h5L).symm.trans h
  have hNotNine : s 5 ≠ 9 := by
    intro hNine
    have hCase :
        (q 4 = 4 ∧ carry q 5 = 0 ∧ carry s (J - 5) = 1) ∨
        (q 4 = 13 ∧ carry q 5 = 1 ∧ carry s (J - 5) = 0) := by
      rcases hSevenCases with hFirst | hSecond
      · exact Or.inl ⟨hFirst.1, hFirst.2.2.2, hFirst.2.2.1⟩
      · exact Or.inr ⟨hSecond.1, hSecond.2.2.2, hSecond.2.2.1⟩
    have hSmall := matched_nine_small
      (q 4) (carry q 5) (carry s (J - 5)) (q 5) (carry q (K - 5))
      (carry s (J - 6)) (carry q (K - 6)) (u 5) hCase hSInner hQInner
      (by simpa only [hNine] using hSReverse5)
      (by simpa only [hNine] using hQ5) hQReverse5 hU5
    exact (by decide : ¬ (5 : Nat) ≤ 4) (Nat.le_trans hLow hSmall)
  refine ⟨hLow, ?_⟩
  rcases hSevenCases with hFirst | hSecond
  · have hRange := eleven_bounds (s 5) (carry s (J - 6)) hSInner
      (by simpa only [hFirst.2.2.1] using hSReverse5)
      (by simpa only [hFirst.2.1, Nat.reduceAdd] using hBounds.2) hNotNine
    exact Or.inl ⟨hFirst.1, hFirst.2.1, hRange⟩
  · have hRange := sixteen_bounds (s 5) (carry s (J - 6)) hSInner
      (by simpa only [hSecond.2.2.1] using hSReverse5)
      (by simpa only [hSecond.2.1] using hBounds.1) hNotNine
    exact Or.inr ⟨hSecond.1, hSecond.2.1, hRange⟩

#print axioms physical_thirteen_seven_sixth_lower
#print axioms physical_thirteen_seven_ancestor_bounds
end P196.Direct196Nongrowth.Earlier000NineThirteenSevenSixth
