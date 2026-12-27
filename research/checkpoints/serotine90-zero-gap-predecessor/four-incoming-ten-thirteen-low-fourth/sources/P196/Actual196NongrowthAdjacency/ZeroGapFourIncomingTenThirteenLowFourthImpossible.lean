import P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenIncomingProfiles
import P196.Actual196NongrowthAdjacency.ZeroGapFiveSixGrowingThirdBound
import P196.Actual196NongrowthAdjacency.ZeroGapOneSixHighThirdFourthBound

/-! SOURCE_ONLY_NATIVE_PENDING.
Four physical incoming edges cannot end at head10,13,6+9*b with bit b
and fourth coefficient at most16. The four supplied admissible rows,
their exact widths, and every full join remain explicit.
The first three edges are forced nongrowing; the last edge is handled
by the existing one-six bound without a caller clock assumption.
Fourth coefficients17 and18 are outside this theorem.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapFourIncomingTenThirteenLowFourthImpossible

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem folded_step
    (a : Nat → Nat) (K j lo hi T : Nat) (ha : Admissible K a)
    (hc : carry a K=0) (hj : j<K)
    (hlo : carry a j=lo) (hhi : carry a (K-j)=hi)
    (ht : nextColumns a K j=T) :
    a j≤18 ∧ carry a (j+1)≤1 ∧ carry a (K-(j+1))≤1 ∧
    carry a (j+1)=(a j+lo)/10 ∧
    hi=(a j+carry a (K-(j+1)))/10 ∧
    T+10*(carry a (j+1)+hi)=2*a j+lo+carry a (K-(j+1)) := by
  have hs := ha.2.2.2.1
  have hb := carry_bounded a K ha.2.2.1
  have hlow : carry a (j+1)=(a j+lo)/10 := by
    change (a j+carry a j)/10=(a j+lo)/10
    rw [hlo]
  have hback := (folded_carry_transition a K j hj hs).2
  have hback' : hi=(a j+carry a (K-(j+1)))/10 := by
    simpa only [hhi,show K-1-j=K-(j+1) by omega] using hback
  have he := next_column_no_overflow a K j hj hs hc
  have he' : T+10*(carry a (j+1)+hi)=2*a j+lo+carry a (K-(j+1)) := by
    simpa only [ht,hlo,hhi,show K-1-j=K-(j+1) by omega] using he
  exact ⟨ha.2.2.1 j hj,hb (j+1) (by omega),
    hb (K-(j+1)) (Nat.sub_le K (j+1)),hlow,hback',he'⟩

private theorem two_thirteen_nongrowth
    (u : Nat → Nat) (U : Nat) (hu : Admissible U u)
    (hUThree : 3 ≤ U)
    (hOut0 : nextColumns u U 0 = 2)
    (hOut1 : nextColumns u U 1 = 13) : carry u U = 0 := by
  by_cases hz : carry u U = 0
  · exact hz
  · have bG := carry_bounded u U hu.2.2.1 U (Nat.le_refl U)
    have hG : carry u U = 1 := by omega
    have b0 := hu.2.2.1 0 hu.1
    have bH1 := carry_bounded u U hu.2.2.1 (U-1) (Nat.sub_le U 1)
    have hOuter := next_column_overflow_outer u U hu.1 hG
    rw [hOut0] at hOuter
    have hHigh0 := (folded_carry_transition u U 0 hu.1 hu.2.2.2.1).2
    simp only [Nat.sub_zero,hG] at hHigh0
    have hu0 : u 0 = 11 := by omega
    have hDelay : extended u U (U-1) =
        (11 + carry u (U-1)) % 10 := by
      have h := folded_delay_update u U 0 hu.1 hu.2.2.2.1
      simpa only [Nat.zero_add,Nat.sub_zero,hu0] using h
    have hFirst : (u 1 + carry u 1) % 10 < 10 := Nat.mod_lt _ (by decide)
    have hEmit1 := folded_emission_overflow u U 1 (by omega) hG
    rw [hOut1,hDelay] at hEmit1
    omega

theorem four_incoming_ten_thirteen_low_fourth_impossible
    (w v u q t : Nat → Nat) (W V U Q T b : Nat)
    (hw : Admissible W w) (hv : Admissible V v)
    (hu : Admissible U u) (hq : Admissible Q q)
    (hWV : nextWidth w W = V)
    (hVU : nextWidth v V = U)
    (hUQ : nextWidth u U = Q)
    (hQT : nextWidth q Q = T)
    (hwv : ∀ i, i < V → nextColumns w W i = v i)
    (hvu : ∀ i, i < U → nextColumns v V i = u i)
    (huq : ∀ i, i < Q → nextColumns u U i = q i)
    (hqt : ∀ i, i < T → nextColumns q Q i = t i)
    (hT : 7 ≤ T) (hb : b ≤ 1)
    (h0 : t 0 = 10) (h1 : t 1 = 13)
    (h2 : t 2 = 6 + 9*b) (h3 : t 3 ≤ 16) : False := by
  have hbCases : b = 0 ∨ b = 1 := by omega
  have hOutT0 : nextColumns q Q 0 = 10 := (hqt 0 (by omega)).trans h0
  have hOutT1 : nextColumns q Q 1 = 13 := (hqt 1 (by omega)).trans h1
  have hOutT2 : nextColumns q Q 2 = 6 + 9*b :=
    (hqt 2 (by omega)).trans h2
  have hOutT3 : nextColumns q Q 3 = t 3 := hqt 3 (by omega)
  have hQNG : carry q Q = 0 :=
    ZeroGapTenThirteenIncomingProfiles.outer_ten_large_second_forces_nongrowth
      q Q hq hOutT0 (by omega)
  have hQTEqual : Q = T := by
    simpa only [nextWidth, hQNG, if_true] using hQT
  have hQSeven : 7 ≤ Q := by omega
  obtain ⟨bq0, lq1, hq1b, eq1, tq0, fq0⟩ :=
    folded_step q Q 0 0 0 10 hq hQNG (by omega) rfl
      (by simpa only [Nat.sub_zero] using hQNG) hOutT0
  simp only [Nat.reduceAdd, Nat.sub_zero, Nat.add_zero] at lq1 hq1b eq1 tq0 fq0
  have hQ0 : q 0 = 5 ∧ carry q 1 = 0 ∧ carry q (Q-1) = 0 := by omega
  obtain ⟨hq0, hqLow1, hqHigh1⟩ := hQ0
  obtain ⟨bq1, lq2, hq2b, eq2, tq1, fq1⟩ :=
    folded_step q Q 1 0 0 13 hq hQNG (by omega) hqLow1 hqHigh1 hOutT1
  simp only [Nat.reduceAdd, Nat.add_zero] at lq2 hq2b eq2 tq1 fq1
  have hQ1 : q 1 = 6 ∧ carry q 2 = 0 ∧ carry q (Q-2) = 1 := by omega
  obtain ⟨hq1, hqLow2, hqHigh2⟩ := hQ1
  obtain ⟨bq2, lq3, hq3b, eq3, tq2, fq2⟩ :=
    folded_step q Q 2 0 1 (6 + 9*b) hq hQNG (by omega)
      hqLow2 hqHigh2 hOutT2
  simp only [Nat.reduceAdd, Nat.add_zero] at lq3 hq3b eq3 tq2 fq2
  have hQ2 :
      q 2 = 13 + 4*b ∧ carry q 3 = 1 ∧ carry q (Q-3) = b := by
    rcases hbCases with hb0 | hb1 <;> omega
  obtain ⟨hq2, hqLow3, hqHigh3⟩ := hQ2
  obtain ⟨bq3, lq4, hq4b, eq4, tq3, fq3⟩ :=
    folded_step q Q 3 1 b (t 3) hq hQNG (by omega)
      hqLow3 hqHigh3 hOutT3
  simp only [Nat.reduceAdd] at lq4 hq4b eq4 tq3 fq3
  have hQ3 : q 3 ≤ 17 := by omega

  have hUSix : 6 ≤ U := by
    have hMax : nextWidth u U ≤ U+1 := by
      unfold nextWidth
      split <;> omega
    omega
  have hOutQ0 : nextColumns u U 0 = 5 := (huq 0 (by omega)).trans hq0
  have hOutQ1 : nextColumns u U 1 = 6 := (huq 1 (by omega)).trans hq1
  have hOutQ2 : nextColumns u U 2 = 13 + 4*b :=
    (huq 2 (by omega)).trans hq2
  have hUNG : carry u U = 0 := by
    by_cases hNG : carry u U = 0
    · exact hNG
    · have hBound := carry_bounded u U hu.2.2.1 U (Nat.le_refl U)
      have hG : carry u U = 1 := by omega
      have hSmall :=
        ZeroGapFiveSixGrowingThirdBound.growing_five_six_third_le_eleven
          u U hu (by omega) hG hOutQ0 hOutQ1
      omega
  have hUQEqual : U = Q := by
    simpa only [nextWidth, hUNG, if_true] using hUQ
  have hUSeven : 7 ≤ U := by omega
  obtain ⟨bu0, lu1, hu1b, eu1, tu0, fu0⟩ :=
    folded_step u U 0 0 0 5 hu hUNG (by omega) rfl
      (by simpa only [Nat.sub_zero] using hUNG) hOutQ0
  simp only [Nat.reduceAdd, Nat.sub_zero, Nat.add_zero] at lu1 hu1b eu1 tu0 fu0
  have hU0 : u 0 = 2 ∧ carry u 1 = 0 ∧ carry u (U-1) = 1 := by omega
  obtain ⟨hu0, huLow1, huHigh1⟩ := hU0
  obtain ⟨bu1, lu2, hu2b, eu2, tu1, fu1⟩ :=
    folded_step u U 1 0 1 6 hu hUNG (by omega) huLow1 huHigh1 hOutQ1
  simp only [Nat.reduceAdd, Nat.add_zero] at lu2 hu2b eu2 tu1 fu1
  have hU1 : u 1 = 13 ∧ carry u 2 = 1 ∧ carry u (U-2) = 0 := by omega
  obtain ⟨hu1, huLow2, huHigh2⟩ := hU1
  obtain ⟨bu2, lu3, hu3b, eu3, tu2, fu2⟩ :=
    folded_step u U 2 1 0 (13 + 4*b) hu hUNG (by omega)
      huLow2 huHigh2 hOutQ2
  simp only [Nat.reduceAdd, Nat.add_zero] at lu3 hu3b eu3 tu2 fu2
  have hU2 :
      u 2 = 6 + 2*b ∧ carry u 3 = 0 ∧ carry u (U-3) = 0 := by
    rcases hbCases with hb0 | hb1 <;> omega
  obtain ⟨hu2, huLow3, huHigh3⟩ := hU2
  have hOutQ3 : nextColumns u U 3 = q 3 := huq 3 (by omega)
  obtain ⟨bu3, lu4, hu4b, eu4, tu3, fu3⟩ :=
    folded_step u U 3 0 0 (q 3) hu hUNG (by omega)
      huLow3 huHigh3 hOutQ3
  simp only [Nat.reduceAdd, Nat.add_zero] at lu4 hu4b eu4 tu3 fu3
  have hU3 : u 3 ≤ 8 := by omega

  have hVSix : 6 ≤ V := by
    have hMax : nextWidth v V ≤ V+1 := by
      unfold nextWidth
      split <;> omega
    omega
  have hOutU0 : nextColumns v V 0 = 2 := (hvu 0 (by omega)).trans hu0
  have hOutU1 : nextColumns v V 1 = 13 := (hvu 1 (by omega)).trans hu1
  have hVNG : carry v V = 0 :=
    two_thirteen_nongrowth v V hv (by omega) hOutU0 hOutU1
  have hVUEqual : V = U := by
    simpa only [nextWidth, hVNG, if_true] using hVU
  have hVSeven : 7 ≤ V := by omega
  obtain ⟨bv0, lv1, hv1b, ev1, tv0, fv0⟩ :=
    folded_step v V 0 0 0 2 hv hVNG (by omega) rfl
      (by simpa only [Nat.sub_zero] using hVNG) hOutU0
  simp only [Nat.reduceAdd, Nat.sub_zero, Nat.add_zero] at lv1 hv1b ev1 tv0 fv0
  have hV0 : v 0 = 1 ∧ carry v 1 = 0 ∧ carry v (V-1) = 0 := by omega
  obtain ⟨hv0, hvLow1, hvHigh1⟩ := hV0
  obtain ⟨bv1, lv2, hv2b, ev2, tv1, fv1⟩ :=
    folded_step v V 1 0 0 13 hv hVNG (by omega) hvLow1 hvHigh1 hOutU1
  simp only [Nat.reduceAdd, Nat.add_zero] at lv2 hv2b ev2 tv1 fv1
  have hV1 : v 1 = 6 ∧ carry v 2 = 0 ∧ carry v (V-2) = 1 := by omega
  obtain ⟨hv1, hvLow2, hvHigh2⟩ := hV1
  have hOutU2 : nextColumns v V 2 = 6 + 2*b :=
    (hvu 2 (by omega)).trans hu2
  obtain ⟨bv2, lv3, hv3b, ev3, tv2, fv2⟩ :=
    folded_step v V 2 0 1 (6 + 2*b) hv hVNG (by omega)
      hvLow2 hvHigh2 hOutU2
  simp only [Nat.reduceAdd, Nat.add_zero] at lv3 hv3b ev3 tv2 fv2
  have hV2 :
      v 2 = 13 + b ∧ carry v 3 = 1 ∧ carry v (V-3) = 0 := by
    rcases hbCases with hb0 | hb1 <;> omega
  obtain ⟨hv2, hvLow3, hvHigh3⟩ := hV2
  have hOutU3 : nextColumns v V 3 = u 3 := hvu 3 (by omega)
  obtain ⟨bv3, lv4, hv4b, ev4, tv3, fv3⟩ :=
    folded_step v V 3 1 0 (u 3) hv hVNG (by omega)
      hvLow3 hvHigh3 hOutU3
  simp only [Nat.reduceAdd, Nat.add_zero] at lv4 hv4b ev4 tv3 fv3
  have hV3 : v 3 ≤ 3 := by omega

  have hWSix : 6 ≤ W := by
    have hMax : nextWidth w W ≤ W+1 := by
      unfold nextWidth
      split <;> omega
    omega
  have hOutV0 : nextColumns w W 0 = 1 := (hwv 0 (by omega)).trans hv0
  have hOutV1 : nextColumns w W 1 = 6 := (hwv 1 (by omega)).trans hv1
  have hOutV2 : nextColumns w W 2 = 13 ∨ nextColumns w W 2 = 14 := by
    have hSame := (hwv 2 (by omega)).trans hv2
    rcases hbCases with hb0 | hb1 <;> omega
  have hLarge :=
    ZeroGapOneSixHighThirdFourthBound.one_six_high_third_forces_fourth_at_least_seven
      w W hw (by omega) hOutV0 hOutV1 hOutV2
  have hOutV3 : nextColumns w W 3 = v 3 := hwv 3 (by omega)
  omega

#print axioms four_incoming_ten_thirteen_low_fourth_impossible

end P196.Actual196NongrowthAdjacency.ZeroGapFourIncomingTenThirteenLowFourthImpossible
