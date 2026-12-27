import P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth
import P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock

/-!
SOURCE_ONLY_NATIVE_PENDING.
Four actual admissible incoming edges with complete width and finite-column
joins force the sixth bit of target[10,4,6,15,13,7+9*e] to be zero.
The same final nongrowing row has prefix[1,5,10,11,8,13+e], while its
growing predecessor forces sixth output at most13. The target seventh
coefficient is unrestricted. No orbit occurrence or replacement row is assumed.
Existing five/two and two-incoming clocks are reused, together with literal
private10/4 scalar arithmetic. This is separate from masks48 and16.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapFourIncomingTenFourSixFifteenThirteenSixthBitZero

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth
open P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock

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

private theorem growing_successor_emission
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i+1 < L)
    (hG : carry q L = 1) :
    nextColumns q L (i+1) =
      (q (i+1) + carry q (i+1)) % 10 +
        (q i + carry q (L-(i+1))) % 10 := by
  have hd := folded_delay_update q L i (by omega) hq.2.2.2.1
  have hindex : L-1-i = L-(i+1) := by omega
  rw [hindex] at hd
  have he := folded_emission_overflow q L (i+1) hi hG
  rw [hd] at he
  exact he
private theorem growing_ten_four_second
    (x b : Nat) (_hx : x ≤ 18) (_hb : b ≤ 1)
    (_hback : 1 = (x+b)/10) (_hout : x%10 = 4) :
    x = 14 := by
  omega

private theorem growing_ten_four_third
    (x b c v : Nat) (_hx : x ≤ 18) (_hb : b ≤ 1) (_hc : c ≤ 1)
    (_hv : v ≤ 1) (_hback : b = (x+c)/10)
    (_hout : (x+1)%10 + (14+b)%10 = 6+9*v) :
    v = 0 ∧ ((x = 1 ∧ b = 0) ∨ (x = 10 ∧ b = 1)) := by
  have hb : b = 0 ∨ b = 1 := by omega
  have hc : c = 0 ∨ c = 1 := by omega
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · change 0 = x/10 at _hback
    change (x+1)%10 + 4 = 6+9*v at _hout
    omega
  · change 0 = (x+1)/10 at _hback
    change (x+1)%10 + 4 = 6+9*v at _hout
    omega
  · change 1 = x/10 at _hback
    change (x+1)%10 + 5 = 6+9*v at _hout
    omega
  · change 1 = (x+1)/10 at _hback
    change (x+1)%10 + 5 = 6+9*v at _hout
    omega

private theorem ten_four_six_fifteen_nongrowth
    (q : Nat → Nat) (Q : Nat) (hq : Admissible Q q) (hQ : 4 ≤ Q)
    (h0 : nextColumns q Q 0 = 10)
    (h1 : nextColumns q Q 1 = 4)
    (h2 : nextColumns q Q 2 = 6)
    (h3 : nextColumns q Q 3 = 15) : carry q Q = 0 := by
  have hClock := carry_bounded q Q hq.2.2.1 Q (Nat.le_refl Q)
  by_cases hNG : carry q Q = 0
  · exact hNG
  · have hG : carry q Q = 1 := by omega
    have hq0B := hq.2.2.1 0 (by omega)
    have hOuter := next_column_overflow_outer q Q (by omega) hG
    rw [h0] at hOuter
    have hq0 : q 0 = 9 := by omega
    have hLow1 : carry q 1 = 0 := by
      change q 0 / 10 = 0
      rw [hq0]
    have hHigh1B := carry_bounded q Q hq.2.2.1 (Q-1) (Nat.sub_le Q 1)
    have hBack0 : 1 = (q 0 + carry q (Q-1)) / 10 := by
      simpa only [Nat.sub_zero, hG] using
        (folded_carry_transition q Q 0 (by omega) hq.2.2.2.1).2
    have hHigh1 : carry q (Q-1) = 1 := by omega
    have hq1B := hq.2.2.1 1 (by omega)
    have hHigh2B := carry_bounded q Q hq.2.2.1 (Q-2) (Nat.sub_le Q 2)
    have hIndex2 : Q-1-1 = Q-2 := by omega
    have hBack1 : 1 = (q 1 + carry q (Q-2)) / 10 := by
      simpa only [hHigh1, hIndex2] using
        (folded_carry_transition q Q 1 (by omega) hq.2.2.2.1).2
    have hEmit1 := growing_successor_emission q Q 0 hq (by omega) hG
    have hMod1 : q 1 % 10 = 4 := by
      simpa only [Nat.reduceAdd, h1, hq0, hLow1, hHigh1,
        Nat.add_zero, Nat.reduceMod] using hEmit1.symm
    have hq1 : q 1 = 14 :=
      growing_ten_four_second (q 1) (carry q (Q-2))
        hq1B hHigh2B hBack1 hMod1
    have hLow2 : carry q 2 = 1 := by
      change (q 1 + carry q 1) / 10 = 1
      rw [hq1, hLow1]
    have hq2B := hq.2.2.1 2 (by omega)
    have hHigh3B := carry_bounded q Q hq.2.2.1 (Q-3) (Nat.sub_le Q 3)
    have hIndex3 : Q-1-2 = Q-3 := by omega
    have hBack2 : carry q (Q-2) = (q 2 + carry q (Q-3)) / 10 := by
      simpa only [hIndex3] using
        (folded_carry_transition q Q 2 (by omega) hq.2.2.2.1).2
    have hEmit2 := growing_successor_emission q Q 1 hq (by omega) hG
    have hThird : (q 2 + 1) % 10 + (14 + carry q (Q-2)) % 10 = 6+9*0 := by
      simpa only [Nat.reduceAdd, h2, hq1, hLow2] using hEmit2.symm
    have hCases :=
      (growing_ten_four_third (q 2) (carry q (Q-2)) (carry q (Q-3)) 0
        hq2B hHigh2B hHigh3B (by decide) hBack2 hThird).2
    have hEmit3 := growing_successor_emission q Q 2 hq (by omega) hG
    simp only [Nat.reduceAdd] at hEmit3
    rw [h3] at hEmit3
    have hOrdinary := Nat.mod_lt (q 3 + carry q 3) (by decide : 0 < 10)
    rcases hCases with ⟨hq2, _hHigh2⟩ | ⟨hq2, _hHigh2⟩
    · rw [hq2] at hEmit3
      omega
    · rw [hq2] at hEmit3
      omega

private theorem growing_sixth_bound_from_actual_ports
    (w : Nat → Nat) (W a : Nat)
    (hw : Admissible W w) (hW : 6 ≤ W) (hG : carry w W = 1)
    (ha : a ≤ 1) (hw1 : w 1 = 4+9*a) (hLow2 : carry w 2 = a)
    (h2 : nextColumns w W 2 = 10)
    (h3 : nextColumns w W 3 = 11)
    (h4 : nextColumns w W 4 = 8) :
    nextColumns w W 5 ≤ 13 := by
  have hw2B := hw.2.2.1 2 (by omega)
  have hHigh2B := carry_bounded w W hw.2.2.1 (W-2) (Nat.sub_le W 2)
  have hHigh3B := carry_bounded w W hw.2.2.1 (W-3) (Nat.sub_le W 3)
  have hHigh4B := carry_bounded w W hw.2.2.1 (W-4) (Nat.sub_le W 4)
  have hHigh5B := carry_bounded w W hw.2.2.1 (W-5) (Nat.sub_le W 5)
  have hIndex3 : W-1-2 = W-3 := by omega
  have hBack2 : carry w (W-2) = (w 2 + carry w (W-3)) / 10 := by
    simpa only [hIndex3] using
      (folded_carry_transition w W 2 (by omega) hw.2.2.2.1).2
  have hLow3 : carry w 3 = (w 2 + a) / 10 := by
    change (w 2 + carry w 2) / 10 = (w 2 + a) / 10
    rw [hLow2]
  have hEmit2 := growing_successor_emission w W 1 hw (by omega) hG
  simp only [Nat.reduceAdd] at hEmit2
  rw [h2, hw1, hLow2] at hEmit2
  have hACases : a = 0 ∨ a = 1 := by omega
  have hBCases : carry w (W-2) = 0 ∨ carry w (W-2) = 1 := by omega
  have hCCases : carry w (W-3) = 0 ∨ carry w (W-3) = 1 := by omega
  have hDCases : carry w (W-4) = 0 ∨ carry w (W-4) = 1 := by omega
  have hPair2 : w 2 = 6+9*carry w (W-2) ∧ carry w 3 = carry w (W-2) := by
    rcases hACases with ha0 | ha1 <;> rcases hBCases with hb0 | hb1
    all_goals constructor <;> omega
  have hw3B := hw.2.2.1 3 (by omega)
  have hIndex4 : W-1-3 = W-4 := by omega
  have hBack3 : carry w (W-3) = (w 3 + carry w (W-4)) / 10 := by
    simpa only [hIndex4] using
      (folded_carry_transition w W 3 (by omega) hw.2.2.2.1).2
  have hLow4 : carry w 4 = (w 3 + carry w (W-2)) / 10 := by
    change (w 3 + carry w 3) / 10 = (w 3 + carry w (W-2)) / 10
    rw [hPair2.2]
  have hEmit3 := growing_successor_emission w W 2 hw (by omega) hG
  simp only [Nat.reduceAdd] at hEmit3
  rw [h3, hPair2.1, hPair2.2] at hEmit3
  have hPair3 : w 3 = 5+9*carry w (W-3) ∧ carry w 4 = carry w (W-3) := by
    rcases hBCases with hb0 | hb1 <;> rcases hCCases with hc0 | hc1
    all_goals constructor <;> omega
  have hw4B := hw.2.2.1 4 (by omega)
  have hIndex5 : W-1-4 = W-5 := by omega
  have hBack4 : carry w (W-4) = (w 4 + carry w (W-5)) / 10 := by
    simpa only [hIndex5] using
      (folded_carry_transition w W 4 (by omega) hw.2.2.2.1).2
  have hEmit4 := growing_successor_emission w W 3 hw (by omega) hG
  simp only [Nat.reduceAdd] at hEmit4
  rw [h4, hPair3.1, hPair3.2] at hEmit4
  have hPair4 : w 4 = 3+9*carry w (W-4) := by
    rcases hCCases with hc0 | hc1 <;> rcases hDCases with hd0 | hd1 <;> omega
  have hDelayed : (w 4 + carry w (W-5)) % 10 ≤ 4 := by
    rw [hPair4]
    rcases hDCases with hd0 | hd1 <;> omega
  have hOrdinary := Nat.mod_lt (w 5 + carry w 5) (by decide : 0 < 10)
  have hEmit5 := growing_successor_emission w W 4 hw (by omega) hG
  simp only [Nat.reduceAdd] at hEmit5
  omega

theorem four_incoming_ten_four_six_fifteen_thirteen_sixth_bit_zero
    (w v u q t : Nat → Nat) (W V U Q T e : Nat)
    (hw : Admissible W w) (hv : Admissible V v)
    (hu : Admissible U u) (hq : Admissible Q q)
    (hWV : nextWidth w W = V) (hVU : nextWidth v V = U)
    (hUQ : nextWidth u U = Q) (hQT : nextWidth q Q = T)
    (hwv : ∀ i, i < V → nextColumns w W i = v i)
    (hvu : ∀ i, i < U → nextColumns v V i = u i)
    (huq : ∀ i, i < Q → nextColumns u U i = q i)
    (hqt : ∀ i, i < T → nextColumns q Q i = t i)
    (hT : 7 ≤ T) (he : e ≤ 1)
    (h0 : t 0 = 10) (h1 : t 1 = 4) (h2 : t 2 = 6)
    (h3 : t 3 = 15) (h4 : t 4 = 13) (h5 : t 5 = 7+9*e) :
    e = 0 := by
  have hQMin : 6 ≤ Q := by
    have hWidth := hQT
    unfold nextWidth at hWidth
    split at hWidth <;> omega
  have qOut0 : nextColumns q Q 0 = 10 := (hqt 0 (by omega)).trans h0
  have qOut1 : nextColumns q Q 1 = 4 := (hqt 1 (by omega)).trans h1
  have qOut2 : nextColumns q Q 2 = 6 := (hqt 2 (by omega)).trans h2
  have qOut3 : nextColumns q Q 3 = 15 := (hqt 3 (by omega)).trans h3
  have qOut4 : nextColumns q Q 4 = 13 := (hqt 4 (by omega)).trans h4
  have qOut5 : nextColumns q Q 5 = 7+9*e := (hqt 5 (by omega)).trans h5
  have hqNG := ten_four_six_fifteen_nongrowth q Q hq (by omega)
    qOut0 qOut1 qOut2 qOut3
  have hQTExact : Q = T := by
    simpa only [nextWidth, hqNG, if_true] using hQT
  have hECases : e = 0 ∨ e = 1 := by omega
  obtain ⟨q0B, q0LoB, q0HiB, q0Low, q0High, q0Emit⟩ :=
    folded_step q Q 0 0 0 (10) hq hqNG (by omega)
      rfl (by simpa only [Nat.sub_zero] using hqNG) qOut0
  simp only [Nat.reduceAdd] at q0LoB q0HiB q0Low q0High q0Emit
  have q0Facts : q 0 = 5 ∧ carry q 1 = 0 ∧ carry q (Q-1) = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> omega
  obtain ⟨hq0, hqLo1, hqHi1⟩ := q0Facts
  obtain ⟨q1B, q1LoB, q1HiB, q1Low, q1High, q1Emit⟩ :=
    folded_step q Q 1 0 0 (4) hq hqNG (by omega)
      hqLo1 hqHi1 qOut1
  simp only [Nat.reduceAdd] at q1LoB q1HiB q1Low q1High q1Emit
  have q1Facts : q 1 = 2 ∧ carry q 2 = 0 ∧ carry q (Q-2) = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> omega
  obtain ⟨hq1, hqLo2, hqHi2⟩ := q1Facts
  obtain ⟨q2B, q2LoB, q2HiB, q2Low, q2High, q2Emit⟩ :=
    folded_step q Q 2 0 0 (6) hq hqNG (by omega)
      hqLo2 hqHi2 qOut2
  simp only [Nat.reduceAdd] at q2LoB q2HiB q2Low q2High q2Emit
  have q2Facts : q 2 = 3 ∧ carry q 3 = 0 ∧ carry q (Q-3) = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> omega
  obtain ⟨hq2, hqLo3, hqHi3⟩ := q2Facts
  obtain ⟨q3B, q3LoB, q3HiB, q3Low, q3High, q3Emit⟩ :=
    folded_step q Q 3 0 0 (15) hq hqNG (by omega)
      hqLo3 hqHi3 qOut3
  simp only [Nat.reduceAdd] at q3LoB q3HiB q3Low q3High q3Emit
  have q3Facts : q 3 = 7 ∧ carry q 4 = 0 ∧ carry q (Q-4) = 1 := by
    refine ⟨?_, ?_, ?_⟩ <;> omega
  obtain ⟨hq3, hqLo4, hqHi4⟩ := q3Facts
  obtain ⟨q4B, q4LoB, q4HiB, q4Low, q4High, q4Emit⟩ :=
    folded_step q Q 4 0 1 (13) hq hqNG (by omega)
      hqLo4 hqHi4 qOut4
  simp only [Nat.reduceAdd] at q4LoB q4HiB q4Low q4High q4Emit
  have q4Facts : q 4 = 16 ∧ carry q 5 = 1 ∧ carry q (Q-5) = 1 := by
    refine ⟨?_, ?_, ?_⟩ <;> omega
  obtain ⟨hq4, hqLo5, hqHi5⟩ := q4Facts
  obtain ⟨q5B, q5LoB, q5HiB, q5Low, q5High, q5Emit⟩ :=
    folded_step q Q 5 1 1 (7+9*e) hq hqNG (by omega)
      hqLo5 hqHi5 qOut5
  simp only [Nat.reduceAdd] at q5LoB q5HiB q5Low q5High q5Emit
  have q5Facts : q 5 = 13+4*e ∧ carry q 6 = 1 ∧ carry q (Q-6) = e := by
    rcases hECases with he0 | he1 <;> refine ⟨?_, ?_, ?_⟩ <;> omega
  obtain ⟨hq5, hqLo6, hqHi6⟩ := q5Facts
  have hUMin : 6 ≤ U := by
    have hWidth := hUQ
    unfold nextWidth at hWidth
    split at hWidth <;> omega
  have uOut0 : nextColumns u U 0 = 5 := (huq 0 (by omega)).trans hq0
  have uOut1 : nextColumns u U 1 = 2 := (huq 1 (by omega)).trans hq1
  have uOut2 : nextColumns u U 2 = 3 := (huq 2 (by omega)).trans hq2
  have uOut3 : nextColumns u U 3 = 7 := (huq 3 (by omega)).trans hq3
  have uOut4 : nextColumns u U 4 = 16 := (huq 4 (by omega)).trans hq4
  have uOut5 : nextColumns u U 5 = 13+4*e := (huq 5 (by omega)).trans hq5
  have huClock := carry_bounded u U hu.2.2.1 U (Nat.le_refl U)
  have huNG : carry u U = 0 := by
    by_cases hNG : carry u U = 0
    · exact hNG
    · have hG : carry u U = 1 := by omega
      exact False.elim
        (growing_five_two_impossible u U hu (by omega) hG uOut0 uOut1)
  have hUQExact : U = Q := by
    simpa only [nextWidth, huNG, if_true] using hUQ
  obtain ⟨u0B, u0LoB, u0HiB, u0Low, u0High, u0Emit⟩ :=
    folded_step u U 0 0 0 (5) hu huNG (by omega)
      rfl (by simpa only [Nat.sub_zero] using huNG) uOut0
  simp only [Nat.reduceAdd] at u0LoB u0HiB u0Low u0High u0Emit
  have u0Facts : u 0 = 2 ∧ carry u 1 = 0 ∧ carry u (U-1) = 1 := by
    refine ⟨?_, ?_, ?_⟩ <;> omega
  obtain ⟨hu0, huLo1, huHi1⟩ := u0Facts
  obtain ⟨u1B, u1LoB, u1HiB, u1Low, u1High, u1Emit⟩ :=
    folded_step u U 1 0 1 (2) hu huNG (by omega)
      huLo1 huHi1 uOut1
  simp only [Nat.reduceAdd] at u1LoB u1HiB u1Low u1High u1Emit
  have u1Facts : u 1 = 11 ∧ carry u 2 = 1 ∧ carry u (U-2) = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> omega
  obtain ⟨hu1, huLo2, huHi2⟩ := u1Facts
  obtain ⟨u2B, u2LoB, u2HiB, u2Low, u2High, u2Emit⟩ :=
    folded_step u U 2 1 0 (3) hu huNG (by omega)
      huLo2 huHi2 uOut2
  simp only [Nat.reduceAdd] at u2LoB u2HiB u2Low u2High u2Emit
  have u2Facts : u 2 = 1 ∧ carry u 3 = 0 ∧ carry u (U-3) = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> omega
  obtain ⟨hu2, huLo3, huHi3⟩ := u2Facts
  obtain ⟨u3B, u3LoB, u3HiB, u3Low, u3High, u3Emit⟩ :=
    folded_step u U 3 0 0 (7) hu huNG (by omega)
      huLo3 huHi3 uOut3
  simp only [Nat.reduceAdd] at u3LoB u3HiB u3Low u3High u3Emit
  have u3Facts : u 3 = 3 ∧ carry u 4 = 0 ∧ carry u (U-4) = 1 := by
    refine ⟨?_, ?_, ?_⟩ <;> omega
  obtain ⟨hu3, huLo4, huHi4⟩ := u3Facts
  obtain ⟨u4B, u4LoB, u4HiB, u4Low, u4High, u4Emit⟩ :=
    folded_step u U 4 0 1 (16) hu huNG (by omega)
      huLo4 huHi4 uOut4
  simp only [Nat.reduceAdd] at u4LoB u4HiB u4Low u4High u4Emit
  have u4Facts : u 4 = 18 ∧ carry u 5 = 1 ∧ carry u (U-5) = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> omega
  obtain ⟨hu4, huLo5, huHi5⟩ := u4Facts
  obtain ⟨u5B, u5LoB, u5HiB, u5Low, u5High, u5Emit⟩ :=
    folded_step u U 5 1 0 (13+4*e) hu huNG (by omega)
      huLo5 huHi5 uOut5
  simp only [Nat.reduceAdd] at u5LoB u5HiB u5Low u5High u5Emit
  have u5Facts : u 5 = 6+2*e ∧ carry u 6 = 0 ∧ carry u (U-6) = 0 := by
    rcases hECases with he0 | he1 <;> refine ⟨?_, ?_, ?_⟩ <;> omega
  obtain ⟨hu5, huLo6, huHi6⟩ := u5Facts
  have vOut0 : nextColumns v V 0 = 2 := (hvu 0 (by omega)).trans hu0
  have vOut1 : nextColumns v V 1 = 11 := (hvu 1 (by omega)).trans hu1
  have hVOutputRoom : 4 ≤ nextWidth v V := by
    rw [hVU]
    omega
  have hClock := two_incoming_two_eleven_clock w v W V hw hv hWV hwv
    hVOutputRoom vOut0 vOut1
  obtain ⟨hWFour, hVFive, hWVPlus, hwG, hvNG, hv0, hv1,
    hvLo1, hvLo2, hvHi1, hvHi2, hw0, hwLo1, hwPorts⟩ := hClock
  have hVUExact : V = U := by
    simpa only [nextWidth, hvNG, if_true] using hVU
  have hWRoom : 6 ≤ W := by omega
  have vOut2 : nextColumns v V 2 = 1 := (hvu 2 (by omega)).trans hu2
  have vOut3 : nextColumns v V 3 = 3 := (hvu 3 (by omega)).trans hu3
  have vOut4 : nextColumns v V 4 = 18 := (hvu 4 (by omega)).trans hu4
  have vOut5 : nextColumns v V 5 = 6+2*e := (hvu 5 (by omega)).trans hu5
  obtain ⟨v2B, v2LoB, v2HiB, v2Low, v2High, v2Emit⟩ :=
    folded_step v V 2 0 1 (1) hv hvNG (by omega)
      hvLo2 hvHi2 vOut2
  simp only [Nat.reduceAdd] at v2LoB v2HiB v2Low v2High v2Emit
  have v2Facts : v 2 = 10 ∧ carry v 3 = 1 ∧ carry v (V-3) = 1 := by
    refine ⟨?_, ?_, ?_⟩ <;> omega
  obtain ⟨hv2, hvLo3, hvHi3⟩ := v2Facts
  obtain ⟨v3B, v3LoB, v3HiB, v3Low, v3High, v3Emit⟩ :=
    folded_step v V 3 1 1 (3) hv hvNG (by omega)
      hvLo3 hvHi3 vOut3
  simp only [Nat.reduceAdd] at v3LoB v3HiB v3Low v3High v3Emit
  have v3Facts : v 3 = 11 ∧ carry v 4 = 1 ∧ carry v (V-4) = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> omega
  obtain ⟨hv3, hvLo4, hvHi4⟩ := v3Facts
  obtain ⟨v4B, v4LoB, v4HiB, v4Low, v4High, v4Emit⟩ :=
    folded_step v V 4 1 0 (18) hv hvNG (by omega)
      hvLo4 hvHi4 vOut4
  simp only [Nat.reduceAdd] at v4LoB v4HiB v4Low v4High v4Emit
  have v4Facts : v 4 = 8 ∧ carry v 5 = 0 ∧ carry v (V-5) = 1 := by
    refine ⟨?_, ?_, ?_⟩ <;> omega
  obtain ⟨hv4, hvLo5, hvHi5⟩ := v4Facts
  obtain ⟨v5B, v5LoB, v5HiB, v5Low, v5High, v5Emit⟩ :=
    folded_step v V 5 0 1 (6+2*e) hv hvNG (by omega)
      hvLo5 hvHi5 vOut5
  simp only [Nat.reduceAdd] at v5LoB v5HiB v5Low v5High v5Emit
  have v5Facts : v 5 = 13+e ∧ carry v 6 = 1 ∧ carry v (V-6) = 0 := by
    rcases hECases with he0 | he1 <;> refine ⟨?_, ?_, ?_⟩ <;> omega
  obtain ⟨hv5, hvLo6, hvHi6⟩ := v5Facts
  have wOut2 : nextColumns w W 2 = 10 := (hwv 2 (by omega)).trans hv2
  have wOut3 : nextColumns w W 3 = 11 := (hwv 3 (by omega)).trans hv3
  have wOut4 : nextColumns w W 4 = 8 := (hwv 4 (by omega)).trans hv4
  have hSixthBound : v 5 ≤ 13 := by
    have hOut5 := hwv 5 (by omega)
    rcases hwPorts with ⟨hW1, hLow2, _hHigh1⟩ | ⟨hW1, hLow2, _hHigh1⟩
    · have hBound := growing_sixth_bound_from_actual_ports w W 0
        hw hWRoom hwG (by decide) hW1 hLow2 wOut2 wOut3 wOut4
      rw [hOut5] at hBound
      exact hBound
    · have hBound := growing_sixth_bound_from_actual_ports w W 1
        hw hWRoom hwG (by decide) hW1 hLow2 wOut2 wOut3 wOut4
      rw [hOut5] at hBound
      exact hBound
  omega

#print axioms four_incoming_ten_four_six_fifteen_thirteen_sixth_bit_zero

end P196.Actual196NongrowthAdjacency.ZeroGapFourIncomingTenFourSixFifteenThirteenSixthBitZero
