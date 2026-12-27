import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_NATIVE_PENDING.
A complete SAME-row one-edge classification for the seven-coefficient target
[10,4,6,6,13,7+9e,8+9f]. Both clocks remain explicit. In the growing e=0
arm, f=1 and the predecessor suffix is exactly[17,9,7]. In the e=1 arm,
all actual reflected bits and the terminal correlations are retained.
Recorded masks8/24/40/56 motivate the statement; no local realization or
global orbit invariant is asserted.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapTenFourSixSixThirteenIncomingProfiles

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


private theorem growing_prefix_actual_ports
    (q : Nat → Nat) (Q : Nat) (hq : Admissible Q q) (hQ : 5 ≤ Q)
    (hG : carry q Q = 1)
    (h0 : nextColumns q Q 0 = 10)
    (h1 : nextColumns q Q 1 = 4)
    (h2 : nextColumns q Q 2 = 6)
    (h3 : nextColumns q Q 3 = 6)
    (h4 : nextColumns q Q 4 = 13) :
    q 0 = 9 ∧ q 1 = 14 ∧
    q 2 = 1+9*carry q (Q-2) ∧ q 3 = 5+9*carry q (Q-3) ∧
    q 4 = 8+9*carry q (Q-4) ∧
    carry q 1 = 0 ∧ carry q 2 = 1 ∧
    carry q 3 = carry q (Q-2) ∧ carry q 4 = carry q (Q-3) ∧
    carry q 5 = carry q (Q-4) ∧ carry q (Q-1) = 1 := by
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
  have hLow3Eq : carry q 3 = (q 2 + 1) / 10 := by
    change (q 2 + carry q 2) / 10 = (q 2 + 1) / 10
    rw [hLow2]
  have hPair2 : q 2 = 1+9*carry q (Q-2) ∧ carry q 3 = carry q (Q-2) := by
    rcases hCases with ⟨hq2, hHigh2⟩ | ⟨hq2, hHigh2⟩
    · constructor <;> omega
    · constructor <;> omega
  have hq3B := hq.2.2.1 3 (by omega)
  have hHigh4B := carry_bounded q Q hq.2.2.1 (Q-4) (Nat.sub_le Q 4)
  have hIndex4 : Q-1-3 = Q-4 := by omega
  have hBack3 : carry q (Q-3) = (q 3 + carry q (Q-4)) / 10 := by
    simpa only [hIndex4] using
      (folded_carry_transition q Q 3 (by omega) hq.2.2.2.1).2
  have hLow4Eq : carry q 4 = (q 3 + carry q (Q-2)) / 10 := by
    change (q 3 + carry q 3) / 10 = (q 3 + carry q (Q-2)) / 10
    rw [hPair2.2]
  have hEmit3 := growing_successor_emission q Q 2 hq (by omega) hG
  simp only [Nat.reduceAdd] at hEmit3
  rw [h3, hPair2.1, hPair2.2] at hEmit3
  have hBCases : carry q (Q-2) = 0 ∨ carry q (Q-2) = 1 := by omega
  have hCCases : carry q (Q-3) = 0 ∨ carry q (Q-3) = 1 := by omega
  have hDCases : carry q (Q-4) = 0 ∨ carry q (Q-4) = 1 := by omega
  have hPair3 : q 3 = 5+9*carry q (Q-3) ∧ carry q 4 = carry q (Q-3) := by
    rcases hBCases with hb0 | hb1 <;> rcases hCCases with hc0 | hc1
    all_goals constructor <;> omega
  have hq4B := hq.2.2.1 4 (by omega)
  have hHigh5B := carry_bounded q Q hq.2.2.1 (Q-5) (Nat.sub_le Q 5)
  have hIndex5 : Q-1-4 = Q-5 := by omega
  have hBack4 : carry q (Q-4) = (q 4 + carry q (Q-5)) / 10 := by
    simpa only [hIndex5] using
      (folded_carry_transition q Q 4 (by omega) hq.2.2.2.1).2
  have hLow5Eq : carry q 5 = (q 4 + carry q (Q-3)) / 10 := by
    change (q 4 + carry q 4) / 10 = (q 4 + carry q (Q-3)) / 10
    rw [hPair3.2]
  have hEmit4 := growing_successor_emission q Q 3 hq (by omega) hG
  simp only [Nat.reduceAdd] at hEmit4
  rw [h4, hPair3.1, hPair3.2] at hEmit4
  have hPair4 : q 4 = 8+9*carry q (Q-4) ∧ carry q 5 = carry q (Q-4) := by
    rcases hCCases with hc0 | hc1 <;> rcases hDCases with hd0 | hd1
    all_goals constructor <;> omega
  exact ⟨hq0, hq1, hPair2.1, hPair3.1, hPair4.1,
    hLow1, hLow2, hPair2.2, hPair3.2, hPair4.2, hHigh1⟩

theorem ten_four_six_six_thirteen_incoming_profiles
    (q t : Nat → Nat) (Q T e f : Nat)
    (hq : Admissible Q q) (hQT : nextWidth q Q = T)
    (hqt : ∀ i, i < T → nextColumns q Q i = t i)
    (hT : 8 ≤ T) (he : e ≤ 1) (hf : f ≤ 1)
    (h0 : t 0 = 10) (h1 : t 1 = 4) (h2 : t 2 = 6)
    (h3 : t 3 = 6) (h4 : t 4 = 13)
    (h5 : t 5 = 7+9*e) (h6 : t 6 = 8+9*f) :
    (carry q Q = 0 ∧ Q = T ∧
      [q 0,q 1,q 2,q 3,q 4,q 5,q 6] =
        [5,2,3,3,6,13+5*e,13+5*f-10*e] ∧
      [carry q 0,carry q 1,carry q 2,carry q 3,carry q 4,
        carry q 5,carry q 6,carry q 7] = [0,0,0,0,0,0,1,1-e] ∧
      [carry q Q,carry q (Q-1),carry q (Q-2),carry q (Q-3),
        carry q (Q-4),carry q (Q-5),carry q (Q-6),carry q (Q-7)] =
        [0,0,0,0,0,1,1-e,1-f]) ∨
    (carry q Q = 1 ∧ Q+1 = T ∧
      ∃ a b c d z r : Nat,
        a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ d ≤ 1 ∧ z ≤ 1 ∧ r ≤ 1 ∧
        [carry q Q,carry q (Q-1),carry q (Q-2),carry q (Q-3),
          carry q (Q-4),carry q (Q-5),carry q (Q-6),carry q (Q-7)] =
          [1,1,a,b,c,d,z,r] ∧
        ((e = 0 ∧ f = 1 ∧ c = 1 ∧ d = 0 ∧ z = 0 ∧ 8 ≤ Q ∧
          [q 0,q 1,q 2,q 3,q 4,q 5,q 6] =
            [9,14,1+9*a,5+9*b,17,9,7] ∧
          [carry q 0,carry q 1,carry q 2,carry q 3,carry q 4,
            carry q 5,carry q 6,carry q 7] = [0,0,1,a,b,1,1,0]) ∨
        (e = 1 ∧
          [q 0,q 1,q 2,q 3,q 4,q 5,q 6] =
            [9,14,1+9*a,5+9*b,8+9*c,8+9*d,9*f+9*z] ∧
          [carry q 0,carry q 1,carry q 2,carry q 3,carry q 4,
            carry q 5,carry q 6,carry q 7] = [0,0,1,a,b,c,d,z] ∧
          (f = 0 → z ≤ d ∧ z ≤ r) ∧
          (f = 1 → d ≤ z ∧ r ≤ z)))) := by
  have hQMin : 7 ≤ Q := by
    have hWidth := hQT
    unfold nextWidth at hWidth
    split at hWidth <;> omega
  have hClock := carry_bounded q Q hq.2.2.1 Q (Nat.le_refl Q)
  have hLow0 : carry q 0 = 0 := rfl
  have hECases : e = 0 ∨ e = 1 := by omega
  have hFCases : f = 0 ∨ f = 1 := by omega
  have qOut0 : nextColumns q Q 0 = 10 := (hqt 0 (by omega)).trans h0
  have qOut1 : nextColumns q Q 1 = 4 := (hqt 1 (by omega)).trans h1
  have qOut2 : nextColumns q Q 2 = 6 := (hqt 2 (by omega)).trans h2
  have qOut3 : nextColumns q Q 3 = 6 := (hqt 3 (by omega)).trans h3
  have qOut4 : nextColumns q Q 4 = 13 := (hqt 4 (by omega)).trans h4
  have qOut5 : nextColumns q Q 5 = 7+9*e := (hqt 5 (by omega)).trans h5
  have qOut6 : nextColumns q Q 6 = 8+9*f := (hqt 6 (by omega)).trans h6
  by_cases hNG : carry q Q = 0
  · have hWidth : Q = T := by
      simpa only [nextWidth, hNG, if_true] using hQT
    obtain ⟨q0B, q0LoB, q0HiB, q0Low, q0High, q0Emit⟩ :=
      folded_step q Q 0 (0) (0) (10) hq hNG (by omega)
        hLow0 (by simpa only [Nat.sub_zero] using hNG) qOut0
    simp only [Nat.reduceAdd] at q0LoB q0HiB q0Low q0High q0Emit
    have q0Facts : q 0 = 5 ∧ carry q 1 = 0 ∧ carry q (Q-1) = 0 := by
      refine ⟨?_, ?_, ?_⟩ <;> omega
    obtain ⟨hq0, hqLo1, hqHi1⟩ := q0Facts
    obtain ⟨q1B, q1LoB, q1HiB, q1Low, q1High, q1Emit⟩ :=
      folded_step q Q 1 (0) (0) (4) hq hNG (by omega)
        hqLo1 hqHi1 qOut1
    simp only [Nat.reduceAdd] at q1LoB q1HiB q1Low q1High q1Emit
    have q1Facts : q 1 = 2 ∧ carry q 2 = 0 ∧ carry q (Q-2) = 0 := by
      refine ⟨?_, ?_, ?_⟩ <;> omega
    obtain ⟨hq1, hqLo2, hqHi2⟩ := q1Facts
    obtain ⟨q2B, q2LoB, q2HiB, q2Low, q2High, q2Emit⟩ :=
      folded_step q Q 2 (0) (0) (6) hq hNG (by omega)
        hqLo2 hqHi2 qOut2
    simp only [Nat.reduceAdd] at q2LoB q2HiB q2Low q2High q2Emit
    have q2Facts : q 2 = 3 ∧ carry q 3 = 0 ∧ carry q (Q-3) = 0 := by
      refine ⟨?_, ?_, ?_⟩ <;> omega
    obtain ⟨hq2, hqLo3, hqHi3⟩ := q2Facts
    obtain ⟨q3B, q3LoB, q3HiB, q3Low, q3High, q3Emit⟩ :=
      folded_step q Q 3 (0) (0) (6) hq hNG (by omega)
        hqLo3 hqHi3 qOut3
    simp only [Nat.reduceAdd] at q3LoB q3HiB q3Low q3High q3Emit
    have q3Facts : q 3 = 3 ∧ carry q 4 = 0 ∧ carry q (Q-4) = 0 := by
      refine ⟨?_, ?_, ?_⟩ <;> omega
    obtain ⟨hq3, hqLo4, hqHi4⟩ := q3Facts
    obtain ⟨q4B, q4LoB, q4HiB, q4Low, q4High, q4Emit⟩ :=
      folded_step q Q 4 (0) (0) (13) hq hNG (by omega)
        hqLo4 hqHi4 qOut4
    simp only [Nat.reduceAdd] at q4LoB q4HiB q4Low q4High q4Emit
    have q4Facts : q 4 = 6 ∧ carry q 5 = 0 ∧ carry q (Q-5) = 1 := by
      refine ⟨?_, ?_, ?_⟩ <;> omega
    obtain ⟨hq4, hqLo5, hqHi5⟩ := q4Facts
    obtain ⟨q5B, q5LoB, q5HiB, q5Low, q5High, q5Emit⟩ :=
      folded_step q Q 5 (0) (1) (7+9*e) hq hNG (by omega)
        hqLo5 hqHi5 qOut5
    simp only [Nat.reduceAdd] at q5LoB q5HiB q5Low q5High q5Emit
    have q5Facts : q 5 = 13+5*e ∧ carry q 6 = 1 ∧ carry q (Q-6) = 1-e := by
      rcases hECases with he0 | he1 <;> refine ⟨?_, ?_, ?_⟩ <;> omega
    obtain ⟨hq5, hqLo6, hqHi6⟩ := q5Facts
    obtain ⟨q6B, q6LoB, q6HiB, q6Low, q6High, q6Emit⟩ :=
      folded_step q Q 6 (1) (1-e) (8+9*f) hq hNG (by omega)
        hqLo6 hqHi6 qOut6
    simp only [Nat.reduceAdd] at q6LoB q6HiB q6Low q6High q6Emit
    have q6Facts : q 6 = 13+5*f-10*e ∧ carry q 7 = 1-e ∧ carry q (Q-7) = 1-f := by
      rcases hECases with he0 | he1 <;> rcases hFCases with hf0 | hf1 <;> refine ⟨?_, ?_, ?_⟩ <;> omega
    obtain ⟨hq6, hqLo7, hqHi7⟩ := q6Facts
    refine Or.inl ⟨hNG, hWidth, ?_, ?_, ?_⟩
    · simp only [hq0, hq1, hq2, hq3, hq4, hq5, hq6]
    · simp only [hLow0, hqLo1, hqLo2, hqLo3, hqLo4, hqLo5, hqLo6, hqLo7]
    · simp only [hNG, hqHi1, hqHi2, hqHi3, hqHi4, hqHi5, hqHi6, hqHi7]
  · have hG : carry q Q = 1 := by omega
    have hWidth : Q+1 = T := by
      simpa only [nextWidth, hG, Nat.one_ne_zero, if_false] using hQT
    obtain ⟨hq0, hq1, hq2, hq3, hq4, hLo1, hLo2, hLo3, hLo4, hLo5, hHi1⟩ :=
      growing_prefix_actual_ports q Q hq (by omega) hG qOut0 qOut1 qOut2 qOut3 qOut4
    have hHi2B := carry_bounded q Q hq.2.2.1 (Q-2) (Nat.sub_le Q 2)
    have hHi3B := carry_bounded q Q hq.2.2.1 (Q-3) (Nat.sub_le Q 3)
    have hHi4B := carry_bounded q Q hq.2.2.1 (Q-4) (Nat.sub_le Q 4)
    have hHi5B := carry_bounded q Q hq.2.2.1 (Q-5) (Nat.sub_le Q 5)
    have hHi6B := carry_bounded q Q hq.2.2.1 (Q-6) (Nat.sub_le Q 6)
    have hHi7B := carry_bounded q Q hq.2.2.1 (Q-7) (Nat.sub_le Q 7)
    have hCCases : carry q (Q-4) = 0 ∨ carry q (Q-4) = 1 := by omega
    have hDCases : carry q (Q-5) = 0 ∨ carry q (Q-5) = 1 := by omega
    have hZCases : carry q (Q-6) = 0 ∨ carry q (Q-6) = 1 := by omega
    have hq5B := hq.2.2.1 5 (by omega)
    have hq6B := hq.2.2.1 6 (by omega)
    have hIndex6 : Q-1-5 = Q-6 := by omega
    have hBack5 : carry q (Q-5) = (q 5 + carry q (Q-6)) / 10 := by
      simpa only [hIndex6] using
        (folded_carry_transition q Q 5 (by omega) hq.2.2.2.1).2
    have hLow6Eq : carry q 6 = (q 5 + carry q (Q-4)) / 10 := by
      change (q 5 + carry q 5) / 10 = (q 5 + carry q (Q-4)) / 10
      rw [hLo5]
    have hEmit5 := growing_successor_emission q Q 4 hq (by omega) hG
    simp only [Nat.reduceAdd] at hEmit5
    rw [qOut5, hq4, hLo5] at hEmit5
    have hIndex7 : Q-1-6 = Q-7 := by omega
    have hBack6 : carry q (Q-6) = (q 6 + carry q (Q-7)) / 10 := by
      simpa only [hIndex7] using
        (folded_carry_transition q Q 6 (by omega) hq.2.2.2.1).2
    have hLow7Eq : carry q 7 = (q 6 + carry q 6) / 10 := rfl
    have hEmit6 := growing_successor_emission q Q 5 hq (by omega) hG
    simp only [Nat.reduceAdd] at hEmit6
    rw [qOut6] at hEmit6
    refine Or.inr ⟨hG, hWidth, ?_⟩
    refine ⟨carry q (Q-2), carry q (Q-3), carry q (Q-4), carry q (Q-5),
      carry q (Q-6), carry q (Q-7), hHi2B, hHi3B, hHi4B, hHi5B, hHi6B, hHi7B, ?_, ?_⟩
    · simp only [hG, hHi1]
    · rcases hECases with he0 | he1
      · have hCuts : carry q (Q-4) = 1 ∧ carry q (Q-5) = 0 := by
          rcases hCCases with hc0 | hc1 <;> rcases hDCases with hd0 | hd1
          all_goals constructor <;> omega
        obtain ⟨hC, hD⟩ := hCuts
        have hq5 : q 5 = 9 := by omega
        have hLo6 : carry q 6 = 1 := by omega
        have hZ : carry q (Q-6) = 0 := by omega
        have hEmit6' := hEmit6
        rw [hq5, hLo6, hZ] at hEmit6'
        have hfOne : f = 1 := by omega
        have hq6 : q 6 = 7 := by omega
        have hLo7 : carry q 7 = 0 := by omega
        have hRoom : 8 ≤ Q := by
          by_cases hSeven : Q = 7
          · have hBad : carry q 7 = 1 := by simpa only [hSeven] using hG
            omega
          · omega
        refine Or.inl ⟨he0, hfOne, hC, hD, hZ, hRoom, ?_, ?_⟩
        · simp only [hq0, hq1, hq2, hq3, hq4, hC, hq5, hq6,
            Nat.reduceMul, Nat.reduceAdd]
        · simp only [hLow0, hLo1, hLo2, hLo3, hLo4, hLo5, hC, hLo6, hLo7]
      · have hPair5 : q 5 = 8+9*carry q (Q-5) ∧ carry q 6 = carry q (Q-5) := by
          rcases hCCases with hc0 | hc1 <;> rcases hDCases with hd0 | hd1
          all_goals constructor <;> omega
        have hEmit6' := hEmit6
        rw [hPair5.1, hPair5.2] at hEmit6'
        have hPair6 : q 6 = 9*f+9*carry q (Q-6) ∧ carry q 7 = carry q (Q-6) := by
          rcases hFCases with hf0 | hf1 <;> rcases hDCases with hd0 | hd1 <;>
            rcases hZCases with hz0 | hz1
          all_goals constructor <;> omega
        obtain ⟨hq6, hLo7⟩ := hPair6
        have hFZero : f = 0 → carry q (Q-6) ≤ carry q (Q-5) ∧
            carry q (Q-6) ≤ carry q (Q-7) := by
          intro hf0
          rcases hDCases with hd0 | hd1 <;> rcases hZCases with hz0 | hz1
          all_goals constructor <;> omega
        have hFOne : f = 1 → carry q (Q-5) ≤ carry q (Q-6) ∧
            carry q (Q-7) ≤ carry q (Q-6) := by
          intro hf1
          rcases hDCases with hd0 | hd1 <;> rcases hZCases with hz0 | hz1
          all_goals constructor <;> omega
        refine Or.inr ⟨he1, ?_, ?_, hFZero, hFOne⟩
        · simp only [hq0, hq1, hq2, hq3, hq4, hPair5.1, hq6]
        · simp only [hLow0, hLo1, hLo2, hLo3, hLo4, hLo5, hPair5.2, hLo7]

#print axioms ten_four_six_six_thirteen_incoming_profiles

end P196.Actual196NongrowthAdjacency.ZeroGapTenFourSixSixThirteenIncomingProfiles
