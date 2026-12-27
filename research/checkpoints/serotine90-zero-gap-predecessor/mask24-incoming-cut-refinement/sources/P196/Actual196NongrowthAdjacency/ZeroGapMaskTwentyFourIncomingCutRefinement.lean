import P196.Actual196NongrowthAdjacency.ZeroGapTenFourSixSixThirteenIncomingProfiles

/-!
SOURCE_ONLY_NATIVE_PENDING.
For the SAME target prefix [10,4,6,6,13,16,8], preserve the complete
one-edge profile and its actual carry correlations. Two older admissible
physical edges force the growing profile's reflected cut c to satisfy c<=b.
Both first-edge clocks remain. No local realization, actual196 occurrence,
global invariant, or first-growth exclusion is asserted.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapMaskTwentyFourIncomingCutRefinement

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

private theorem growing_nine_fourteen_one_or_ten_five_seventeen_impossible
    (p : Nat → Nat) (P a : Nat) (hp : Admissible P p) (hP : 5 ≤ P)
    (_ha : a ≤ 1) (hG : carry p P = 1)
    (h0 : nextColumns p P 0 = 9)
    (h1 : nextColumns p P 1 = 14)
    (h2 : nextColumns p P 2 = 1+9*a)
    (h3 : nextColumns p P 3 = 5)
    (h4 : nextColumns p P 4 = 17) : False := by
  have hBound := hp.2.2.1
  have hCarry := carry_bounded p P hBound
  have hHi1B := hCarry (P-1) (Nat.sub_le P 1)
  have hHi2B := hCarry (P-2) (Nat.sub_le P 2)
  have hHi3B := hCarry (P-3) (Nat.sub_le P 3)
  have hHi4B := hCarry (P-4) (Nat.sub_le P 4)
  have hp0B := hBound 0 (by omega)
  have hOuter := next_column_overflow_outer p P (by omega) hG
  rw [h0] at hOuter
  have hLo1Eq : carry p 1 = p 0 / 10 := rfl
  have hBack0 : 1 = (p 0 + carry p (P-1)) / 10 := by
    simpa only [Nat.sub_zero, hG] using
      (folded_carry_transition p P 0 (by omega) hp.2.2.2.1).2
  have hp0 : p 0 = 18 := by omega
  have hLo1 : carry p 1 = 1 := by omega
  have hp1B := hBound 1 (by omega)
  have hBack1 : carry p (P-1) = (p 1 + carry p (P-2)) / 10 := by
    simpa only [show P-1-1=P-2 by omega] using
      (folded_carry_transition p P 1 (by omega) hp.2.2.2.1).2
  have hLo2Eq : carry p 2 = (p 1 + 1) / 10 := by
    change (p 1 + carry p 1) / 10 = (p 1 + 1) / 10
    rw [hLo1]
  have hEmit1 := growing_successor_emission p P 0 hp (by omega) hG
  simp only [Nat.reduceAdd] at hEmit1
  rw [h1, hp0, hLo1] at hEmit1
  have hHi1Cases : carry p (P-1)=0 ∨ carry p (P-1)=1 := by omega
  have hHi2Cases : carry p (P-2)=0 ∨ carry p (P-2)=1 := by omega
  have hHi3Cases : carry p (P-3)=0 ∨ carry p (P-3)=1 := by omega
  have hPair1 : p 1 = 5+9*carry p (P-1) ∧
      carry p 2 = carry p (P-1) := by
    rcases hHi1Cases with hb0 | hb1 <;> constructor <;> omega
  have hp2B := hBound 2 (by omega)
  have hBack2 : carry p (P-2) = (p 2 + carry p (P-3)) / 10 := by
    simpa only [show P-1-2=P-3 by omega] using
      (folded_carry_transition p P 2 (by omega) hp.2.2.2.1).2
  have hLo3Eq : carry p 3 = (p 2 + carry p (P-1)) / 10 := by
    change (p 2 + carry p 2) / 10 = (p 2 + carry p (P-1)) / 10
    rw [hPair1.2]
  have hEmit2 := growing_successor_emission p P 1 hp (by omega) hG
  simp only [Nat.reduceAdd] at hEmit2
  rw [h2, hPair1.1, hPair1.2] at hEmit2
  have haOne : a = 1 := by
    rcases hHi1Cases with hb0 | hb1 <;>
      rcases hHi2Cases with hc0 | hc1 <;> omega
  have hPair2 : p 2 = 5+9*carry p (P-2) ∧
      carry p 3 = carry p (P-2) := by
    rcases hHi1Cases with hb0 | hb1 <;>
      rcases hHi2Cases with hc0 | hc1
    all_goals constructor <;> omega
  have hp3B := hBound 3 (by omega)
  have hBack3 : carry p (P-3) = (p 3 + carry p (P-4)) / 10 := by
    simpa only [show P-1-3=P-4 by omega] using
      (folded_carry_transition p P 3 (by omega) hp.2.2.2.1).2
  have hLo4Eq : carry p 4 = (p 3 + carry p (P-2)) / 10 := by
    change (p 3 + carry p 3) / 10 = (p 3 + carry p (P-2)) / 10
    rw [hPair2.2]
  have hEmit3 := growing_successor_emission p P 2 hp (by omega) hG
  simp only [Nat.reduceAdd] at hEmit3
  rw [h3, hPair2.1, hPair2.2] at hEmit3
  have hPair3 : p 3 = 9*carry p (P-3) ∧
      carry p 4 = carry p (P-3) := by
    rcases hHi2Cases with hc0 | hc1 <;>
      rcases hHi3Cases with hd0 | hd1
    all_goals constructor <;> omega
  have hDelay : (p 3 + carry p (P-4)) % 10 ≤ 1 := by
    rcases hHi3Cases with hd0 | hd1
    · have hp3 : p 3 = 0 := by omega
      rw [hp3]
      simp only [Nat.zero_add]
      omega
    · have hp3 : p 3 = 9 := by omega
      have hHi4 : carry p (P-4) = 1 := by omega
      rw [hp3, hHi4]
      decide
  have hEmit4 := growing_successor_emission p P 3 hp (by omega) hG
  simp only [Nat.reduceAdd] at hEmit4
  rw [h4] at hEmit4
  have hDigit := Nat.mod_lt (p 4 + carry p 4) (by decide : 0 < 10)
  omega

private theorem nongrowing_nine_fourteen_one_or_ten_five_seventeen
    (p : Nat → Nat) (P a : Nat) (hp : Admissible P p) (hP : 5 ≤ P)
    (_ha : a ≤ 1) (hNG : carry p P = 0)
    (h0 : nextColumns p P 0 = 9)
    (h1 : nextColumns p P 1 = 14)
    (h2 : nextColumns p P 2 = 1+9*a)
    (h3 : nextColumns p P 3 = 5)
    (h4 : nextColumns p P 4 = 17) :
    p 0 = 4 ∧ p 1 = 17 ∧ p 2 = 4*a ∧
      p 3 = 2+10*a ∧ p 4 = 18 := by
  have hLow0 : carry p 0 = 0 := rfl
  have haCases : a=0 ∨ a=1 := by omega
  obtain ⟨b0, bl0, bh0, el0, eh0, ee0⟩ :=
    folded_step p P 0 0 0 9 hp hNG (by omega)
      hLow0 (by simpa only [Nat.sub_zero] using hNG) h0
  simp only [Nat.reduceAdd] at bl0 bh0 el0 eh0 ee0
  have hCell0 : p 0=4 ∧ carry p 1=0 ∧ carry p (P-1)=1 := by
    refine ⟨?_, ?_, ?_⟩ <;> omega
  obtain ⟨hp0, hLow1, hHigh1⟩ := hCell0
  obtain ⟨b1, bl1, bh1, el1, eh1, ee1⟩ :=
    folded_step p P 1 0 1 14 hp hNG (by omega) hLow1 hHigh1 h1
  simp only [Nat.reduceAdd] at bl1 bh1 el1 eh1 ee1
  have hCell1 : p 1=17 ∧ carry p 2=1 ∧ carry p (P-2)=0 := by
    refine ⟨?_, ?_, ?_⟩ <;> omega
  obtain ⟨hp1, hLow2, hHigh2⟩ := hCell1
  obtain ⟨b2, bl2, bh2, el2, eh2, ee2⟩ :=
    folded_step p P 2 1 0 (1+9*a) hp hNG (by omega) hLow2 hHigh2 h2
  simp only [Nat.reduceAdd] at bl2 bh2 el2 eh2 ee2
  have hCell2 : p 2=4*a ∧ carry p 3=0 ∧ carry p (P-3)=a := by
    rcases haCases with ha0 | ha1 <;> refine ⟨?_, ?_, ?_⟩ <;> omega
  obtain ⟨hp2, hLow3, hHigh3⟩ := hCell2
  obtain ⟨b3, bl3, bh3, el3, eh3, ee3⟩ :=
    folded_step p P 3 0 a 5 hp hNG (by omega) hLow3 hHigh3 h3
  simp only [Nat.reduceAdd] at bl3 bh3 el3 eh3 ee3
  have hCell3 : p 3=2+10*a ∧ carry p 4=a ∧ carry p (P-4)=1 := by
    rcases haCases with ha0 | ha1 <;> refine ⟨?_, ?_, ?_⟩ <;> omega
  obtain ⟨hp3, hLow4, hHigh4⟩ := hCell3
  obtain ⟨b4, bl4, bh4, el4, eh4, ee4⟩ :=
    folded_step p P 4 a 1 17 hp hNG (by omega) hLow4 hHigh4 h4
  simp only [Nat.reduceAdd] at bl4 bh4 el4 eh4 ee4
  have hp4 : p 4=18 := by
    rcases haCases with ha0 | ha1 <;> omega
  exact ⟨hp0, hp1, hp2, hp3, hp4⟩

private theorem four_seventeen_family_no_incoming
    (x : Nat → Nat) (X a : Nat) (hx : Admissible X x) (hX : 5 ≤ X)
    (_ha : a ≤ 1)
    (h0 : nextColumns x X 0 = 4)
    (h1 : nextColumns x X 1 = 17)
    (h2 : nextColumns x X 2 = 4*a)
    (h3 : nextColumns x X 3 = 2+10*a)
    (h4 : nextColumns x X 4 = 18) : False := by
  have hClock := carry_bounded x X hx.2.2.1 X (Nat.le_refl X)
  have haCases : a=0 ∨ a=1 := by omega
  by_cases hNG : carry x X = 0
  · have hLow0 : carry x 0 = 0 := rfl
    obtain ⟨b0, bl0, bh0, el0, eh0, ee0⟩ :=
      folded_step x X 0 0 0 4 hx hNG (by omega)
        hLow0 (by simpa only [Nat.sub_zero] using hNG) h0
    simp only [Nat.reduceAdd] at bl0 bh0 el0 eh0 ee0
    have hCell0 : x 0=2 ∧ carry x 1=0 ∧ carry x (X-1)=0 := by
      refine ⟨?_, ?_, ?_⟩ <;> omega
    obtain ⟨hx0, hLow1, hHigh1⟩ := hCell0
    obtain ⟨b1, bl1, bh1, el1, eh1, ee1⟩ :=
      folded_step x X 1 0 0 17 hx hNG (by omega) hLow1 hHigh1 h1
    simp only [Nat.reduceAdd] at bl1 bh1 el1 eh1 ee1
    have hCell1 : x 1=8 ∧ carry x 2=0 ∧ carry x (X-2)=1 := by
      refine ⟨?_, ?_, ?_⟩ <;> omega
    obtain ⟨hx1, hLow2, hHigh2⟩ := hCell1
    obtain ⟨b2, bl2, bh2, el2, eh2, ee2⟩ :=
      folded_step x X 2 0 1 (4*a) hx hNG (by omega) hLow2 hHigh2 h2
    simp only [Nat.reduceAdd] at bl2 bh2 el2 eh2 ee2
    have hCell2 : x 2=10+2*a ∧ carry x 3=1 ∧ carry x (X-3)=0 := by
      rcases haCases with ha0 | ha1 <;> refine ⟨?_, ?_, ?_⟩ <;> omega
    obtain ⟨hx2, hLow3, hHigh3⟩ := hCell2
    obtain ⟨b3, bl3, bh3, el3, eh3, ee3⟩ :=
      folded_step x X 3 1 0 (2+10*a) hx hNG (by omega) hLow3 hHigh3 h3
    simp only [Nat.reduceAdd] at bl3 bh3 el3 eh3 ee3
    have hCell3 : x 3=5*a ∧ carry x 4=0 ∧ carry x (X-4)=1 := by
      rcases haCases with ha0 | ha1 <;> refine ⟨?_, ?_, ?_⟩ <;> omega
    obtain ⟨hx3, hLow4, hHigh4⟩ := hCell3
    obtain ⟨b4, bl4, bh4, el4, eh4, ee4⟩ :=
      folded_step x X 4 0 1 18 hx hNG (by omega) hLow4 hHigh4 h4
    simp only [Nat.reduceAdd] at bl4 bh4 el4 eh4 ee4
    omega
  · have hG : carry x X = 1 := by omega
    have hx0B := hx.2.2.1 0 (by omega)
    have hHi1B := carry_bounded x X hx.2.2.1 (X-1) (Nat.sub_le X 1)
    have hOuter := next_column_overflow_outer x X (by omega) hG
    rw [h0] at hOuter
    have hLo1Eq : carry x 1 = x 0 / 10 := rfl
    have hBack0 : 1 = (x 0 + carry x (X-1)) / 10 := by
      simpa only [Nat.sub_zero, hG] using
        (folded_carry_transition x X 0 (by omega) hx.2.2.2.1).2
    have hx0 : x 0 = 13 := by omega
    have hEmit1 := growing_successor_emission x X 0 hx (by omega) hG
    simp only [Nat.reduceAdd] at hEmit1
    rw [h1, hx0] at hEmit1
    have hDelay : (13 + carry x (X-1)) % 10 ≤ 4 := by omega
    have hDigit := Nat.mod_lt (x 1 + carry x 1) (by decide : 0 < 10)
    omega

theorem mask_twenty_four_incoming_profile_with_cut_restriction
    (x p q t : Nat → Nat) (X P Q T : Nat)
    (hx : Admissible X x) (hp : Admissible P p) (hq : Admissible Q q)
    (hXP : nextWidth x X = P) (hPQ : nextWidth p P = Q)
    (hQT : nextWidth q Q = T)
    (hxp : ∀ i, i < P → nextColumns x X i = p i)
    (hpq : ∀ i, i < Q → nextColumns p P i = q i)
    (hqt : ∀ i, i < T → nextColumns q Q i = t i)
    (hT : 8 ≤ T)
    (h0 : t 0 = 10) (h1 : t 1 = 4) (h2 : t 2 = 6)
    (h3 : t 3 = 6) (h4 : t 4 = 13) (h5 : t 5 = 16) (h6 : t 6 = 8) :
    (carry q Q = 0 ∧ Q = T ∧
      [q 0,q 1,q 2,q 3,q 4,q 5,q 6] = [5,2,3,3,6,18,3] ∧
      [carry q 0,carry q 1,carry q 2,carry q 3,carry q 4,
        carry q 5,carry q 6,carry q 7] = [0,0,0,0,0,0,1,0] ∧
      [carry q Q,carry q (Q-1),carry q (Q-2),carry q (Q-3),
        carry q (Q-4),carry q (Q-5),carry q (Q-6),carry q (Q-7)] =
        [0,0,0,0,0,1,0,1]) ∨
    (carry q Q = 1 ∧ Q+1 = T ∧
      ∃ a b c d z r : Nat,
        a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ d ≤ 1 ∧ z ≤ 1 ∧ r ≤ 1 ∧
        [carry q Q,carry q (Q-1),carry q (Q-2),carry q (Q-3),
          carry q (Q-4),carry q (Q-5),carry q (Q-6),carry q (Q-7)] =
          [1,1,a,b,c,d,z,r] ∧
        [q 0,q 1,q 2,q 3,q 4,q 5,q 6] =
          [9,14,1+9*a,5+9*b,8+9*c,8+9*d,9*z] ∧
        [carry q 0,carry q 1,carry q 2,carry q 3,carry q 4,
          carry q 5,carry q 6,carry q 7] = [0,0,1,a,b,c,d,z] ∧
        z ≤ d ∧ z ≤ r ∧ c ≤ b) := by
  have hQ : 7 ≤ Q := by
    have hWidth := hQT
    unfold nextWidth at hWidth
    split at hWidth <;> omega
  have hP : 6 ≤ P := by
    have hWidth := hPQ
    unfold nextWidth at hWidth
    split at hWidth <;> omega
  have hX : 5 ≤ X := by
    have hWidth := hXP
    unfold nextWidth at hWidth
    split at hWidth <;> omega
  have hProfile :=
    ZeroGapTenFourSixSixThirteenIncomingProfiles.ten_four_six_six_thirteen_incoming_profiles
      q t Q T 1 0 hq hQT hqt hT (by decide) (by decide)
      h0 h1 h2 h3 h4 (by simpa using h5) (by simpa using h6)
  rcases hProfile with hNG | hG
  · obtain ⟨hNG, hWidth, hCoeffs, hLow, hHigh⟩ := hNG
    refine Or.inl ⟨hNG, hWidth, ?_, ?_, ?_⟩
    · simpa using hCoeffs
    · simpa using hLow
    · simpa using hHigh
  · obtain ⟨hG, hWidth, a, b, c, d, z, r, ha, hb, hc, hd, hz, hr,
      hHigh, hCases⟩ := hG
    rcases hCases with hZero | hOne
    · obtain ⟨hBad, _⟩ := hZero
      omega
    · obtain ⟨_hOne, hCoeffs, hLow, hZeroCorr, _hOneCorr⟩ := hOne
      have hCorr := hZeroCorr (by decide)
      obtain ⟨hq0, hTail1⟩ := List.cons.inj hCoeffs
      obtain ⟨hq1, hTail2⟩ := List.cons.inj hTail1
      obtain ⟨hq2, hTail3⟩ := List.cons.inj hTail2
      obtain ⟨hq3, hTail4⟩ := List.cons.inj hTail3
      have hq4 := (List.cons.inj hTail4).1
      have hCB : c ≤ b := by
        by_cases hbZero : b=0
        · by_cases hcZero : c=0
          · omega
          · have hcOne : c=1 := by omega
            have hq3Five : q 3=5 := by omega
            have hq4Seventeen : q 4=17 := by omega
            have pOut0 : nextColumns p P 0=9 := (hpq 0 (by omega)).trans hq0
            have pOut1 : nextColumns p P 1=14 := (hpq 1 (by omega)).trans hq1
            have pOut2 : nextColumns p P 2=1+9*a := (hpq 2 (by omega)).trans hq2
            have pOut3 : nextColumns p P 3=5 := (hpq 3 (by omega)).trans hq3Five
            have pOut4 : nextColumns p P 4=17 := (hpq 4 (by omega)).trans hq4Seventeen
            have pClock := carry_bounded p P hp.2.2.1 P (Nat.le_refl P)
            have pNG : carry p P=0 := by
              by_cases hPN : carry p P=0
              · exact hPN
              · have hPG : carry p P=1 := by omega
                exact False.elim
                  (growing_nine_fourteen_one_or_ten_five_seventeen_impossible
                    p P a hp (by omega) ha hPG
                    pOut0 pOut1 pOut2 pOut3 pOut4)
            obtain ⟨hp0, hp1, hp2, hp3, hp4⟩ :=
              nongrowing_nine_fourteen_one_or_ten_five_seventeen
                p P a hp (by omega) ha pNG pOut0 pOut1 pOut2 pOut3 pOut4
            exact False.elim (four_seventeen_family_no_incoming
              x X a hx hX ha
              ((hxp 0 (by omega)).trans hp0)
              ((hxp 1 (by omega)).trans hp1)
              ((hxp 2 (by omega)).trans hp2)
              ((hxp 3 (by omega)).trans hp3)
              ((hxp 4 (by omega)).trans hp4))
        · omega
      refine Or.inr ⟨hG, hWidth, a, b, c, d, z, r,
        ha, hb, hc, hd, hz, hr, hHigh, ?_, hLow, hCorr.1, hCorr.2, hCB⟩
      simpa using hCoeffs

#print axioms mask_twenty_four_incoming_profile_with_cut_restriction

end P196.Actual196NongrowthAdjacency.ZeroGapMaskTwentyFourIncomingCutRefinement
