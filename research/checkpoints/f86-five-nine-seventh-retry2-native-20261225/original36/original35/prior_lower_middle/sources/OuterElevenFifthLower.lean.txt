import P196.Actual196NongrowthAdjacency.OuterElevenActual196Residual

/-! SOURCE_ONLY_UNCOMPILED.
Lower bound for the SAME selected actual196 fourth-eleven row under the
complete original0001000 history. No age or fifth premise is added.
The only public endpoint preserves every original carry and palindrome.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenFifthLower

open DecimalDigits FoldedDecimal Lychrel196
open OuterElevenSupport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem quotient_eleven_bit (a : Nat) (ha : a ≤ 1) :
    (11 + a) / 10 = 1 := by
  omega

private theorem emission_eleven_bit (a : Nat) (ha : a ≤ 1) :
    (11 + 1) % 10 + (11 + a) % 10 = 3 + a := by
  omega

private theorem third_seven_zero_highs (h j : Nat)
    (hh : h ≤ 1) (hj : j ≤ 1)
    (he : 7 = (3 + h + 1) % 10 + (3 + h + j) % 10) :
    h = 0 ∧ j = 0 := by
  omega

private theorem eleven_fourth_low (a : Nat) (ha : a ≤ 1) :
    (3 + a + 1) / 10 = 0 := by
  omega

private theorem eleven_fourth_emission (a b : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) :
    (3 + a + 1) % 10 + (3 + a + b) % 10 = 7 + 2 * a + b := by
  omega


private theorem small_fifth_reflected
    (x a b A B y : Nat) (hx : x ≤ 3) (ha : a ≤ 1) (hb : b ≤ 1)
    (hA : A = (x + a) / 10)
    (hy : y = (x + 1) % 10 + (x + a) % 10)
    (hB : B = (y + b) / 10) : A = 0 ∧ B = 0 := by
  omega

private theorem seven_emission (c : Nat) (hc : c ≤ 1) :
    (7 + 0) % 10 + (7 + c) % 10 = 14 ∨
      (7 + 0) % 10 + (7 + c) % 10 = 15 := by
  omega

private theorem fourteen_fifteen_quotient (x a : Nat)
    (hx : x = 14 ∨ x = 15) (ha : a ≤ 1) :
    (x + a) / 10 = 1 := by
  rcases hx with rfl | rfl <;> omega

private theorem fourteen_fifteen_growth (x y : Nat)
    (hx : x = 14 ∨ x = 15)
    (hy : y = (x + 0) % 10 + (7 + 1) % 10) :
    y = 12 ∨ y = 13 := by
  rcases hx with rfl | rfl <;> omega

private theorem twelve_thirteen_quotient (x a : Nat)
    (hx : x = 12 ∨ x = 13) (ha : a ≤ 1) :
    (x + a) / 10 = 1 := by
  rcases hx with rfl | rfl <;> omega

private theorem twelve_thirteen_emission (x a y : Nat)
    (hx : x = 12 ∨ x = 13) (ha : a ≤ 1)
    (hy : y = (x + 0) % 10 + (x + a) % 10) : y ≤ 7 := by
  rcases hx with rfl | rfl <;> omega

private theorem seven_bit_quotient (x a : Nat)
    (hx : x ≤ 7) (ha : a ≤ 1) : (x + a) / 10 = 0 := by
  omega

/-- The SAME physical growth row cannot have prefix(11,2,7,14/15)
before the original two nongrowth scans with a coefficientwise-small output. -/
private theorem physical_bad_fourth
    (A : Nat → Nat) (L : Nat) (hA : Admissible L A) (hL : 4 ≤ L)
    (hg : carry A L = 1)
    (h0 : carry (nextColumns A L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns A L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ i, i < L + 1 →
      nextColumns (nextColumns (nextColumns A L) (L + 1)) (L + 1) i ≤ 9)
    (hA0 : A 0 = 11) (hA1 : A 1 = 2) (hA2 : A 2 = 7)
    (hA3 : A 3 = 14 ∨ A 3 = 15) : False := by
  let B := nextColumns A L
  let C := nextColumns B (L + 1)
  have hLthree : 3 ≤ L := Nat.le_trans (show 3 ≤ 4 from by decide) hL
  have hi1 : 1 < L := Nat.lt_of_lt_of_le (show 1 < 4 from by decide) hL
  have hi2 : 2 < L := Nat.lt_of_lt_of_le (show 2 < 4 from by decide) hL
  have hi3 : 3 < L := Nat.lt_of_lt_of_le (show 3 < 4 from by decide) hL
  have hj1 : 1 < L + 1 := Nat.lt_trans hi1 (Nat.lt_succ_self L)
  have hj2 : 2 < L + 1 := Nat.lt_trans hi2 (Nat.lt_succ_self L)
  have hj3 : 3 < L + 1 := Nat.lt_trans hi3 (Nat.lt_succ_self L)
  have hind2 : L - 1 - 2 = L - 3 := Nat.sub_sub L 1 2
  have hind3 : L - 1 - 3 = L - 4 := Nat.sub_sub L 1 3
  have hbind1 : (L + 1) - 1 - 1 = (L + 1) - 2 := Nat.sub_sub (L + 1) 1 1
  have hbind2 : (L + 1) - 1 - 2 = (L + 1) - 3 := Nat.sub_sub (L + 1) 1 2
  have hbind3 : (L + 1) - 1 - 3 = (L + 1) - 4 := Nat.sub_sub (L + 1) 1 3
  have hB : Admissible (L + 1) B := by
    simpa only [nextWidth, hg, Nat.one_ne_zero, if_false] using
      NormalizationBridge.admissible_next A L hA
  have hC : Admissible (L + 1) C := by
    simpa only [nextWidth, B, h0, if_true] using
      NormalizationBridge.admissible_next B (L + 1) hB
  obtain ⟨_, hB0, hB1, hB2⟩ :=
    OuterElevenForwardPrefix.whole_word_third A L hA hLthree
      hg h0 h1 hsmall hA0 (Or.inl hA1)
  change B 0 = 2 at hB0
  change B 1 = 4 at hB1
  change B 2 = 9 at hB2
  have hlow1 : carry A 1 = 1 := by
    change (A 0 + 0) / 10 = 1
    rw [hA0]
  have hlow2 : carry A 2 = 0 := by
    change (A 1 + carry A 1) / 10 = 0
    rw [hA1, hlow1]
  have hlow3 : carry A 3 = 0 := by
    change (A 2 + carry A 2) / 10 = 0
    rw [hA2, hlow2]
  have hhigh4b := carry_bounded A L hA.2.2.1 (L - 4) (Nat.sub_le L 4)
  have htrans3 := (folded_carry_transition A L 3 hi3 hA.2.2.2.1).2
  rw [hind3] at htrans3
  have hhigh3 : carry A (L - 3) = 1 :=
    htrans3.trans (fourteen_fifteen_quotient _ _ hA3 hhigh4b)
  have hdelay2 := folded_delay_update A L 2 hi2 hA.2.2.2.1
  rw [hind2, hA2, hhigh3] at hdelay2
  have hemit3 := folded_emission_overflow A L 3 hi3 hg
  rw [hlow3, hdelay2] at hemit3
  have hB3 : B 3 = 12 ∨ B 3 = 13 :=
    fourteen_fifteen_growth _ _ hA3 hemit3
  have hBzero : carry B 0 = 0 := rfl
  have hBlow1 : carry B 1 = 0 := by
    change (B 0 + 0) / 10 = 0
    rw [hB0]
  have hBlow2 : carry B 2 = 0 := by
    change (B 1 + carry B 1) / 10 = 0
    rw [hB1, hBlow1]
  have hBlow3 : carry B 3 = 0 := by
    change (B 2 + carry B 2) / 10 = 0
    rw [hB2, hBlow2]
  have hBhigh4b := carry_bounded B (L + 1) hB.2.2.1
    ((L + 1) - 4) (Nat.sub_le (L + 1) 4)
  have hBtrans3 := (folded_carry_transition B (L + 1) 3 hj3 hB.2.2.2.1).2
  rw [hbind3] at hBtrans3
  have hBhigh3 : carry B ((L + 1) - 3) = 1 :=
    hBtrans3.trans (twelve_thirteen_quotient _ _ hB3 hBhigh4b)
  have hBtrans2 := (folded_carry_transition B (L + 1) 2 hj2 hB.2.2.2.1).2
  rw [hbind2, hB2, hBhigh3] at hBtrans2
  have hBhigh2 : carry B ((L + 1) - 2) = 1 := hBtrans2
  have hBtrans1 := (folded_carry_transition B (L + 1) 1 hj1 hB.2.2.2.1).2
  rw [hbind1, hB1, hBhigh2] at hBtrans1
  have hBhigh1 : carry B ((L + 1) - 1) = 0 := hBtrans1
  have hCemit0 := folded_emission_no_overflow B (L + 1) 0 hB.1 hB.2.2.2.1 h0
  have hC0 : C 0 = 4 := by
    simpa only [Nat.sub_zero, hB0, hBzero, hBhigh1] using hCemit0
  have hCemit1 := folded_emission_no_overflow B (L + 1) 1 hj1 hB.2.2.2.1 h0
  rw [hbind1, hB1, hBlow1, hBhigh2] at hCemit1
  have hC1 : C 1 = 9 := hCemit1
  have hCemit2 := folded_emission_no_overflow B (L + 1) 2 hj2 hB.2.2.2.1 h0
  rw [hbind2, hB2, hBlow2, hBhigh3] at hCemit2
  have hC2 : C 2 = 9 := hCemit2
  have hCemit3 := folded_emission_no_overflow B (L + 1) 3 hj3 hB.2.2.2.1 h0
  rw [hbind3, hBlow3] at hCemit3
  have hC3 : C 3 ≤ 7 :=
    twelve_thirteen_emission _ _ _ hB3 hBhigh4b hCemit3
  have hClow1 : carry C 1 = 0 := by
    change (C 0 + 0) / 10 = 0
    rw [hC0]
  have hChigh4b := carry_bounded C (L + 1) hC.2.2.1
    ((L + 1) - 4) (Nat.sub_le (L + 1) 4)
  have hCtrans3 := (folded_carry_transition C (L + 1) 3 hj3 hC.2.2.2.1).2
  rw [hbind3] at hCtrans3
  have hChigh3 : carry C ((L + 1) - 3) = 0 :=
    hCtrans3.trans (seven_bit_quotient _ _ hC3 hChigh4b)
  have hCtrans2 := (folded_carry_transition C (L + 1) 2 hj2 hC.2.2.2.1).2
  rw [hbind2, hC2, hChigh3] at hCtrans2
  have hChigh2 : carry C ((L + 1) - 2) = 0 := hCtrans2
  have hDemit1 := folded_emission_no_overflow C (L + 1) 1 hj1 hC.2.2.2.1 h1
  rw [hbind1, hC1, hClow1, hChigh2] at hDemit1
  have hD1 : nextColumns C (L + 1) 1 = 18 := hDemit1
  have hbound := hsmall 1 hj1
  change nextColumns C (L + 1) 1 ≤ 9 at hbound
  rw [hD1] at hbound
  exact (by decide : ¬ ((18 : Nat) ≤ 9)) hbound

private theorem canonical_bad_fourth
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L) (hL : 4 ≤ L)
    (hg : carry (columnSum d L) L = 1)
    (h0 : carry (nextColumns (columnSum d L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d L) L) (L + 1)) (L + 1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d L) L)
      (L + 1)) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (step (step (step (step n)))))
    (hq0 : columnSum d L 0 = 11) (hq1 : columnSum d L 1 = 2)
    (hq2 : columnSum d L 2 = 7)
    (hq3 : columnSum d L 3 = 14 ∨ columnSum d L 3 = 15) : False := by
  have hc : Canonical (step n) (extended (columnSum d L) L) (L + 1) :=
    canonical_next_overflow n d L hcan hg
  have hpost : nextColumns (columnSum d L) L =
      columnSum (extended (columnSum d L) L) (L + 1) := by
    funext i
    simp only [nextColumns, hg, Nat.one_ne_zero, if_false]
  have hsmall := canonical_three_nongrowth_small (step n)
    (extended (columnSum d L) L) (L + 1) hc
    (by simpa only [hpost] using h0)
    (by simpa only [hpost] using h1)
    (by simpa only [hpost] using h2) hpal
  exact physical_bad_fourth (columnSum d L) L
    (NormalizationBridge.canonical_admissible n d L hcan) hL hg h0 h1
    (by simpa only [hpost] using hsmall) hq0 hq1 hq2 hq3

private theorem physical_small_fifth_bad_fourth
    (U : Nat → Nat) (L : Nat) (hU : Admissible L U) (hL : 5 ≤ L)
    (hcU : carry U L = 0)
    (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hQ : Q U L 0 = 11)
    (hUone : U 1 = 7) (hUtwo : U 2 = 15) (hUthree : U 3 = 11)
    (hQtwo : Q U L 2 = 7) (hx : U 4 ≤ 3) :
    Q U L 3 = 14 ∨ Q U L 3 = 15 := by
  have hLthree : 3 ≤ L := Nat.le_trans (show 3 ≤ 5 from by decide) hL
  have hi1 : 1 < L := Nat.lt_of_lt_of_le (show 1 < 5 from by decide) hL
  have hi2 : 2 < L := Nat.lt_of_lt_of_le (show 2 < 5 from by decide) hL
  have hi3 : 3 < L := Nat.lt_of_lt_of_le (show 3 < 5 from by decide) hL
  have hi4 : 4 < L := Nat.lt_of_lt_of_le (show 4 < 5 from by decide) hL
  have hind1 : L - 1 - 1 = L - 2 := Nat.sub_sub L 1 1
  have hind2 : L - 1 - 2 = L - 3 := Nat.sub_sub L 1 2
  have hind3 : L - 1 - 3 = L - 4 := Nat.sub_sub L 1 3
  have hind4 : L - 1 - 4 = L - 5 := Nat.sub_sub L 1 4
  have hT : Admissible L (T U L) := by
    simpa only [T, nextWidth, hcU, if_true] using
      NormalizationBridge.admissible_next U L hU
  have hR : Admissible L (R U L) := by
    simpa only [R, nextWidth, hcT, if_true] using
      NormalizationBridge.admissible_next (T U L) L hT
  obtain ⟨_, _, _, hUlow1, hTlow1, hRlow1, _, _, _⟩ :=
    outer_chain U L hU hLthree hcU hcT hcR hQ
  have hUlow2 : carry U 2 = 0 := by
    change (U 1 + carry U 1) / 10 = 0
    rw [hUone, hUlow1]
  have hUlow3 : carry U 3 = 1 := by
    change (U 2 + carry U 2) / 10 = 1
    rw [hUtwo, hUlow2]
  have hUlow4 : carry U 4 = 1 := by
    change (U 3 + carry U 3) / 10 = 1
    rw [hUthree, hUlow3]
  have hUhigh4b := carry_bounded U L hU.2.2.1 (L - 4) (Nat.sub_le L 4)
  have hUtrans3 := (folded_carry_transition U L 3 hi3 hU.2.2.2.1).2
  rw [hind3, hUthree] at hUtrans3
  have hUhigh3 : carry U (L - 3) = 1 :=
    hUtrans3.trans (quotient_eleven_bit _ hUhigh4b)
  have hUtrans2 := (folded_carry_transition U L 2 hi2 hU.2.2.2.1).2
  rw [hind2, hUtwo, hUhigh3] at hUtrans2
  have hUhigh2 : carry U (L - 2) = 1 := hUtrans2
  have hTemit1 := folded_emission_no_overflow U L 1 hi1 hU.2.2.2.1 hcU
  rw [hind1, hUone, hUlow1, hUhigh2] at hTemit1
  have hTone : T U L 1 = 15 := hTemit1
  have hTemit2 := folded_emission_no_overflow U L 2 hi2 hU.2.2.2.1 hcU
  rw [hind2, hUtwo, hUlow2, hUhigh3] at hTemit2
  have hTtwo : T U L 2 = 11 := hTemit2
  have hTlow2 : carry (T U L) 2 = 1 := by
    change (T U L 1 + carry (T U L) 1) / 10 = 1
    rw [hTone, hTlow1]
  have hTlow3 : carry (T U L) 3 = 1 := by
    change (T U L 2 + carry (T U L) 2) / 10 = 1
    rw [hTtwo, hTlow2]
  have hThigh3b :=
    carry_bounded (T U L) L hT.2.2.1 (L - 3) (Nat.sub_le L 3)
  have hRhigh3b :=
    carry_bounded (R U L) L hR.2.2.1 (L - 3) (Nat.sub_le L 3)
  have hTtrans2 := (folded_carry_transition (T U L) L 2 hi2 hT.2.2.2.1).2
  rw [hind2, hTtwo] at hTtrans2
  have hThigh2 : carry (T U L) (L - 2) = 1 :=
    hTtrans2.trans (quotient_eleven_bit _ hThigh3b)
  have hRemit1 :=
    folded_emission_no_overflow (T U L) L 1 hi1 hT.2.2.2.1 hcT
  rw [hind1, hTone, hTlow1, hThigh2] at hRemit1
  have hRone : R U L 1 = 11 := hRemit1
  have hRlow2 : carry (R U L) 2 = 1 := by
    change (R U L 1 + carry (R U L) 1) / 10 = 1
    rw [hRone, hRlow1]
  have hRemit2 :=
    folded_emission_no_overflow (T U L) L 2 hi2 hT.2.2.2.1 hcT
  rw [hind2, hTtwo, hTlow2] at hRemit2
  have hRtwo : R U L 2 = 3 + carry (T U L) (L - 3) :=
    hRemit2.trans (emission_eleven_bit _ hThigh3b)
  have hQemit2 :=
    folded_emission_no_overflow (R U L) L 2 hi2 hR.2.2.2.1 hcR
  change Q U L 2 = _ at hQemit2
  rw [hind2, hRlow2, hRtwo, hQtwo] at hQemit2
  obtain ⟨hThigh3, hRhigh3⟩ :=
    third_seven_zero_highs _ _ hThigh3b hRhigh3b hQemit2
  have hThigh4b :=
    carry_bounded (T U L) L hT.2.2.1 (L - 4) (Nat.sub_le L 4)
  have hTemit3 := folded_emission_no_overflow U L 3 hi3 hU.2.2.2.1 hcU
  rw [hind3, hUthree, hUlow3] at hTemit3
  have hTthree : T U L 3 = 3 + carry U (L - 4) :=
    hTemit3.trans (emission_eleven_bit _ hUhigh4b)
  have hTlow4 : carry (T U L) 4 = 0 := by
    change (T U L 3 + carry (T U L) 3) / 10 = 0
    rw [hTthree, hTlow3]
    exact eleven_fourth_low _ hUhigh4b
  have hRemit3 :=
    folded_emission_no_overflow (T U L) L 3 hi3 hT.2.2.2.1 hcT
  rw [hind3, hTthree, hTlow3] at hRemit3
  have hRthree : R U L 3 =
      7 + 2 * carry U (L - 4) + carry (T U L) (L - 4) :=
    hRemit3.trans (eleven_fourth_emission _ _ hUhigh4b hThigh4b)
  have hthird := (folded_carry_transition (R U L) L 3 hi3 hR.2.2.2.1).2
  rw [hind3, hRhigh3, hRthree] at hthird

  have hUtrans4 := (folded_carry_transition U L 4 hi4 hU.2.2.2.1).2
  rw [hind4] at hUtrans4
  have hTemit4 := folded_emission_no_overflow U L 4 hi4 hU.2.2.2.1 hcU
  rw [hind4, hUlow4] at hTemit4
  have hTtrans4 := (folded_carry_transition (T U L) L 4 hi4 hT.2.2.2.1).2
  rw [hind4] at hTtrans4
  obtain ⟨hUhigh4, hThigh4⟩ := small_fifth_reflected
    (U 4) (carry U (L - 5)) (carry (T U L) (L - 5))
    (carry U (L - 4)) (carry (T U L) (L - 4)) (T U L 4)
    hx (carry_bounded U L hU.2.2.1 (L - 5) (Nat.sub_le L 5))
    (carry_bounded (T U L) L hT.2.2.1 (L - 5) (Nat.sub_le L 5))
    hUtrans4 hTemit4 hTtrans4
  have hRthree7 : R U L 3 = 7 := by
    simpa only [hUhigh4, hThigh4, Nat.mul_zero, Nat.add_zero] using hRthree
  have hRtwo3 : R U L 2 = 3 := by
    simpa only [hThigh3, Nat.add_zero] using hRtwo
  have hRlow3 : carry (R U L) 3 = 0 := by
    change (R U L 2 + carry (R U L) 2) / 10 = 0
    rw [hRtwo3, hRlow2]
  have hRhigh4b := carry_bounded (R U L) L hR.2.2.1
    (L - 4) (Nat.sub_le L 4)
  have hQemit3 := folded_emission_no_overflow (R U L) L 3 hi3 hR.2.2.2.1 hcR
  change Q U L 3 = _ at hQemit3
  rw [hind3, hRthree7, hRlow3] at hQemit3
  rcases seven_emission _ hRhigh4b with h14 | h15
  · exact Or.inl (hQemit3.trans h14)
  · exact Or.inr (hQemit3.trans h15)

private theorem seven_index (t : Nat) :
    t + 7 = ((((((t + 1) + 1) + 1) + 1) + 1) + 1) + 1 := by
  omega

theorem actual196_0001000_eleven_fifth_lower
    (t : Nat) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hL : 3 ≤ L)
    (hcU : carry (columnSum d L) L = 0)
    (hcT : carry (T (columnSum d L) L) L = 0)
    (hcR : carry (R (columnSum d L) L) L = 0)
    (hQ : Q (columnSum d L) L 0 = 11)
    (hg : carry (Q (columnSum d L) L) L = 1)
    (h0 : carry (nextColumns (Q (columnSum d L) L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (orbit 196 (t + 7)))
    (hQone : Q (columnSum d L) L 1 = 2)
    (hUthree : columnSum d L 3 = 11) :
    4 ≤ columnSum d L 4 := by
  have hres := OuterElevenActual196Residual.actual196_0001000_residual
    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal
  have hprefix : 4 ≤ L ∧ columnSum d L 0 = 1 ∧
      columnSum d L 1 = 7 ∧ columnSum d L 2 = 15 := by
    rcases hres with hzero | htwo | hnine
    · exact False.elim ((by decide : (0 : Nat) ≠ 2) (hzero.1.symm.trans hQone))
    · obtain ⟨_, hLfour, hUzero, hUone, hUtwo, _⟩ := htwo
      exact ⟨hLfour, hUzero, hUone, hUtwo⟩
    · exact False.elim ((by decide : (9 : Nat) ≠ 2) (hnine.symm.trans hQone))
  obtain ⟨hLfour, hUzero, hUone, hUtwo⟩ := hprefix
  have hU : Admissible L (columnSum d L) :=
    NormalizationBridge.canonical_admissible (orbit 196 t) d L hcan
  have hLfive := DecimalPrefixObstruction.prefix_width_ge_five
    (columnSum d L) L 1 7 15 hU ⟨hL, hUzero, hUone, hUtwo⟩
      (by decide) (by decide)
  obtain ⟨p, W, hp⟩ := canonical_exists
    (orbit 196 (t - 1)) (orbit_positive 196 (by decide) (t - 1))
  have htime : t - 1 + 1 = t := Nat.sub_add_cancel ht
  have horbit := LychrelCertificates.orbit_add 196 (t - 1) 1
  rw [htime] at horbit
  have hstep : step (orbit 196 (t - 1)) = orbit 196 t := by
    change orbit (orbit 196 (t - 1)) 1 = orbit 196 t
    exact horbit.symm
  have htarget : Canonical (step (orbit 196 (t - 1))) d L := by
    rw [hstep]
    exact hcan
  have hpal7 :
      Palindrome (step (step (step (step (step (step (step (orbit 196 t)))))))) := by
    simpa only [seven_index t, orbit] using hpal
  have hpal8 :
      Palindrome (step (step (step (step (step (step (step (step (orbit 196 (t - 1)))))))))) := by
    simpa only [hstep] using hpal7
  have hQtwo := OuterElevenResidualComposition.canonical_successor_two_forces_third_seven
    (orbit 196 (t - 1)) p d W L hp htarget hL hcU hcT hcR hQ
      hg h0 h1 h2 hpal8 hQone
  by_cases hbound : 4 ≤ columnSum d L 4
  · exact hbound
  · have hx : columnSum d L 4 ≤ 3 :=
      Nat.le_of_lt_succ (Nat.lt_of_not_ge hbound)
    have hbad := physical_small_fifth_bad_fourth (columnSum d L) L hU hLfive
      hcU hcT hcR hQ hUone hUtwo hUthree hQtwo hx
    let n := orbit 196 t
    have hTrow : T (columnSum d L) L = columnSum (DecimalDigits.output (columnSum d L)) L := by
      funext i
      simp only [T, nextColumns, hcU, if_true]
    have hRrow : R (columnSum d L) L = columnSum (DecimalDigits.output (T (columnSum d L) L)) L := by
      funext i
      simp only [R, nextColumns, hcT, if_true]
    have hQrow : Q (columnSum d L) L = columnSum (DecimalDigits.output (R (columnSum d L) L)) L := by
      funext i
      simp only [Q, nextColumns, hcR, if_true]
    have hcanT : Canonical (step n) (DecimalDigits.output (columnSum d L)) L :=
      canonical_next_no_overflow n d L hcan hcU
    have hcanR : Canonical (step (step n)) (DecimalDigits.output (T (columnSum d L) L)) L := by
      have h := canonical_next_no_overflow (step n) (DecimalDigits.output (columnSum d L)) L hcanT
        (by rw [← hTrow]; exact hcT)
      simpa only [← hTrow] using h
    have hcanQ : Canonical (step (step (step n)))
        (DecimalDigits.output (R (columnSum d L) L)) L := by
      have h := canonical_next_no_overflow (step (step n))
        (DecimalDigits.output (T (columnSum d L) L)) L hcanR
        (by rw [← hRrow]; exact hcR)
      simpa only [← hRrow] using h
    exact False.elim (canonical_bad_fourth
      (step (step (step n))) (DecimalDigits.output (R (columnSum d L) L)) L
      hcanQ hLfour
      (by rw [← hQrow]; exact hg)
      (by rw [← hQrow]; exact h0)
      (by rw [← hQrow]; exact h1)
      (by rw [← hQrow]; exact h2)
      hpal7
      (by rw [← hQrow]; exact hQ)
      (by rw [← hQrow]; exact hQone)
      (by rw [← hQrow]; exact hQtwo)
      (by rw [← hQrow]; exact hbad))

#print axioms actual196_0001000_eleven_fifth_lower

end P196.Actual196NongrowthAdjacency.OuterElevenFifthLower
