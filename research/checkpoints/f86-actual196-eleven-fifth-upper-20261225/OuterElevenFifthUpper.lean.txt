import P196.Actual196NongrowthAdjacency.OuterElevenActual196Residual

/-! SOURCE_ONLY_UNCOMPILED.
Conditional forward fifth upper bound for the SAME actual196 fourth-eleven row.
No incoming inverse is reproved and no age or fifth-coordinate premise is added.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenFifthUpper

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

/-- Pure Nat consequence of the three SAME reflected-carry transitions. -/
private theorem eleven_fifth_upper_scalar
    (x a b c A B C y z : Nat)
    (hx : x ≤ 18) (ha : a ≤ 1)
    (hA : A = (x + a) / 10)
    (hthird : 0 = (7 + 2 * A + B + C) / 10)
    (hy : y = (x + 1) % 10 + (x + a) % 10)
    (hB : B = (y + b) / 10)
    (hz : z = y % 10 + (y + b) % 10)
    (hC : C = (z + c) / 10) : x ≤ 11 := by
  by_cases hx11 : x ≤ 11
  · exact hx11
  · have hx12 : 12 ≤ x := by omega
    have hAone : A = 1 := by omega
    have hBzero : B = 0 := by omega
    have hCzero : C = 0 := by omega
    have hyLower : 5 ≤ y := by omega
    have hyUpper : y ≤ 9 := by omega
    have hzLower : 10 ≤ z := by omega
    omega

private theorem physical_eleven_fifth_upper
    (U : Nat → Nat) (L : Nat) (hU : Admissible L U) (hL : 5 ≤ L)
    (hcU : carry U L = 0)
    (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hQ : Q U L 0 = 11)
    (hUone : U 1 = 7) (hUtwo : U 2 = 15) (hUthree : U 3 = 11)
    (hQtwo : Q U L 2 = 7) : U 4 ≤ 11 := by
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
  obtain ⟨_hThigh3, hRhigh3⟩ :=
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
  have hRemit4 :=
    folded_emission_no_overflow (T U L) L 4 hi4 hT.2.2.2.1 hcT
  rw [hind4, hTlow4, Nat.add_zero] at hRemit4
  have hRtrans4 := (folded_carry_transition (R U L) L 4 hi4 hR.2.2.2.1).2
  rw [hind4] at hRtrans4
  exact eleven_fifth_upper_scalar
    (U 4) (carry U (L - 5)) (carry (T U L) (L - 5))
    (carry (R U L) (L - 5)) (carry U (L - 4))
    (carry (T U L) (L - 4)) (carry (R U L) (L - 4))
    (T U L 4) (R U L 4)
    (hU.2.2.1 4 hi4)
    (carry_bounded U L hU.2.2.1 (L - 5) (Nat.sub_le L 5))
    hUtrans4 hthird hTemit4 hTtrans4 hRemit4 hRtrans4

private theorem seven_index (t : Nat) :
    t + 7 = ((((((t + 1) + 1) + 1) + 1) + 1) + 1) + 1 := by
  omega

theorem actual196_0001000_eleven_fifth_upper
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
    columnSum d L 4 ≤ 11 := by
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
  exact physical_eleven_fifth_upper (columnSum d L) L hU hLfive
    hcU hcT hcR hQ hUone hUtwo hUthree hQtwo

#print axioms actual196_0001000_eleven_fifth_upper

end P196.Actual196NongrowthAdjacency.OuterElevenFifthUpper
