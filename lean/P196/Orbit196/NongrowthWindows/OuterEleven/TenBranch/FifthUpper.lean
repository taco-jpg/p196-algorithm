import P196.Orbit196.NongrowthWindows.OuterEleven.Actual196Residual
import P196.Orbit196.NongrowthWindows.Predecessors.Prefix1715SamePredecessor

/-! SOURCE_ONLY_UNCOMPILED.
The SAME actual196 fourth-ten row has fifth coefficient at most nine.
The incoming interface is reused; the new restriction uses its actual future.
No incoming inverse, finite census, new age premise, or fifth lower bound is added.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenTenFifthUpper

open DecimalDigits FoldedDecimal Lychrel196
open OuterElevenSupport

set_option autoImplicit false
set_option Elab.async false
set_option stderrAsMessages false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem four_or_five (W : Nat) (hW : 4 ≤ W) :
    W = 4 ∨ 5 ≤ W := by
  dbg_trace "P196_TEN_UPPER_STAGE: four_or_five:start"
  omega

private theorem plus_nine_eq_ten (x : Nat) (h : x + 9 = 10) :
    x = 1 := by
  dbg_trace "P196_TEN_UPPER_STAGE: plus_nine_eq_ten:start"
  omega

private theorem fourth_back_indices (L : Nat) (hL : 5 ≤ L) :
    L - 3 + 1 = L - 2 ∧ L - 4 + 1 = L - 3 := by
  dbg_trace "P196_TEN_UPPER_STAGE: fourth_back_indices:start"
  omega

private theorem incoming_upper_scalar (x a u y : Nat)
    (ha : a ≤ 1) (hu : u = x / 10)
    (he : y + 10 * u = x + 1 + a) : y ≤ 11 := by
  dbg_trace "P196_TEN_UPPER_STAGE: incoming_upper_scalar:start"
  omega

private theorem quotient_eleven_bit (a : Nat) (ha : a ≤ 1) :
    (11 + a) / 10 = 1 := by
  dbg_trace "P196_TEN_UPPER_STAGE: quotient_eleven_bit:start"
  omega

private theorem quotient_ten_bit (a : Nat) (ha : a ≤ 1) :
    (10 + a) / 10 = 1 := by
  dbg_trace "P196_TEN_UPPER_STAGE: quotient_ten_bit:start"
  omega

private theorem emission_eleven_bit (a : Nat) (ha : a ≤ 1) :
    (11 + 1) % 10 + (11 + a) % 10 = 3 + a := by
  dbg_trace "P196_TEN_UPPER_STAGE: emission_eleven_bit:start"
  omega

private theorem emission_ten_bit (a : Nat) (ha : a ≤ 1) :
    (10 + 1) % 10 + (10 + a) % 10 = 1 + a := by
  dbg_trace "P196_TEN_UPPER_STAGE: emission_ten_bit:start"
  omega

private theorem third_seven_zero_highs (h j : Nat)
    (hh : h ≤ 1) (hj : j ≤ 1)
    (he : 7 = (3 + h + 1) % 10 + (3 + h + j) % 10) :
    h = 0 ∧ j = 0 := by
  dbg_trace "P196_TEN_UPPER_STAGE: third_seven_zero_highs:start"
  omega

private theorem ten_fourth_low (a : Nat) (ha : a ≤ 1) :
    (1 + a + 1) / 10 = 0 := by
  dbg_trace "P196_TEN_UPPER_STAGE: ten_fourth_low:start"
  omega

private theorem ten_fourth_emission (a b : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) :
    (1 + a + 1) % 10 + (1 + a + b) % 10 = 3 + 2 * a + b := by
  dbg_trace "P196_TEN_UPPER_STAGE: ten_fourth_emission:start"
  omega

private theorem ten_r_fourth_low (a b : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) :
    (3 + 2 * a + b + 0) / 10 = 0 := by
  dbg_trace "P196_TEN_UPPER_STAGE: ten_r_fourth_low:start"
  omega

private theorem ten_q_fourth_emission (a b c : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) :
    (3 + 2 * a + b + 0) % 10 + (3 + 2 * a + b + c) % 10 =
      6 + 4 * a + 2 * b + c := by
  dbg_trace "P196_TEN_UPPER_STAGE: ten_q_fourth_emission:start"
  omega

private theorem large_ten_fifth_cases
    (x a b c A B C y z q3 q4 : Nat)
    (hx0 : 10 ≤ x) (hx1 : x ≤ 11)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hA : A = (x + a) / 10)
    (hy : y = (x + 1) % 10 + (x + a) % 10)
    (hB : B = (y + b) / 10)
    (hz : z = y % 10 + (y + b) % 10)
    (hC : C = (z + c) / 10)
    (hq3 : q3 = 6 + 4 * A + 2 * B + C)
    (hq4 : q4 = z % 10 + (z + c) % 10) :
    q3 = 10 ∨ (q3 = 11 ∧ q4 = 9) := by
  dbg_trace "P196_TEN_UPPER_STAGE: large_ten_fifth_cases:start"
  have hxCases : x = 10 ∨ x = 11 := by
    clear hA hy hB hz hC hq3 hq4
    omega
  have haCases : a = 0 ∨ a = 1 := by
    clear hA hy hB hz hC hq3 hq4
    omega
  have hbCases : b = 0 ∨ b = 1 := by
    clear hA hy hB hz hC hq3 hq4
    omega
  have hcCases : c = 0 ∨ c = 1 := by
    clear hA hy hB hz hC hq3 hq4
    omega
  rcases hxCases with rfl | rfl <;>
    rcases haCases with rfl | rfl <;>
    rcases hbCases with rfl | rfl <;>
    rcases hcCases with rfl | rfl <;>
    subst A <;> subst y <;> subst B <;> subst z <;> subst C <;>
    simp_all

private theorem nine_plus_bit_div (r : Nat) (hr : r ≤ 1) :
    (9 + r) / 10 = r := by
  dbg_trace "P196_TEN_UPPER_STAGE: nine_plus_bit_div:start"
  omega

private theorem four_plus_bit_div (r : Nat) (hr : r ≤ 1) :
    (4 + r) / 10 = 0 := by
  dbg_trace "P196_TEN_UPPER_STAGE: four_plus_bit_div:start"
  omega

private theorem seven_plus_bit_div (r : Nat) (hr : r ≤ 1) :
    (7 + r) / 10 = 0 := by
  dbg_trace "P196_TEN_UPPER_STAGE: seven_plus_bit_div:start"
  omega

private theorem four_emission_bit (r : Nat) (hr : r ≤ 1) :
    (4 + 0) % 10 + (4 + r) % 10 = 8 + r := by
  dbg_trace "P196_TEN_UPPER_STAGE: four_emission_bit:start"
  omega

private theorem nine_emission_bit (r y : Nat) (hr : r ≤ 1)
    (he : y = (9 + 0) % 10 + (9 + r) % 10) :
    y + 9 * r = 18 := by
  dbg_trace "P196_TEN_UPPER_STAGE: nine_emission_bit:start"
  omega

private theorem small_249_high_scalar (r s c1 c2 d1 : Nat)
    (hr : r ≤ 1) (hs : s ≤ 1)
    (hc1 : c1 = 8 + r) (hc2 : c2 + 9 * r = 18)
    (hd1 : d1 = c1 % 10 + (c1 + (c2 + s) / 10) % 10)
    (hsmall : d1 ≤ 9) : r = 1 := by
  dbg_trace "P196_TEN_UPPER_STAGE: small_249_high_scalar:start"
  by_cases hr0 : r = 0
  · have hc1Eight : c1 = 8 := by omega
    have hc2Eighteen : c2 = 18 := by omega
    have hdSeventeen : d1 = 17 := by omega
    omega
  · omega

private theorem forbidden_forward_scalar
    (z w l4 l5 h3 d B3 B4 e e5 : Nat)
    (hcase : z = 10 ∨ (z = 11 ∧ w = 9))
    (hd : d ≤ 1) (he : e ≤ 1) (he5 : e5 ≤ 1)
    (hl4 : l4 = z / 10) (hl5 : l5 = (w + l4) / 10)
    (hh3 : h3 = (z + d) / 10)
    (hB3 : B3 + 10 * l4 = z + 7 + h3)
    (hB4 : B4 + 10 * (l5 + h3) = w + z + l4 + d)
    (hport3 : 1 = (B3 + e) / 10)
    (hport4 : e = (B4 + e5) / 10) : False := by
  dbg_trace "P196_TEN_UPPER_STAGE: forbidden_forward_scalar:start"
  rcases hcase with hz | ⟨hz, hw⟩
  · have hBthree : B3 = 8 := by omega
    omega
  · have hBthree : B3 = 9 := by omega
    have heOne : e = 1 := by omega
    have hBfour : B4 ≤ 2 := by omega
    omega

private theorem not_le_nine (x : Nat) (h : ¬ x ≤ 9) : 10 ≤ x := by
  dbg_trace "P196_TEN_UPPER_STAGE: not_le_nine:start"
  omega

private theorem seven_index (t : Nat) :
    t + 7 = ((((((t + 1) + 1) + 1) + 1) + 1) + 1) + 1 := by
  dbg_trace "P196_TEN_UPPER_STAGE: seven_index:start"
  omega

private theorem incoming_ten_output_upper
    (q : Nat → Nat) (W L : Nat) (ha : Admissible W q)
    (hinc : P196.Direct196Nongrowth.Prefix1715SamePredecessor.Incoming q W L 10) :
    nextColumns q W 4 ≤ 11 := by
  dbg_trace "P196_TEN_UPPER_STAGE: incoming_ten_output_upper:start"
  obtain ⟨hWfour, _hWidth, hg, hq0, _hq1, _hq2, hq3add,
    _hl1, _hl2, _hl3, hl4, _hh1, _hh2, hh3⟩ := hinc
  have hq3 : q 3 = 1 := plus_nine_eq_ten _ hq3add
  have hWfive : 5 ≤ W := by
    rcases four_or_five W hWfour with hWeq | hWfive
    · have h03 : q 0 = q 3 := by
        simpa only [hWeq] using ha.2.2.2.1 0 ha.1
      exact False.elim ((by decide : (10 : Nat) ≠ 1)
        (hq0.symm.trans (h03.trans hq3)))
    · exact hWfive
  have hi4 : 4 < W := Nat.lt_of_lt_of_le (by decide : 4 < 5) hWfive
  have hback := (fourth_back_indices W hWfive).2
  dbg_trace "P196_TEN_UPPER_STAGE: incoming_ten_output_upper:growth_emission"
  have he := next_column_overflow_interior q W 4 (by decide) hi4 ha.2.2.2.1 hg
  rw [show 4 - 1 = 3 from rfl, hback, hq3, hl4, hh3] at he
  simp only [Nat.add_zero] at he
  have hl5 : carry q 5 = q 4 / 10 := by
    change (q 4 + carry q 4) / 10 = q 4 / 10
    rw [hl4, Nat.add_zero]
  dbg_trace "P196_TEN_UPPER_STAGE: incoming_ten_output_upper:scalar_join"
  exact incoming_upper_scalar (q 4) (carry q (W - 4)) (carry q 5)
    (nextColumns q W 4)
    (carry_bounded q W ha.2.2.1 (W - 4) (Nat.sub_le W 4)) hl5 he

private theorem physical_ten_large_fifth_cases
    (U : Nat → Nat) (L : Nat) (hU : Admissible L U) (hL : 5 ≤ L)
    (hcU : carry U L = 0)
    (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hQ : Q U L 0 = 11)
    (hUone : U 1 = 7) (hUtwo : U 2 = 15) (hUthree : U 3 = 10)
    (hQtwo : Q U L 2 = 7) (hx0 : 10 ≤ U 4) (hx1 : U 4 ≤ 11) :
    Q U L 3 = 10 ∨ (Q U L 3 = 11 ∧ Q U L 4 = 9) := by
  dbg_trace "P196_TEN_UPPER_STAGE: physical_ten_large_fifth_cases:start"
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
  dbg_trace "P196_TEN_UPPER_STAGE: physical_ten_large_fifth_cases:outer_chain"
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
    hUtrans3.trans (quotient_ten_bit _ hUhigh4b)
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
  dbg_trace "P196_TEN_UPPER_STAGE: physical_ten_large_fifth_cases:third_restriction"
  have hQemit2 :=
    folded_emission_no_overflow (R U L) L 2 hi2 hR.2.2.2.1 hcR
  change Q U L 2 = _ at hQemit2
  rw [hind2, hRlow2, hRtwo, hQtwo] at hQemit2
  obtain ⟨hThigh3, _hRhigh3⟩ :=
    third_seven_zero_highs _ _ hThigh3b hRhigh3b hQemit2
  have hThigh4b :=
    carry_bounded (T U L) L hT.2.2.1 (L - 4) (Nat.sub_le L 4)
  dbg_trace "P196_TEN_UPPER_STAGE: physical_ten_large_fifth_cases:fourth_emission"
  have hTemit3 := folded_emission_no_overflow U L 3 hi3 hU.2.2.2.1 hcU
  rw [hind3, hUthree, hUlow3] at hTemit3
  have hTthree : T U L 3 = 1 + carry U (L - 4) :=
    hTemit3.trans (emission_ten_bit _ hUhigh4b)
  have hTlow4 : carry (T U L) 4 = 0 := by
    change (T U L 3 + carry (T U L) 3) / 10 = 0
    rw [hTthree, hTlow3]
    exact ten_fourth_low _ hUhigh4b
  have hRemit3 :=
    folded_emission_no_overflow (T U L) L 3 hi3 hT.2.2.2.1 hcT
  rw [hind3, hTthree, hTlow3] at hRemit3
  have hRthree : R U L 3 =
      3 + 2 * carry U (L - 4) + carry (T U L) (L - 4) :=
    hRemit3.trans (ten_fourth_emission _ _ hUhigh4b hThigh4b)
  have hRtwoExact : R U L 2 = 3 := by
    simpa only [hThigh3, Nat.add_zero] using hRtwo
  have hRlow3 : carry (R U L) 3 = 0 := by
    change (R U L 2 + carry (R U L) 2) / 10 = 0
    rw [hRtwoExact, hRlow2]
  have hRlow4 : carry (R U L) 4 = 0 := by
    change (R U L 3 + carry (R U L) 3) / 10 = 0
    rw [hRthree, hRlow3]
    exact ten_r_fourth_low _ _ hUhigh4b hThigh4b
  have hRhigh4b :=
    carry_bounded (R U L) L hR.2.2.1 (L - 4) (Nat.sub_le L 4)
  have hQemit3 :=
    folded_emission_no_overflow (R U L) L 3 hi3 hR.2.2.2.1 hcR
  rw [hind3, hRthree, hRlow3] at hQemit3
  have hQthree : Q U L 3 =
      6 + 4 * carry U (L - 4) + 2 * carry (T U L) (L - 4) +
        carry (R U L) (L - 4) :=
    hQemit3.trans (ten_q_fourth_emission _ _ _ hUhigh4b hThigh4b hRhigh4b)

  dbg_trace "P196_TEN_UPPER_STAGE: physical_ten_large_fifth_cases:fifth_transition"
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
  have hQemit4 :=
    folded_emission_no_overflow (R U L) L 4 hi4 hR.2.2.2.1 hcR
  rw [hind4, hRlow4, Nat.add_zero] at hQemit4
  dbg_trace "P196_TEN_UPPER_STAGE: physical_ten_large_fifth_cases:scalar_join"
  exact large_ten_fifth_cases
    (U 4) (carry U (L - 5)) (carry (T U L) (L - 5))
    (carry (R U L) (L - 5)) (carry U (L - 4))
    (carry (T U L) (L - 4)) (carry (R U L) (L - 4))
    (T U L 4) (R U L 4) (Q U L 3) (Q U L 4) hx0 hx1
    (carry_bounded U L hU.2.2.1 (L - 5) (Nat.sub_le L 5))
    (carry_bounded (T U L) L hT.2.2.1 (L - 5) (Nat.sub_le L 5))
    (carry_bounded (R U L) L hR.2.2.1 (L - 5) (Nat.sub_le L 5))
    hUtrans4 hTemit4 hTtrans4 hRemit4 hRtrans4 hQthree hQemit4

private theorem physical_249_reflected_high
    (B : Nat → Nat) (N : Nat) (hB : Admissible N B) (hN : 4 ≤ N)
    (hcB : carry B N = 0)
    (hcC : carry (nextColumns B N) N = 0)
    (hsmall : nextColumns (nextColumns B N) N 1 ≤ 9)
    (hBzero : B 0 = 2) (hBone : B 1 = 4) (hBtwo : B 2 = 9) :
    carry B (N - 3) = 1 := by
  dbg_trace "P196_TEN_UPPER_STAGE: physical_249_reflected_high:start"
  let C := nextColumns B N
  have hi1 : 1 < N := Nat.lt_of_lt_of_le (by decide : 1 < 4) hN
  have hi2 : 2 < N := Nat.lt_of_lt_of_le (by decide : 2 < 4) hN
  have hind1 : N - 1 - 1 = N - 2 := Nat.sub_sub N 1 1
  have hind2 : N - 1 - 2 = N - 3 := Nat.sub_sub N 1 2
  have hC : Admissible N C := by
    simpa only [nextWidth, hcB, if_true] using
      NormalizationBridge.admissible_next B N hB
  have hBlow1 : carry B 1 = 0 := by
    change (B 0 + 0) / 10 = 0
    rw [hBzero]
  have hBlow2 : carry B 2 = 0 := by
    change (B 1 + carry B 1) / 10 = 0
    rw [hBone, hBlow1]
  have hr := carry_bounded B N hB.2.2.1 (N - 3) (Nat.sub_le N 3)
  have hBtrans2 := (folded_carry_transition B N 2 hi2 hB.2.2.2.1).2
  rw [hind2, hBtwo] at hBtrans2
  have hBhigh2 : carry B (N - 2) = carry B (N - 3) :=
    hBtrans2.trans (nine_plus_bit_div _ hr)
  have hBtrans1 := (folded_carry_transition B N 1 hi1 hB.2.2.2.1).2
  rw [hind1, hBone, hBhigh2] at hBtrans1
  have hBhigh1 : carry B (N - 1) = 0 :=
    hBtrans1.trans (four_plus_bit_div _ hr)
  have hCemit0 := folded_emission_no_overflow B N 0 hB.1 hB.2.2.2.1 hcB
  rw [Nat.sub_zero, hBzero, hBhigh1] at hCemit0
  have hCzero : C 0 = 4 := hCemit0
  have hClow1 : carry C 1 = 0 := by
    change (C 0 + 0) / 10 = 0
    rw [hCzero]
  have hCemit1 := folded_emission_no_overflow B N 1 hi1 hB.2.2.2.1 hcB
  rw [hind1, hBone, hBlow1, hBhigh2] at hCemit1
  have hCone : C 1 = 8 + carry B (N - 3) :=
    hCemit1.trans (four_emission_bit _ hr)
  have hCemit2 := folded_emission_no_overflow B N 2 hi2 hB.2.2.2.1 hcB
  rw [hind2, hBtwo, hBlow2] at hCemit2
  have hCtwo : C 2 + 9 * carry B (N - 3) = 18 :=
    nine_emission_bit _ _ hr hCemit2
  have hs := carry_bounded C N hC.2.2.1 (N - 3) (Nat.sub_le N 3)
  have hCtrans2 := (folded_carry_transition C N 2 hi2 hC.2.2.2.1).2
  rw [hind2] at hCtrans2
  have hDemit1 :=
    folded_emission_no_overflow C N 1 hi1 hC.2.2.2.1 hcC
  rw [hind1, hClow1, hCtrans2, Nat.add_zero] at hDemit1
  dbg_trace "P196_TEN_UPPER_STAGE: physical_249_reflected_high:scalar_join"
  exact small_249_high_scalar
    (carry B (N - 3)) (carry C (N - 3)) (C 1) (C 2)
    (nextColumns C N 1) hr hs hCone hCtwo hDemit1 hsmall

private theorem canonical_1000_forbidden_fourth_fifth
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L) (hL : 5 ≤ L)
    (hg : carry (columnSum d L) L = 1)
    (h0 : carry (nextColumns (columnSum d L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d L) L)
      (L + 1)) (L + 1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d L) L)
      (L + 1)) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (step (step (step (step n)))))
    (hq0 : columnSum d L 0 = 11) (hq1 : columnSum d L 1 = 2)
    (hq2 : columnSum d L 2 = 7)
    (hcase : columnSum d L 3 = 10 ∨
      (columnSum d L 3 = 11 ∧ columnSum d L 4 = 9)) : False := by
  dbg_trace "P196_TEN_UPPER_STAGE: canonical_1000_forbidden_fourth_fifth:start"
  let q := columnSum d L
  let B := nextColumns q L
  have hq : Admissible L q :=
    NormalizationBridge.canonical_admissible n d L hcan
  have hB : Admissible (L + 1) B := by
    simpa only [nextWidth, show carry q L = 1 from hg,
      Nat.one_ne_zero, if_false] using
      NormalizationBridge.admissible_next q L hq
  have hBcan : Canonical (step n) (extended q L) (L + 1) :=
    canonical_next_overflow n d L hcan hg
  have hBrow : B = columnSum (extended q L) (L + 1) := by
    funext i
    simp only [B, nextColumns, show carry q L = 1 from hg,
      Nat.one_ne_zero, if_false]
  dbg_trace "P196_TEN_UPPER_STAGE: canonical_1000_forbidden_fourth_fifth:terminal_small"
  have hsmall := canonical_three_nongrowth_small
    (step n) (extended q L) (L + 1) hBcan
    (by rw [← hBrow]; exact h0)
    (by rw [← hBrow]; exact h1)
    (by rw [← hBrow]; exact h2) hpal
  have hsmallB : ∀ i, i < L + 1 →
      nextColumns (nextColumns B (L + 1)) (L + 1) i ≤ 9 := by
    simpa only [← hBrow] using hsmall
  dbg_trace "P196_TEN_UPPER_STAGE: canonical_1000_forbidden_fourth_fifth:accepted_prefix"
  obtain ⟨_hthirdCases, hBzero, hBone, hBtwo⟩ :=
    OuterElevenForwardPrefix.canonical_1000_third n d L hcan
      (Nat.le_trans (by decide : 3 ≤ 5) hL)
      hg h0 h1 h2 hpal hq0 (Or.inl hq1)
  have hNfour : 4 ≤ L + 1 :=
    Nat.le_trans (Nat.le_trans (by decide : 4 ≤ 5) hL) (Nat.le_succ L)
  have hi1N : 1 < L + 1 :=
    Nat.lt_of_lt_of_le (by decide : 1 < 4) hNfour
  have hport := physical_249_reflected_high B (L + 1) hB hNfour
    h0 h1 (hsmallB 1 hi1N) hBzero hBone hBtwo

  have hi2 : 2 < L := Nat.lt_of_lt_of_le (by decide : 2 < 5) hL
  have hi3 : 3 < L := Nat.lt_of_lt_of_le (by decide : 3 < 5) hL
  have hi4 : 4 < L := Nat.lt_of_lt_of_le (by decide : 4 < 5) hL
  have hi3N : 3 < L + 1 := Nat.lt_trans hi3 (Nat.lt_succ_self L)
  have hi4N : 4 < L + 1 := Nat.lt_trans hi4 (Nat.lt_succ_self L)
  have hind2 : L - 1 - 2 = L - 3 := Nat.sub_sub L 1 2
  have hind3 : L - 1 - 3 = L - 4 := Nat.sub_sub L 1 3
  have hback := fourth_back_indices L hL
  have hBindex3 : L + 1 - 1 - 3 = L + 1 - 4 := Nat.sub_sub (L + 1) 1 3
  have hBindex4 : L + 1 - 1 - 4 = L + 1 - 5 := Nat.sub_sub (L + 1) 1 4
  have hlow1 : carry q 1 = 1 := by
    change (q 0 + 0) / 10 = 1
    rw [show q 0 = 11 from hq0]
  have hlow2 : carry q 2 = 0 := by
    change (q 1 + carry q 1) / 10 = 0
    rw [show q 1 = 2 from hq1, hlow1]
  have hlow3 : carry q 3 = 0 := by
    change (q 2 + carry q 2) / 10 = 0
    rw [show q 2 = 7 from hq2, hlow2]
  have hlow4 : carry q 4 = q 3 / 10 := by
    change (q 3 + carry q 3) / 10 = q 3 / 10
    rw [hlow3, Nat.add_zero]
  have hlow5 : carry q 5 = (q 4 + carry q 4) / 10 := rfl
  have hhigh3b := carry_bounded q L hq.2.2.1 (L - 3) (Nat.sub_le L 3)
  have htrans2 := (folded_carry_transition q L 2 hi2 hq.2.2.2.1).2
  rw [hind2, show q 2 = 7 from hq2] at htrans2
  have hhigh2 : carry q (L - 2) = 0 :=
    htrans2.trans (seven_plus_bit_div _ hhigh3b)
  have htrans3 := (folded_carry_transition q L 3 hi3 hq.2.2.2.1).2
  rw [hind3] at htrans3
  have he3 := next_column_overflow_interior q L 3 (by decide) hi3 hq.2.2.2.1 hg
  rw [show 3 - 1 = 2 from rfl, hback.1, show q 2 = 7 from hq2,
    hlow3, hhigh2] at he3
  simp only [Nat.add_zero] at he3
  have he4 := next_column_overflow_interior q L 4 (by decide) hi4 hq.2.2.2.1 hg
  rw [show 4 - 1 = 3 from rfl, hback.2] at he4
  have hBtrans3 := (folded_carry_transition B (L + 1) 3 hi3N hB.2.2.2.1).2
  rw [hBindex3, hport] at hBtrans3
  have hBtrans4 := (folded_carry_transition B (L + 1) 4 hi4N hB.2.2.2.1).2
  rw [hBindex4] at hBtrans4
  dbg_trace "P196_TEN_UPPER_STAGE: canonical_1000_forbidden_fourth_fifth:scalar_join"
  exact forbidden_forward_scalar
    (q 3) (q 4) (carry q 4) (carry q 5) (carry q (L - 3))
    (carry q (L - 4)) (B 3) (B 4)
    (carry B (L + 1 - 4)) (carry B (L + 1 - 5)) hcase
    (carry_bounded q L hq.2.2.1 (L - 4) (Nat.sub_le L 4))
    (carry_bounded B (L + 1) hB.2.2.1 (L + 1 - 4) (Nat.sub_le (L + 1) 4))
    (carry_bounded B (L + 1) hB.2.2.1 (L + 1 - 5) (Nat.sub_le (L + 1) 5))
    hlow4 hlow5 htrans3 he3 he4 hBtrans3 hBtrans4

theorem actual196_0001000_ten_fifth_upper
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
    (hUthree : columnSum d L 3 = 10) :
    columnSum d L 4 ≤ 9 := by
  dbg_trace "P196_TEN_UPPER_STAGE: actual196_0001000_ten_fifth_upper:start"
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
  dbg_trace "P196_TEN_UPPER_STAGE: actual196_0001000_ten_fifth_upper:actual_predecessor"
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
  dbg_trace "P196_TEN_UPPER_STAGE: actual196_0001000_ten_fifth_upper:same_incoming"
  have hinc :
      P196.Direct196Nongrowth.Prefix1715SamePredecessor.Incoming
        (columnSum p W) W L 10 := by
    simpa only [hUthree] using
      P196.Direct196Nongrowth.Prefix1715SamePredecessor.actual196_same_predecessor
        t p d W L hp hcan hLfour hUzero hUone hUtwo
        (by rw [hUthree]; decide)
  have hpredGrow : carry (columnSum p W) W = 1 := hinc.2.2.1
  have hnextCan :
      Canonical (step (orbit 196 (t - 1)))
        (extended (columnSum p W) W) (W + 1) :=
    canonical_next_overflow (orbit 196 (t - 1)) p W hp hpredGrow
  have hnextRow : nextColumns (columnSum p W) W =
      columnSum (extended (columnSum p W) W) (W + 1) := by
    funext i
    simp only [nextColumns, hpredGrow, Nat.one_ne_zero, if_false]
  obtain ⟨_hNextWidth, hNextColumns⟩ :=
    DecimalPrefixObstruction.canonical_columns_agree
      (step (orbit 196 (t - 1))) (extended (columnSum p W) W) d
      (W + 1) L hnextCan htarget
  have hi4pred : 4 < W + 1 :=
    Nat.lt_of_lt_of_le (by decide : 4 < 5) (Nat.succ_le_succ hinc.1)
  dbg_trace "P196_TEN_UPPER_STAGE: actual196_0001000_ten_fifth_upper:incoming_upper"
  have hUpper : columnSum d L 4 ≤ 11 := by
    rw [← hNextColumns 4 hi4pred, ← hnextRow]
    exact incoming_ten_output_upper (columnSum p W) W L
      (NormalizationBridge.canonical_admissible (orbit 196 (t - 1)) p W hp) hinc
  by_cases hx : columnSum d L 4 ≤ 9
  · exact hx
  · have hcases := physical_ten_large_fifth_cases (columnSum d L) L hU hLfive
      hcU hcT hcR hQ hUone hUtwo hUthree hQtwo
      (not_le_nine _ hx) hUpper
    dbg_trace "P196_TEN_UPPER_STAGE: actual196_0001000_ten_fifth_upper:canonical_future"
    have hTrow : T (columnSum d L) L = columnSum (DecimalDigits.output (columnSum d L)) L := by
      funext i
      simp only [T, nextColumns, hcU, if_true]
    have hRrow : R (columnSum d L) L = columnSum (DecimalDigits.output (T (columnSum d L) L)) L := by
      funext i
      simp only [R, nextColumns, hcT, if_true]
    have hQrow : Q (columnSum d L) L = columnSum (DecimalDigits.output (R (columnSum d L) L)) L := by
      funext i
      simp only [Q, nextColumns, hcR, if_true]
    have hcanT : Canonical (step (orbit 196 t)) (DecimalDigits.output (columnSum d L)) L :=
      canonical_next_no_overflow (orbit 196 t) d L hcan hcU
    have hcanR : Canonical (step (step (orbit 196 t))) (DecimalDigits.output (T (columnSum d L) L)) L := by
      have h := canonical_next_no_overflow (step (orbit 196 t)) (DecimalDigits.output (columnSum d L)) L hcanT
        (by rw [← hTrow]; exact hcT)
      simpa only [← hTrow] using h
    have hcanQ : Canonical (step (step (step (orbit 196 t))))
        (DecimalDigits.output (R (columnSum d L) L)) L := by
      have h := canonical_next_no_overflow (step (step (orbit 196 t)))
        (DecimalDigits.output (T (columnSum d L) L)) L hcanR
        (by rw [← hRrow]; exact hcR)
      simpa only [← hRrow] using h

    dbg_trace "P196_TEN_UPPER_STAGE: actual196_0001000_ten_fifth_upper:final_future_apply"
    apply False.elim
    apply canonical_1000_forbidden_fourth_fifth
      (step (step (step (orbit 196 t))))
      (DecimalDigits.output (R (columnSum d L) L)) L hcanQ hLfive
    · rw [← hQrow]
      exact hg
    · rw [← hQrow]
      exact h0
    · rw [← hQrow]
      exact h1
    · rw [← hQrow]
      exact h2
    · exact hpal7
    · rw [← hQrow]
      exact hQ
    · rw [← hQrow]
      exact hQone
    · rw [← hQrow]
      exact hQtwo
    · simpa only [← hQrow] using hcases


#print axioms actual196_0001000_ten_fifth_upper

end P196.Actual196NongrowthAdjacency.OuterElevenTenFifthUpper
