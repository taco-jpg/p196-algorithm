import P196.Orbit196.NongrowthWindows.OuterEleven.Actual196Residual
import P196.Orbit196.NongrowthWindows.Predecessors.TenFifthSamePredecessors

/-! SOURCE_ONLY_UNCOMPILED.
The original actual196 0001000 history with Q1=2 and U3=10 is retained.
The explicit conditional branch U4=9 forces the SAME U5 to be eight or nine.
Accepted TenFifth history is reused at r=9; no fifth lower bound is invented.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenTenNinthSixth

open DecimalDigits FoldedDecimal Lychrel196
open OuterElevenSupport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem fourth_back_indices (L : Nat) (hL : 5 ≤ L) :
    L - 3 + 1 = L - 2 ∧ L - 4 + 1 = L - 3 := by omega

private theorem quotient_eleven_bit (a : Nat) (ha : a ≤ 1) :
    (11 + a) / 10 = 1 := by omega

private theorem quotient_ten_bit (a : Nat) (ha : a ≤ 1) :
    (10 + a) / 10 = 1 := by omega

private theorem emission_eleven_bit (a : Nat) (ha : a ≤ 1) :
    (11 + 1) % 10 + (11 + a) % 10 = 3 + a := by omega

private theorem emission_ten_bit (a : Nat) (ha : a ≤ 1) :
    (10 + 1) % 10 + (10 + a) % 10 = 1 + a := by omega

private theorem third_seven_zero_highs (h j : Nat)
    (hh : h ≤ 1) (hj : j ≤ 1)
    (he : 7 = (3 + h + 1) % 10 + (3 + h + j) % 10) :
    h = 0 ∧ j = 0 := by omega

private theorem ten_fourth_low (a : Nat) (ha : a ≤ 1) :
    (1 + a + 1) / 10 = 0 := by omega

private theorem ten_fourth_emission (a b : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) :
    (1 + a + 1) % 10 + (1 + a + b) % 10 = 3 + 2 * a + b := by omega

private theorem ten_r_fourth_low (a b : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) :
    (3 + 2 * a + b + 0) / 10 = 0 := by omega

private theorem ten_q_fourth_emission (a b c : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) :
    (3 + 2 * a + b + 0) % 10 + (3 + 2 * a + b + c) % 10 =
      6 + 4 * a + 2 * b + c := by omega

private theorem nine_plus_bit_div (r : Nat) (hr : r ≤ 1) :
    (9 + r) / 10 = r := by omega

private theorem four_plus_bit_div (r : Nat) (hr : r ≤ 1) :
    (4 + r) / 10 = 0 := by omega

private theorem seven_plus_bit_div (r : Nat) (hr : r ≤ 1) :
    (7 + r) / 10 = 0 := by omega

private theorem four_emission_bit (r : Nat) (hr : r ≤ 1) :
    (4 + 0) % 10 + (4 + r) % 10 = 8 + r := by omega

private theorem nine_emission_bit (r y : Nat) (hr : r ≤ 1)
    (he : y = (9 + 0) % 10 + (9 + r) % 10) :
    y + 9 * r = 18 := by omega

private theorem small_249_high_scalar (r s c1 c2 d1 : Nat)
    (hr : r ≤ 1) (hs : s ≤ 1)
    (hc1 : c1 = 8 + r) (hc2 : c2 + 9 * r = 18)
    (hd1 : d1 = c1 % 10 + (c1 + (c2 + s) / 10) % 10)
    (hsmall : d1 ≤ 9) : r = 1 := by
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
  rcases hcase with hz | ⟨hz, hw⟩
  · have hBthree : B3 = 8 := by omega
    omega
  · have hBthree : B3 = 9 := by omega
    have heOne : e = 1 := by omega
    have hBfour : B4 ≤ 2 := by omega
    omega

private theorem seven_index (t : Nat) :
    t + 7 = ((((((t + 1) + 1) + 1) + 1) + 1) + 1) + 1 := by omega

private theorem five_or_six (L : Nat) (hL : 5 ≤ L) :
    L = 5 ∨ 6 ≤ L := by omega

private theorem fifth_coordinate_of_five (q : Nat → Nat) (a b c d e : Nat)
    (h : [q 0, q 1, q 2, q 3, q 4] = [a, b, c, d, e]) : q 4 = e := by
  exact (List.cons.inj (List.cons.inj (List.cons.inj
    (List.cons.inj (List.cons.inj h).2).2).2).2).1

private theorem sixth_back_index (W : Nat) (hW : 7 ≤ W) :
    W - 5 + 1 = W - 4 := by omega

private theorem incoming_seventeen_lower (x a u y : Nat)
    (hu : u = (x + 1) / 10)
    (he : y + 10 * (u + 1) = x + 17 + 1 + a) : 7 ≤ y := by omega

private theorem ninth_fifth_zero_or_ten
    (a b c A B C y z q3 : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hA : A = (9 + a) / 10)
    (hy : y = (9 + 1) % 10 + (9 + a) % 10)
    (hB : B = (y + b) / 10)
    (hz : z = y % 10 + (y + b) % 10)
    (hC : C = (z + c) / 10)
    (hq3 : q3 = 6 + 4 * A + 2 * B + C) :
    a = 0 ∨ q3 = 10 := by
  by_cases ha0 : a = 0
  · exact Or.inl ha0
  · have ha1 : a = 1 := by omega
    have hA1 : A = 1 := by omega
    have hy0 : y = 0 := by omega
    have hB0 : B = 0 := by omega
    have hz1 : z ≤ 1 := by omega
    have hC0 : C = 0 := by omega
    exact Or.inr (by omega)

private theorem zero_reflected_sixth_upper (x p : Nat)
    (h : 0 = (x + p) / 10) : x ≤ 9 := by omega

private theorem seventh_sixth_emission (p : Nat) (hp : p ≤ 1) :
    (7 + 1) % 10 + (7 + p) % 10 = 15 + p := by omega

private theorem fifteen_bits_div (p q : Nat) (hp : p ≤ 1) (hq : q ≤ 1) :
    (15 + p + q) / 10 = 1 := by omega

private theorem fifteen_bits_emission (p q : Nat) (hp : p ≤ 1) (hq : q ≤ 1) :
    (15 + p + 0) % 10 + (15 + p + q) % 10 = 10 + 2 * p + q := by omega

private theorem ten_bits_div (p q r : Nat)
    (hp : p ≤ 1) (hq : q ≤ 1) (hr : r ≤ 1) :
    (10 + 2 * p + q + r) / 10 = 1 := by omega

private theorem ten_bits_emission_upper (p q r : Nat)
    (hp : p ≤ 1) (hq : q ≤ 1) (hr : r ≤ 1) :
    (10 + 2 * p + q + 0) % 10 + (10 + 2 * p + q + r) % 10 ≤ 7 := by omega

private theorem small_sixth_div (x r : Nat) (hx : x ≤ 7) (hr : r ≤ 1) :
    (x + r) / 10 = 0 := by omega

private theorem nine_plus_zero_div : (9 + 0) / 10 = 0 := rfl

private theorem eight_or_nine (x : Nat) (hlow : 7 ≤ x) (hupp : x ≤ 9)
    (hne : x ≠ 7) : x = 8 ∨ x = 9 := by omega

private theorem nat_next_lower (x y l r a b : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1)
    (he : y + 10 * (a + b) = 2 * x + l + r) :
    2 * x ≤ y + 20 := by
  omega

private theorem nat_two_next_large (x y z : Nat)
    (hx : x = 18) (hxy : 2 * x ≤ y + 20)
    (hyz : 2 * y ≤ z + 20) : 12 ≤ z := by
  omega

private theorem nat_large_not_low (x : Nat) (hlarge : 12 ≤ x)
    (hlow : x ≤ 9) : False := by
  omega

private theorem physical_next_lower
    (q : Nat → Nat) (L i : Nat) (hi : i < L)
    (hbound : ∀ j, j < L → q j ≤ 18)
    (hsym : ∀ j, j < L → q j = q (L - 1 - j))
    (hc : carry q L = 0) :
    2 * q i ≤ nextColumns q L i + 20 := by
  exact nat_next_lower (q i) (nextColumns q L i)
    (carry q i) (carry q (L - 1 - i))
    (carry q (i + 1)) (carry q (L - i))
    (carry_bounded q L hbound (i + 1) (Nat.succ_le_of_lt hi))
    (carry_bounded q L hbound (L - i) (Nat.sub_le L i))
    (next_column_no_overflow q L i hi hsym hc)

private theorem physical_ten_fifth_data
    (U : Nat → Nat) (L : Nat) (hU : Admissible L U) (hL : 5 ≤ L)
    (hcU : carry U L = 0)
    (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hQ : Q U L 0 = 11)
    (hUone : U 1 = 7) (hUtwo : U 2 = 15) (hUthree : U 3 = 10)
    (hQtwo : Q U L 2 = 7) :
    carry U 4 = 1 ∧ carry (T U L) 4 = 0 ∧ carry (R U L) 4 = 0 ∧
    Q U L 3 =
      6 + 4 * carry U (L - 4) + 2 * carry (T U L) (L - 4) +
        carry (R U L) (L - 4) ∧
    carry U (L - 4) = (U 4 + carry U (L - 5)) / 10 ∧
    T U L 4 = (U 4 + 1) % 10 + (U 4 + carry U (L - 5)) % 10 ∧
    carry (T U L) (L - 4) = (T U L 4 + carry (T U L) (L - 5)) / 10 ∧
    R U L 4 = T U L 4 % 10 + (T U L 4 + carry (T U L) (L - 5)) % 10 ∧
    carry (R U L) (L - 4) = (R U L 4 + carry (R U L) (L - 5)) / 10 ∧
    Q U L 4 = R U L 4 % 10 + (R U L 4 + carry (R U L) (L - 5)) % 10 := by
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
  have hQemit2 :=
    folded_emission_no_overflow (R U L) L 2 hi2 hR.2.2.2.1 hcR
  change Q U L 2 = _ at hQemit2
  rw [hind2, hRlow2, hRtwo, hQtwo] at hQemit2
  obtain ⟨hThigh3, _hRhigh3⟩ :=
    third_seven_zero_highs _ _ hThigh3b hRhigh3b hQemit2
  have hThigh4b :=
    carry_bounded (T U L) L hT.2.2.1 (L - 4) (Nat.sub_le L 4)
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
  exact ⟨hUlow4, hTlow4, hRlow4, hQthree, hUtrans4, hTemit4,
    hTtrans4, hRemit4, hRtrans4, hQemit4⟩

private theorem incoming_ninth_sixth_lower
    (q : Nat → Nat) (W : Nat) (ha : Admissible W q) (hW : 7 ≤ W)
    (hg : carry q W = 1) (hq4 : q 4 = 17)
    (hl5 : carry q 5 = 1) (hh4 : carry q (W - 4) = 1) :
    7 ≤ nextColumns q W 5 := by
  have hi5 : 5 < W := Nat.lt_of_lt_of_le (by decide : 5 < 7) hW
  have he := next_column_overflow_interior q W 5 (by decide) hi5 ha.2.2.2.1 hg
  rw [show 5 - 1 = 4 from rfl, sixth_back_index W hW, hq4, hl5, hh4] at he
  have hl6 : carry q 6 = (q 5 + 1) / 10 := by
    change (q 5 + carry q 5) / 10 = (q 5 + 1) / 10
    rw [hl5]
  exact incoming_seventeen_lower (q 5) (carry q (W - 5)) (carry q 6)
    (nextColumns q W 5) hl6 he

private theorem physical_ten_ninth_seventh_forward
    (U : Nat → Nat) (L : Nat) (hU : Admissible L U) (hL : 6 ≤ L)
    (hcU : carry U L = 0)
    (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hUfour : U 4 = 9) (hUfive : U 5 = 7)
    (hUlow4 : carry U 4 = 1)
    (hTlow4 : carry (T U L) 4 = 0)
    (hRlow4 : carry (R U L) 4 = 0)
    (hUhigh4 : carry U (L - 4) = 0)
    (hQthree : Q U L 3 =
      6 + 4 * carry U (L - 4) + 2 * carry (T U L) (L - 4) +
        carry (R U L) (L - 4))
    (hTfour : T U L 4 = 9)
    (hRfour : R U L 4 =
      T U L 4 % 10 + (T U L 4 + carry (T U L) (L - 5)) % 10)
    (hQfour : Q U L 4 =
      R U L 4 % 10 + (R U L 4 + carry (R U L) (L - 5)) % 10) :
    Q U L 3 = 9 ∧ Q U L 4 = 9 ∧ Q U L 5 ≤ 7 := by
  have hi5 : 5 < L := Nat.lt_of_lt_of_le (by decide : 5 < 6) hL
  have hind5 : L - 1 - 5 = L - 6 := Nat.sub_sub L 1 5
  have hT : Admissible L (T U L) := by
    simpa only [T, nextWidth, hcU, if_true] using
      NormalizationBridge.admissible_next U L hU
  have hR : Admissible L (R U L) := by
    simpa only [R, nextWidth, hcT, if_true] using
      NormalizationBridge.admissible_next (T U L) L hT
  have hp := carry_bounded U L hU.2.2.1 (L - 6) (Nat.sub_le L 6)
  have hq := carry_bounded (T U L) L hT.2.2.1 (L - 6) (Nat.sub_le L 6)
  have hr := carry_bounded (R U L) L hR.2.2.1 (L - 6) (Nat.sub_le L 6)
  have hUlow5 : carry U 5 = 1 := by
    change (U 4 + carry U 4) / 10 = 1
    rw [hUfour, hUlow4]
  have hTlow5 : carry (T U L) 5 = 0 := by
    change (T U L 4 + carry (T U L) 4) / 10 = 0
    rw [hTfour, hTlow4]
  have hTemit5 := folded_emission_no_overflow U L 5 hi5 hU.2.2.2.1 hcU
  rw [hind5, hUfive, hUlow5] at hTemit5
  have hTfive : T U L 5 = 15 + carry U (L - 6) :=
    hTemit5.trans (seventh_sixth_emission _ hp)
  have hTtrans5 := (folded_carry_transition (T U L) L 5 hi5 hT.2.2.2.1).2
  rw [hind5, hTfive] at hTtrans5
  have hThigh5 : carry (T U L) (L - 5) = 1 :=
    hTtrans5.trans (fifteen_bits_div _ _ hp hq)
  have hRfour9 : R U L 4 = 9 := by
    simpa only [hTfour, hThigh5] using hRfour
  have hRlow5 : carry (R U L) 5 = 0 := by
    change (R U L 4 + carry (R U L) 4) / 10 = 0
    rw [hRfour9, hRlow4]
  have hRemit5 := folded_emission_no_overflow (T U L) L 5 hi5 hT.2.2.2.1 hcT
  rw [hind5, hTfive, hTlow5] at hRemit5
  have hRfive : R U L 5 =
      10 + 2 * carry U (L - 6) + carry (T U L) (L - 6) :=
    hRemit5.trans (fifteen_bits_emission _ _ hp hq)
  have hRtrans5 := (folded_carry_transition (R U L) L 5 hi5 hR.2.2.2.1).2
  rw [hind5, hRfive] at hRtrans5
  have hRhigh5 : carry (R U L) (L - 5) = 1 :=
    hRtrans5.trans (ten_bits_div _ _ _ hp hq hr)
  have hTtrans4 := (folded_carry_transition (T U L) L 4
    (Nat.lt_trans (by decide : 4 < 5) hi5) hT.2.2.2.1).2
  rw [show L - 1 - 4 = L - 5 from Nat.sub_sub L 1 4, hTfour, hThigh5] at hTtrans4
  have hThigh4 : carry (T U L) (L - 4) = 1 := hTtrans4
  have hRtrans4 := (folded_carry_transition (R U L) L 4
    (Nat.lt_trans (by decide : 4 < 5) hi5) hR.2.2.2.1).2
  rw [show L - 1 - 4 = L - 5 from Nat.sub_sub L 1 4, hRfour9, hRhigh5] at hRtrans4
  have hRhigh4 : carry (R U L) (L - 4) = 1 := hRtrans4
  have hQthree9 : Q U L 3 = 9 := by
    simpa only [hUhigh4, hThigh4, hRhigh4] using hQthree
  have hQfour9 : Q U L 4 = 9 := by
    simpa only [hRfour9, hRhigh5] using hQfour
  have hQemit5 := folded_emission_no_overflow (R U L) L 5 hi5 hR.2.2.2.1 hcR
  rw [hind5, hRfive, hRlow5] at hQemit5
  exact ⟨hQthree9, hQfour9,
    by
      change nextColumns (R U L) L 5 ≤ 7
      rw [hQemit5]
      exact ten_bits_emission_upper _ _ _ hp hq hr⟩

private theorem physical_249_reflected_high
    (B : Nat → Nat) (N : Nat) (hB : Admissible N B) (hN : 4 ≤ N)
    (hcB : carry B N = 0)
    (hcC : carry (nextColumns B N) N = 0)
    (hsmall : nextColumns (nextColumns B N) N 1 ≤ 9)
    (hBzero : B 0 = 2) (hBone : B 1 = 4) (hBtwo : B 2 = 9) :
    carry B (N - 3) = 1 := by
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
  have hsmall := canonical_three_nongrowth_small
    (step n) (extended q L) (L + 1) hBcan
    (by rw [← hBrow]; exact h0)
    (by rw [← hBrow]; exact h1)
    (by rw [← hBrow]; exact h2) hpal
  have hsmallB : ∀ i, i < L + 1 →
      nextColumns (nextColumns B (L + 1)) (L + 1) i ≤ 9 := by
    simpa only [← hBrow] using hsmall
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
  exact forbidden_forward_scalar
    (q 3) (q 4) (carry q 4) (carry q 5) (carry q (L - 3))
    (carry q (L - 4)) (B 3) (B 4)
    (carry B (L + 1 - 4)) (carry B (L + 1 - 5)) hcase
    (carry_bounded q L hq.2.2.1 (L - 4) (Nat.sub_le L 4))
    (carry_bounded B (L + 1) hB.2.2.1 (L + 1 - 4) (Nat.sub_le (L + 1) 4))
    (carry_bounded B (L + 1) hB.2.2.1 (L + 1 - 5) (Nat.sub_le (L + 1) 5))
    hlow4 hlow5 htrans3 he3 he4 hBtrans3 hBtrans4

private theorem canonical_1000_forbidden_nines_short_sixth
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L) (hL : 6 ≤ L)
    (hg : carry (columnSum d L) L = 1)
    (h0 : carry (nextColumns (columnSum d L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d L) L)
      (L + 1)) (L + 1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d L) L)
      (L + 1)) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (step (step (step (step n)))))
    (hq0 : columnSum d L 0 = 11) (hq1 : columnSum d L 1 = 2)
    (hq2 : columnSum d L 2 = 7)
    (hq3 : columnSum d L 3 = 9) (hq4 : columnSum d L 4 = 9)
    (hq5 : columnSum d L 5 ≤ 7) : False := by
  let q := columnSum d L
  let B := nextColumns q L
  let C := nextColumns B (L + 1)
  have hq : Admissible L q :=
    NormalizationBridge.canonical_admissible n d L hcan
  have hB : Admissible (L + 1) B := by
    simpa only [nextWidth, show carry q L = 1 from hg,
      Nat.one_ne_zero, if_false] using
      NormalizationBridge.admissible_next q L hq
  have hC : Admissible (L + 1) C := by
    simpa only [nextWidth, show carry B (L + 1) = 0 from h0, if_true] using
      NormalizationBridge.admissible_next B (L + 1) hB
  have hBcan : Canonical (step n) (extended q L) (L + 1) :=
    canonical_next_overflow n d L hcan hg
  have hBrow : B = columnSum (extended q L) (L + 1) := by
    funext i
    simp only [B, nextColumns, show carry q L = 1 from hg,
      Nat.one_ne_zero, if_false]
  have hsmall := canonical_three_nongrowth_small
    (step n) (extended q L) (L + 1) hBcan
    (by rw [← hBrow]; exact h0)
    (by rw [← hBrow]; exact h1)
    (by rw [← hBrow]; exact h2) hpal
  have hsmallB : ∀ i, i < L + 1 →
      nextColumns (nextColumns B (L + 1)) (L + 1) i ≤ 9 := by
    simpa only [← hBrow] using hsmall
  have hi3 : 3 < L := Nat.lt_of_lt_of_le (by decide : 3 < 6) hL
  have hi4 : 4 < L := Nat.lt_of_lt_of_le (by decide : 4 < 6) hL
  have hi5 : 5 < L := Nat.lt_of_lt_of_le (by decide : 5 < 6) hL
  have hlow1 : carry q 1 = 1 := by
    change (q 0 + 0) / 10 = 1
    rw [show q 0 = 11 from hq0]
  have hlow2 : carry q 2 = 0 := by
    change (q 1 + carry q 1) / 10 = 0
    rw [show q 1 = 2 from hq1, hlow1]
  have hlow3 : carry q 3 = 0 := by
    change (q 2 + carry q 2) / 10 = 0
    rw [show q 2 = 7 from hq2, hlow2]
  have hlow4 : carry q 4 = 0 := by
    change (q 3 + carry q 3) / 10 = 0
    rw [show q 3 = 9 from hq3, hlow3]
  have hlow5 : carry q 5 = 0 := by
    change (q 4 + carry q 4) / 10 = 0
    rw [show q 4 = 9 from hq4, hlow4]
  have htrans5 := (folded_carry_transition q L 5 hi5 hq.2.2.2.1).2
  rw [show L - 1 - 5 = L - 6 from Nat.sub_sub L 1 5] at htrans5
  have hhigh5 : carry q (L - 5) = 0 :=
    htrans5.trans (small_sixth_div _ _ hq5
      (carry_bounded q L hq.2.2.1 (L - 6) (Nat.sub_le L 6)))
  have htrans4 := (folded_carry_transition q L 4 hi4 hq.2.2.2.1).2
  rw [show L - 1 - 4 = L - 5 from Nat.sub_sub L 1 4,
    show q 4 = 9 from hq4, hhigh5] at htrans4
  have hhigh4 : carry q (L - 4) = 0 := htrans4
  have htrans3 := (folded_carry_transition q L 3 hi3 hq.2.2.2.1).2
  rw [show L - 1 - 3 = L - 4 from Nat.sub_sub L 1 3,
    show q 3 = 9 from hq3, hhigh4] at htrans3
  have hhigh3 : carry q (L - 3) = 0 := htrans3
  have hB4 : B 4 = 18 := by
    have he := next_column_overflow_interior q L 4 (by decide) hi4 hq.2.2.2.1 hg
    rw [show 4 - 1 = 3 from rfl,
      (fourth_back_indices L (Nat.le_trans (by decide : 5 ≤ 6) hL)).2,
      show q 3 = 9 from hq3, show q 4 = 9 from hq4,
      hlow4, hlow5, hhigh3, hhigh4] at he
    simpa only [Nat.add_zero, Nat.mul_zero] using he
  have hi4N : 4 < L + 1 := Nat.lt_trans hi4 (Nat.lt_succ_self L)
  have hBC : 2 * B 4 ≤ C 4 + 20 :=
    physical_next_lower B (L + 1) 4 hi4N hB.2.2.1 hB.2.2.2.1 h0
  have hCD : 2 * C 4 ≤ nextColumns C (L + 1) 4 + 20 :=
    physical_next_lower C (L + 1) 4 hi4N hC.2.2.1 hC.2.2.2.1 h1
  have hlarge : 12 ≤ nextColumns C (L + 1) 4 :=
    nat_two_next_large (B 4) (C 4) (nextColumns C (L + 1) 4) hB4 hBC hCD
  exact nat_large_not_low (nextColumns C (L + 1) 4) hlarge (hsmallB 4 hi4N)

theorem actual196_0001000_ten_ninth_sixth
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
    (hUthree : columnSum d L 3 = 10)
    (hUfour : columnSum d L 4 = 9) :
    columnSum d L 5 = 8 ∨ columnSum d L 5 = 9 := by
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
  have hLsix : 6 ≤ L := by
    rcases five_or_six L hLfive with hL5 | hL6
    · have hsym : columnSum d L 0 = columnSum d L 4 := by
        simpa only [hL5] using hU.2.2.2.1 0 hU.1
      exact False.elim ((by decide : (1 : Nat) ≠ 9)
        (hUzero.symm.trans (hsym.trans hUfour)))
    · exact hL6
  have hT : Admissible L (T (columnSum d L) L) := by
    simpa only [T, nextWidth, hcU, if_true] using
      NormalizationBridge.admissible_next (columnSum d L) L hU
  have hR : Admissible L (R (columnSum d L) L) := by
    simpa only [R, nextWidth, hcT, if_true] using
      NormalizationBridge.admissible_next (T (columnSum d L) L) L hT
  obtain ⟨hUlow4, hTlow4, hRlow4, hQthree, hA, hy, hB, hz, hC, hQfour⟩ :=
    physical_ten_fifth_data (columnSum d L) L hU hLfive
      hcU hcT hcR hQ hUone hUtwo hUthree hQtwo
  rw [hUfour] at hA hy
  have hnoBad : ¬ (Q (columnSum d L) L 3 = 10 ∨
      (Q (columnSum d L) L 3 = 11 ∧ Q (columnSum d L) L 4 = 9)) := by
    intro hcase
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
    · simpa only [← hQrow] using hcase
  have hUhigh5 : carry (columnSum d L) (L - 5) = 0 := by
    have hcase := ninth_fifth_zero_or_ten
      (carry (columnSum d L) (L - 5))
      (carry (T (columnSum d L) L) (L - 5))
      (carry (R (columnSum d L) L) (L - 5))
      (carry (columnSum d L) (L - 4))
      (carry (T (columnSum d L) L) (L - 4))
      (carry (R (columnSum d L) L) (L - 4))
      (T (columnSum d L) L 4) (R (columnSum d L) L 4)
      (Q (columnSum d L) L 3)
      (carry_bounded (columnSum d L) L hU.2.2.1 (L - 5) (Nat.sub_le L 5))
      (carry_bounded (T (columnSum d L) L) L hT.2.2.1 (L - 5) (Nat.sub_le L 5))
      (carry_bounded (R (columnSum d L) L) L hR.2.2.1 (L - 5) (Nat.sub_le L 5))
      hA hy hB hz hC hQthree
    rcases hcase with hzero | hten
    · exact hzero
    · exact False.elim (hnoBad (Or.inl hten))
  have hUhigh4 : carry (columnSum d L) (L - 4) = 0 := by
    simpa only [hUhigh5] using hA
  have hTfour9 : T (columnSum d L) L 4 = 9 := by
    simpa only [hUhigh5] using hy
  have hi5 : 5 < L := Nat.lt_of_lt_of_le (by decide : 5 < 6) hLsix
  have hUtrans5 := (folded_carry_transition (columnSum d L) L 5 hi5 hU.2.2.2.1).2
  rw [show L - 1 - 5 = L - 6 from Nat.sub_sub L 1 5, hUhigh5] at hUtrans5
  have hUpper : columnSum d L 5 ≤ 9 := zero_reflected_sixth_upper _ _ hUtrans5

  obtain ⟨a, V, ha⟩ := canonical_exists
    (orbit 196 (t - 2)) (orbit_positive 196 (by decide) (t - 2))
  have hhistory := P196.Direct196Nongrowth.TenFifthSamePredecessors.actual196_history
    t a p d V W L 9 ha hp hcan hLsix (by decide) (by decide)
    (by simp only [hUzero, hUone, hUtwo, hUthree, hUfour])
  obtain ⟨_hV, hWseven, _hWV, _hLW, hpredPrefix, _hgrandPrefix,
    _hgrandGrow, hpredGrow,
    _hGrandLow1, _hGrandLow2, _hGrandLow3, _hGrandLow4, _hGrandLow5,
    _hGrandHigh1, _hGrandHigh2, _hGrandHigh3, _hGrandHigh4,
    _hPredLow1, _hPredLow2, _hPredLow3, _hPredLow4, hPredLow5,
    _hPredHigh1, _hPredHigh2, _hPredHigh3, hPredHigh4⟩ := hhistory
  have hPredFour : columnSum p W 4 = 17 :=
    fifth_coordinate_of_five (columnSum p W) 10 6 9 1 17 hpredPrefix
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
  have hi5pred : 5 < W + 1 :=
    Nat.lt_trans (Nat.lt_of_lt_of_le (by decide : 5 < 7) hWseven) (Nat.lt_succ_self W)
  have hLower : 7 ≤ columnSum d L 5 := by
    rw [← hNextColumns 5 hi5pred, ← hnextRow]
    exact incoming_ninth_sixth_lower (columnSum p W) W
      (NormalizationBridge.canonical_admissible (orbit 196 (t - 1)) p W hp)
      hWseven hpredGrow hPredFour hPredLow5 hPredHigh4

  have hNotSeven : columnSum d L 5 ≠ 7 := by
    intro hseven
    obtain ⟨hQthree9, hQfour9, hQfiveSmall⟩ :=
      physical_ten_ninth_seventh_forward (columnSum d L) L hU hLsix
        hcU hcT hcR hUfour hseven hUlow4 hTlow4 hRlow4
        hUhigh4 hQthree hTfour9 hz hQfour
    apply canonical_1000_forbidden_nines_short_sixth
      (step (step (step (orbit 196 t))))
      (DecimalDigits.output (R (columnSum d L) L)) L hcanQ hLsix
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
    · rw [← hQrow]
      exact hQthree9
    · rw [← hQrow]
      exact hQfour9
    · rw [← hQrow]
      exact hQfiveSmall
  exact eight_or_nine (columnSum d L 5) hLower hUpper hNotSeven

#print axioms actual196_0001000_ten_ninth_sixth
end P196.Actual196NongrowthAdjacency.OuterElevenTenNinthSixth
