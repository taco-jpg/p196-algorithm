import P196.Actual196NongrowthAdjacency.OuterElevenMiddleSixthSupport

/-! SOURCE_ONLY_UNCOMPILED.
Conditional SAME-row continuation: U3=11, U4=5, U5=9.
The pending Middle theorem supplies its correlated prefix.
The original accepted adjacent-pair API restricts the actual growing successor.
No incoming inverse, new census, or contradiction claim.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenFiveNineFuture

open DecimalDigits FoldedDecimal Lychrel196
open OuterElevenSupport OuterElevenMiddleSixthSupport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem bit_cases (a : Nat) (ha : a ≤ 1) :
    a = 0 ∨ a = 1 := by
  omega

private theorem six_or_seven (L : Nat) (hL : 6 ≤ L) :
    L = 6 ∨ 7 ≤ L := by
  omega

private theorem five_nine_support (q s : Nat)
    (h : MiddleFutureSupport 5 9 q s) : q = 16 ∧ s = 7 := by
  dsimp [MiddleFutureSupport] at h
  omega

private theorem eleven_quotient (a : Nat) (ha : a ≤ 1) :
    (11 + a) / 10 = 1 := by
  omega

private theorem three_quotient (a : Nat) (ha : a ≤ 1) :
    (3 + a) / 10 = 0 := by
  omega

private theorem eight_quotient (a : Nat) (ha : a ≤ 1) :
    (8 + a) / 10 = 0 := by
  omega

private theorem five_fourth_ports (a b c y z : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hy : y = 6 % 10 + (5 + a) % 10)
    (hz : z = y % 10 + (y + b) % 10)
    (hq : 7 = z % 10 + (z + c) % 10) :
    a = 0 ∧ b = 1 ∧ c = 1 ∧ y = 11 ∧ z = 3 := by
  rcases bit_cases a ha with rfl | rfl
  all_goals rcases bit_cases b hb with rfl | rfl
  all_goals rcases bit_cases c hc with rfl | rfl
  all_goals omega

private theorem zero_nine_high (a : Nat)
    (ha : a ≤ 1) (he : 0 = (9 + a) / 10) : a = 0 := by
  have _ := ha
  omega

private theorem seventeen_emission (a : Nat) (ha : a ≤ 1) :
    19 % 10 + (18 + a) % 10 = 17 + a := by
  omega

private theorem seventeen_range (a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1) :
    (17 + a) % 10 + (17 + a + b) % 10 = 14 + 2 * a + b ∧
      14 ≤ 14 + 2 * a + b ∧ 14 + 2 * a + b ≤ 17 := by
  omega

private theorem port_one (v w p : Nat)
    (hv : v ≤ 1) (hw : w ≤ 1)
    (he : p = 14 + 2 * v + w) (hp : 16 ≤ p) :
    v = 1 ∧ p = 16 + w := by
  omega

private theorem sixteen_quotient (a : Nat) (ha : a ≤ 1) :
    (16 + a) / 10 = 1 := by
  omega

private theorem seven_quotient (a : Nat) (ha : a ≤ 1) :
    (7 + a) / 10 = 0 := by
  omega

private theorem middle_quotient (p a : Nat)
    (hp0 : 14 ≤ p) (hp1 : p ≤ 17) (ha : a ≤ 1) :
    (p + a) / 10 = 1 := by
  omega

private theorem fourth_linear (b : Nat) (he : b + 10 = 24) : b = 14 := by
  omega

private theorem fifth_linear (b p : Nat) (he : b + 10 = p + 8) :
    b + 2 = p := by
  omega

private theorem fourteen_compatible_lower (b p : Nat)
    (hp : 14 ≤ p) (he : b + 2 = p) (hc : Compatible 14 b) :
    16 ≤ p := by
  by_cases hp16 : 16 ≤ p
  · exact hp16
  · have hb : b = 12 ∨ b = 13 := by omega
    rcases hb with rfl | rfl
    · exact False.elim ((by decide : ¬ Compatible 14 12) hc)
    · exact False.elim ((by decide : ¬ Compatible 14 13) hc)

private theorem back_indices (L : Nat) (hL : 6 ≤ L) :
    (L - 4 + 1 = L - 3) ∧ (L - 5 + 1 = L - 4) := by
  omega

private theorem tail_support (x a b c y z w : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hU : 0 = (x + a) / 10)
    (hT : y = x % 10 + (x + a) % 10)
    (hThigh : 1 = (y + b) / 10)
    (hR : z = (y + 1) % 10 + (y + b) % 10)
    (hRhigh : w = (z + c) / 10) :
    (w = 0 → 4 ≤ x ∧ x ≤ 7) ∧
    (w = 1 → 7 ≤ x ∧ x ≤ 9) := by
  have hx : x < 10 := by omega
  have hxa : x + a < 10 := by omega
  have hy : y = 2 * x + a := by
    rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hxa] at hT
    omega
  have hylo : 9 ≤ y := by omega
  have hyhi : y ≤ 18 := by omega
  have hy1 : (y + 1) / 10 = 1 := by omega
  have hz : z + 20 = 2 * y + 1 + b := by omega
  constructor
  · intro hw
    omega
  · intro hw
    omega

private theorem seven_index (t : Nat) :
    t + 7 = ((((((t + 1) + 1) + 1) + 1) + 1) + 1) + 1 := by
  omega

private theorem canonical_sixteen_seven_fifth_lower
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L) (hL : 6 ≤ L)
    (hg : carry (columnSum d L) L = 1)
    (h0 : carry (nextColumns (columnSum d L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d L) L)
      (L + 1)) (L + 1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d L) L)
      (L + 1)) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (step (step (step (step n)))))
    (hq3 : columnSum d L 3 = 16) (hq4 : columnSum d L 4 = 7)
    (hp0 : 14 ≤ columnSum d L 5) (hp1 : columnSum d L 5 ≤ 17) :
    16 ≤ columnSum d L 5 := by
  let q := columnSum d L
  let B := nextColumns q L
  change q 3 = 16 at hq3
  change q 4 = 7 at hq4
  change 14 ≤ q 5 at hp0
  change q 5 ≤ 17 at hp1
  change carry q L = 1 at hg
  change 16 ≤ q 5
  have hq : Admissible L q := NormalizationBridge.canonical_admissible n d L hcan
  have hi3 : 3 < L := Nat.lt_of_lt_of_le (by decide : 3 < 6) hL
  have hi4 : 4 < L := Nat.lt_of_lt_of_le (by decide : 4 < 6) hL
  have hi5 : 5 < L := Nat.lt_of_lt_of_le (by decide : 5 < 6) hL
  have hind3 : L - 1 - 3 = L - 4 := Nat.sub_sub L 1 3
  have hind4 : L - 1 - 4 = L - 5 := Nat.sub_sub L 1 4
  have hind5 : L - 1 - 5 = L - 6 := Nat.sub_sub L 1 5
  obtain ⟨hback4, hback5⟩ := back_indices L hL
  have hqlo3 := carry_bounded q L hq.2.2.1 3 (Nat.le_of_lt hi3)
  have hqlo4 : carry q 4 = 1 := by
    change (q 3 + carry q 3) / 10 = 1
    rw [hq3]
    exact sixteen_quotient _ hqlo3
  have hqlo5 : carry q 5 = 0 := by
    change (q 4 + carry q 4) / 10 = 0
    rw [hq4, hqlo4]
  have hqlo6 : carry q 6 = 1 := by
    change (q 5 + carry q 5) / 10 = 1
    rw [hqlo5]
    exact middle_quotient _ 0 hp0 hp1 (by decide)
  have hhigh4b := carry_bounded q L hq.2.2.1 (L - 4) (Nat.sub_le L 4)
  have hhigh5b := carry_bounded q L hq.2.2.1 (L - 5) (Nat.sub_le L 5)
  have hhigh6b := carry_bounded q L hq.2.2.1 (L - 6) (Nat.sub_le L 6)
  have htrans3 := (folded_carry_transition q L 3 hi3 hq.2.2.2.1).2
  rw [hind3, hq3] at htrans3
  have hhigh3 : carry q (L - 3) = 1 :=
    htrans3.trans (sixteen_quotient _ hhigh4b)
  have htrans4 := (folded_carry_transition q L 4 hi4 hq.2.2.2.1).2
  rw [hind4, hq4] at htrans4
  have hhigh4 : carry q (L - 4) = 0 :=
    htrans4.trans (seven_quotient _ hhigh5b)
  have htrans5 := (folded_carry_transition q L 5 hi5 hq.2.2.2.1).2
  rw [hind5] at htrans5
  have hhigh5 : carry q (L - 5) = 1 :=
    htrans5.trans (middle_quotient _ _ hp0 hp1 hhigh6b)
  have hBemit4 := next_column_overflow_interior q L 4
    (by decide) hi4 hq.2.2.2.1 hg
  change B 4 + 10 * (carry q 5 + carry q (L - 4 + 1)) =
    q 4 + q 3 + carry q 4 + carry q (L - 4) at hBemit4
  rw [hback4, hqlo5, hhigh3, hq4, hq3, hqlo4, hhigh4] at hBemit4
  have hBfour : B 4 = 14 := fourth_linear _ hBemit4
  have hBemit5 := next_column_overflow_interior q L 5
    (by decide) hi5 hq.2.2.2.1 hg
  change B 5 + 10 * (carry q 6 + carry q (L - 5 + 1)) =
    q 5 + q 4 + carry q 5 + carry q (L - 5) at hBemit5
  rw [hback5, hqlo6, hhigh4, hq4, hqlo5, hhigh5] at hBemit5
  have hBfive : B 5 + 2 = q 5 := fifth_linear _ _ hBemit5
  have hBcan : Canonical (step n) (extended q L) (L + 1) :=
    canonical_next_overflow n d L hcan hg
  have hBrow : B = columnSum (extended q L) (L + 1) := by
    funext i
    simp only [B, nextColumns, hg, Nat.one_ne_zero, if_false]
  have hcompat := canonical_three_nongrowth_adjacent
    (step n) (extended q L) (L + 1) hBcan
    (by rw [← hBrow]; exact h0)
    (by rw [← hBrow]; exact h1)
    (by rw [← hBrow]; exact h2) hpal 4
    (Nat.lt_trans hi5 (Nat.lt_succ_self L))
  have hcompatB : Compatible (B 4) (B 5) := by
    simpa only [← hBrow] using hcompat
  rw [hBfour] at hcompatB
  exact fourteen_compatible_lower (B 5) (q 5) hp0 hBfive hcompatB

private theorem physical_five_nine_ports
    (U : Nat → Nat) (L : Nat) (hU : Admissible L U) (hL : 6 ≤ L)
    (hcU : carry U L = 0)
    (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hUthree : U 3 = 11) (hUfour : U 4 = 5) (hUfive : U 5 = 9)
    (hUlow5 : carry U 5 = 0) (hTlow5 : carry (T U L) 5 = 1)
    (hTthree : T U L 3 = 3) (hRthree : R U L 3 = 8)
    (hQfour : Q U L 4 = 7) :
    carry U (L - 6) = 0 ∧ T U L 5 = 18 ∧
    R U L 5 = 17 + carry (T U L) (L - 6) ∧
    Q U L 5 = 14 + 2 * carry (T U L) (L - 6) + carry (R U L) (L - 6) ∧
    14 ≤ Q U L 5 ∧ Q U L 5 ≤ 17 := by
  have hi3 : 3 < L := Nat.lt_of_lt_of_le (by decide : 3 < 6) hL
  have hi4 : 4 < L := Nat.lt_of_lt_of_le (by decide : 4 < 6) hL
  have hi5 : 5 < L := Nat.lt_of_lt_of_le (by decide : 5 < 6) hL
  have hind4 : L - 1 - 4 = L - 5 := Nat.sub_sub L 1 4
  have hind5 : L - 1 - 5 = L - 6 := Nat.sub_sub L 1 5
  have hT : Admissible L (T U L) := by
    simpa only [T, nextWidth, hcU, if_true] using
      NormalizationBridge.admissible_next U L hU
  have hR : Admissible L (R U L) := by
    simpa only [R, nextWidth, hcT, if_true] using
      NormalizationBridge.admissible_next (T U L) L hT
  have hUlow3b := carry_bounded U L hU.2.2.1 3 (Nat.le_of_lt hi3)
  have hTlow3b := carry_bounded (T U L) L hT.2.2.1 3 (Nat.le_of_lt hi3)
  have hRlow3b := carry_bounded (R U L) L hR.2.2.1 3 (Nat.le_of_lt hi3)
  have hUlow4 : carry U 4 = 1 := by
    change (U 3 + carry U 3) / 10 = 1
    rw [hUthree]
    exact eleven_quotient _ hUlow3b
  have hTlow4 : carry (T U L) 4 = 0 := by
    change (T U L 3 + carry (T U L) 3) / 10 = 0
    rw [hTthree]
    exact three_quotient _ hTlow3b
  have hRlow4 : carry (R U L) 4 = 0 := by
    change (R U L 3 + carry (R U L) 3) / 10 = 0
    rw [hRthree]
    exact eight_quotient _ hRlow3b
  have ha := carry_bounded U L hU.2.2.1 (L - 5) (Nat.sub_le L 5)
  have hb := carry_bounded (T U L) L hT.2.2.1 (L - 5) (Nat.sub_le L 5)
  have hc := carry_bounded (R U L) L hR.2.2.1 (L - 5) (Nat.sub_le L 5)
  have hTemit4 := folded_emission_no_overflow U L 4 hi4 hU.2.2.2.1 hcU
  change T U L 4 = _ at hTemit4
  rw [hind4, hUfour, hUlow4] at hTemit4
  have hRemit4 := folded_emission_no_overflow (T U L) L 4 hi4 hT.2.2.2.1 hcT
  change R U L 4 = _ at hRemit4
  rw [hind4, hTlow4, Nat.add_zero] at hRemit4
  have hQemit4 := folded_emission_no_overflow (R U L) L 4 hi4 hR.2.2.2.1 hcR
  change Q U L 4 = _ at hQemit4
  rw [hind4, hRlow4, Nat.add_zero, hQfour] at hQemit4
  obtain ⟨hUhigh5, _hThigh5, _hRhigh5, _hTfour, hRfour⟩ :=
    five_fourth_ports _ _ _ _ _ ha hb hc hTemit4 hRemit4 hQemit4
  have hRlow5 : carry (R U L) 5 = 0 := by
    change (R U L 4 + carry (R U L) 4) / 10 = 0
    rw [hRfour, hRlow4]
  have hu := carry_bounded U L hU.2.2.1 (L - 6) (Nat.sub_le L 6)
  have hv := carry_bounded (T U L) L hT.2.2.1 (L - 6) (Nat.sub_le L 6)
  have hw := carry_bounded (R U L) L hR.2.2.1 (L - 6) (Nat.sub_le L 6)
  have hUtrans5 := (folded_carry_transition U L 5 hi5 hU.2.2.2.1).2
  rw [hind5, hUfive, hUhigh5] at hUtrans5
  have hUhigh6 : carry U (L - 6) = 0 := zero_nine_high _ hu hUtrans5
  have hTemit5 := folded_emission_no_overflow U L 5 hi5 hU.2.2.2.1 hcU
  change T U L 5 = _ at hTemit5
  rw [hind5, hUfive, hUlow5, hUhigh6] at hTemit5
  have hTfive : T U L 5 = 18 := hTemit5
  have hRemit5 := folded_emission_no_overflow (T U L) L 5 hi5 hT.2.2.2.1 hcT
  change R U L 5 = _ at hRemit5
  rw [hind5, hTfive, hTlow5] at hRemit5
  have hRfive : R U L 5 = 17 + carry (T U L) (L - 6) :=
    hRemit5.trans (seventeen_emission _ hv)
  have hQemit5 := folded_emission_no_overflow (R U L) L 5 hi5 hR.2.2.2.1 hcR
  change Q U L 5 = _ at hQemit5
  rw [hind5, hRfive, hRlow5, Nat.add_zero] at hQemit5
  have hrange := seventeen_range _ _ hv hw
  have hQfive : Q U L 5 =
      14 + 2 * carry (T U L) (L - 6) + carry (R U L) (L - 6) :=
    hQemit5.trans hrange.1
  refine ⟨hUhigh6, hTfive, hRfive, hQfive, ?_, ?_⟩
  · rw [hQfive]
    exact hrange.2.1
  · rw [hQfive]
    exact hrange.2.2

private theorem physical_five_nine_tail
    (U : Nat → Nat) (L : Nat) (hU : Admissible L U) (hL : 7 ≤ L)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hUfive : U 5 = 9) (hTfive : T U L 5 = 18)
    (hUlow5 : carry U 5 = 0) (hTlow5 : carry (T U L) 5 = 1)
    (hUhigh6 : carry U (L - 6) = 0)
    (hThigh6 : carry (T U L) (L - 6) = 1) :
    (carry (R U L) (L - 6) = 0 → 4 ≤ U 6 ∧ U 6 ≤ 7) ∧
    (carry (R U L) (L - 6) = 1 → 7 ≤ U 6 ∧ U 6 ≤ 9) := by
  have hi6 : 6 < L := Nat.lt_of_lt_of_le (by decide : 6 < 7) hL
  have hind6 : L - 1 - 6 = L - 7 := Nat.sub_sub L 1 6
  have hT : Admissible L (T U L) := by
    simpa only [T, nextWidth, hcU, if_true] using
      NormalizationBridge.admissible_next U L hU
  have hR : Admissible L (R U L) := by
    simpa only [R, nextWidth, hcT, if_true] using
      NormalizationBridge.admissible_next (T U L) L hT
  have hUlow6 : carry U 6 = 0 := by
    change (U 5 + carry U 5) / 10 = 0
    rw [hUfive, hUlow5]
  have hTlow6 : carry (T U L) 6 = 1 := by
    change (T U L 5 + carry (T U L) 5) / 10 = 1
    rw [hTfive, hTlow5]
  have ha := carry_bounded U L hU.2.2.1 (L - 7) (Nat.sub_le L 7)
  have hb := carry_bounded (T U L) L hT.2.2.1 (L - 7) (Nat.sub_le L 7)
  have hc := carry_bounded (R U L) L hR.2.2.1 (L - 7) (Nat.sub_le L 7)
  have hUtrans6 := (folded_carry_transition U L 6 hi6 hU.2.2.2.1).2
  rw [hind6, hUhigh6] at hUtrans6
  have hTemit6 := folded_emission_no_overflow U L 6 hi6 hU.2.2.2.1 hcU
  change T U L 6 = _ at hTemit6
  rw [hind6, hUlow6, Nat.add_zero] at hTemit6
  have hTtrans6 := (folded_carry_transition (T U L) L 6 hi6 hT.2.2.2.1).2
  rw [hind6, hThigh6] at hTtrans6
  have hRemit6 := folded_emission_no_overflow (T U L) L 6 hi6 hT.2.2.2.1 hcT
  change R U L 6 = _ at hRemit6
  rw [hind6, hTlow6] at hRemit6
  have hRtrans6 := (folded_carry_transition (R U L) L 6 hi6 hR.2.2.2.1).2
  rw [hind6] at hRtrans6
  exact tail_support _ _ _ _ _ _ _ ha hb hc
    hUtrans6 hTemit6 hTtrans6 hRemit6 hRtrans6

theorem actual196_0001000_eleven_five_nine_future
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
    (hUthree : columnSum d L 3 = 11)
    (hFifth : columnSum d L 4 = 5)
    (hSixth : columnSum d L 5 = 9) :
    7 ≤ L ∧
    Q (columnSum d L) L 3 = 16 ∧ Q (columnSum d L) L 4 = 7 ∧
    T (columnSum d L) L 5 = 18 ∧ R (columnSum d L) L 5 = 18 ∧
    carry (columnSum d L) (L - 6) = 0 ∧
    carry (T (columnSum d L) L) (L - 6) = 1 ∧
    ((Q (columnSum d L) L 5 = 16 ∧
      carry (R (columnSum d L) L) (L - 6) = 0 ∧
      4 ≤ columnSum d L 6 ∧ columnSum d L 6 ≤ 7) ∨
     (Q (columnSum d L) L 5 = 17 ∧
      carry (R (columnSum d L) L) (L - 6) = 1 ∧
      7 ≤ columnSum d L 6 ∧ columnSum d L 6 ≤ 9)) := by
  obtain ⟨hLsix, hUlow5, hTlow5, hTthree, hRthree, hmiddle⟩ :=
    actual196_0001000_eleven_middle_sixth_support
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
      (by rw [hFifth]; decide) (by rw [hFifth]; decide)
  rw [hFifth, hSixth] at hmiddle
  obtain ⟨hQthree, hQfour⟩ := five_nine_support _ _ hmiddle
  have hU : Admissible L (columnSum d L) :=
    NormalizationBridge.canonical_admissible (orbit 196 t) d L hcan
  have hUzero : columnSum d L 0 = 1 :=
    (outer_chain (columnSum d L) L hU hL hcU hcT hcR hQ).1
  have hLseven : 7 ≤ L := by
    rcases six_or_seven L hLsix with hwidth | hseven
    · have hsym := hU.2.2.2.1 0 hU.1
      have he : columnSum d L 0 = columnSum d L 5 := by
        simpa only [hwidth] using hsym
      exact False.elim ((by decide : (1 : Nat) ≠ 9)
        (hUzero.symm.trans (he.trans hSixth)))
    · exact hseven
  obtain ⟨hUhigh6, hTfive, hRfive, hQfive, hp0, hp1⟩ :=
    physical_five_nine_ports (columnSum d L) L hU hLsix
      hcU hcT hcR hUthree hFifth hSixth hUlow5 hTlow5 hTthree hRthree hQfour
  have hpal7 :
      Palindrome (step (step (step (step (step (step (step (orbit 196 t)))))))) := by
    simpa only [seven_index t, orbit] using hpal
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
  have hcanR : Canonical (step (step (orbit 196 t)))
      (DecimalDigits.output (T (columnSum d L) L)) L := by
    have h := canonical_next_no_overflow (step (orbit 196 t))
      (DecimalDigits.output (columnSum d L)) L hcanT
      (by rw [← hTrow]; exact hcT)
    simpa only [← hTrow] using h
  have hcanQ : Canonical (step (step (step (orbit 196 t))))
      (DecimalDigits.output (R (columnSum d L) L)) L := by
    have h := canonical_next_no_overflow (step (step (orbit 196 t)))
      (DecimalDigits.output (T (columnSum d L) L)) L hcanR
      (by rw [← hRrow]; exact hcR)
    simpa only [← hRrow] using h
  have hpLower : 16 ≤ Q (columnSum d L) L 5 := by
    rw [hQrow]
    apply canonical_sixteen_seven_fifth_lower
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
      exact hQthree
    · rw [← hQrow]
      exact hQfour
    · rw [← hQrow]
      exact hp0
    · rw [← hQrow]
      exact hp1
  have hT : Admissible L (T (columnSum d L) L) := by
    simpa only [T, nextWidth, hcU, if_true] using
      NormalizationBridge.admissible_next (columnSum d L) L hU
  have hR : Admissible L (R (columnSum d L) L) := by
    simpa only [R, nextWidth, hcT, if_true] using
      NormalizationBridge.admissible_next (T (columnSum d L) L) L hT
  have hv := carry_bounded (T (columnSum d L) L) L hT.2.2.1
    (L - 6) (Nat.sub_le L 6)
  have hw := carry_bounded (R (columnSum d L) L) L hR.2.2.1
    (L - 6) (Nat.sub_le L 6)
  obtain ⟨hThigh6, hQfive'⟩ := port_one _ _ _ hv hw hQfive hpLower
  have hRfive18 : R (columnSum d L) L 5 = 18 := by
    simpa only [hThigh6] using hRfive
  have htail := physical_five_nine_tail (columnSum d L) L hU hLseven
    hcU hcT hSixth hTfive hUlow5 hTlow5 hUhigh6 hThigh6
  refine ⟨hLseven, hQthree, hQfour, hTfive, hRfive18, hUhigh6, hThigh6, ?_⟩
  rcases bit_cases (carry (R (columnSum d L) L) (L - 6)) hw with hW | hW
  · exact Or.inl ⟨by rw [hQfive', hW], hW, htail.1 hW⟩
  · exact Or.inr ⟨by rw [hQfive', hW], hW, htail.2 hW⟩

#print axioms actual196_0001000_eleven_five_nine_future

end P196.Actual196NongrowthAdjacency.OuterElevenFiveNineFuture
