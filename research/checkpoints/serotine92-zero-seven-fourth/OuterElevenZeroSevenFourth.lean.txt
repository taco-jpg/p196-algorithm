import P196.Actual196NongrowthAdjacency.OuterElevenSupport
import P196.Actual196NongrowthAdjacency.OuterElevenScalarSupport
import P196.Actual196NongrowthAdjacency.OuterElevenForwardPrefix
import P196.Actual196NongrowthAdjacency.OuterElevenZeroSevenScalar

/-! SOURCE_ONLY. Complete same-word zero/third-seven fourth-column projection.
The reflected carry after the forced fourth coefficient9 is1, not0.
No fifth-column contradiction or P196 verdict is asserted. -/
namespace P196.Actual196NongrowthAdjacency.OuterElevenZeroSevenFourth
open DecimalDigits FoldedDecimal Lychrel196
open P196.Agent9.InverseFibers
open Incoming1000Prefix OuterElevenForwardPrefix
open OuterElevenSupport OuterElevenScalarSupport OuterElevenThirdColumn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

private theorem zero_seven_boundary : ∀ p q r : ProductState,
    edgeB (2 : Symbol) 0 p = true →
    edgeB (2 : Symbol) p q = true →
    edgeB (7 : Symbol) q r = true → r = 8 ∨ r = 12 := by decide

private theorem zero_seven_fourth_mask : ∀ w : Symbol, ∀ e : Fin 2,
    ∀ r : ProductState, (r = 8 ∨ r = 12) →
    outgoingB (thirdSymbol 7 w.val e.val) r = true → w.val = 0 := by decide

private theorem whole_word_zero_seven_fourth (Q : Nat → Nat) (L : Nat)
    (ha : Admissible L Q) (hL : 4 ≤ L)
    (hg : carry Q L = 1)
    (h0 : carry (nextColumns Q L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns Q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ i, i < L + 1 →
      nextColumns (nextColumns (nextColumns Q L) (L + 1)) (L + 1) i ≤ 9)
    (hq0 : Q 0 = 11) (hq1 : Q 1 = 0) (hq2 : Q 2 = 7) : Q 3 = 0 := by
  let S := nextColumns Q L
  have hw : nextWidth Q L = L + 1 := by
    simp only [nextWidth, hg, Nat.one_ne_zero, if_false]
  have hS : Admissible (L + 1) S := by
    have hn := NormalizationBridge.admissible_next Q L ha
    rw [hw] at hn
    exact hn
  have hl1 : carry Q 1 = 1 := by
    change (Q 0 + 0) / 10 = 1
    omega
  have hl2 : carry Q 2 = 0 := by
    change (Q 1 + carry Q 1) / 10 = 0
    omega
  have hl3 : carry Q 3 = 0 := by
    change (Q 2 + carry Q 2) / 10 = 0
    omega
  have hi1 : L - 1 - 1 = L - 2 := by omega
  have hi2 : L - 1 - 2 = L - 3 := by omega
  have hi3 : L - 1 - 3 = L - 4 := by omega
  have hb2 := carry_bounded Q L ha.2.2.1 (L - 2) (by omega)
  have hb3 := carry_bounded Q L ha.2.2.1 (L - 3) (by omega)
  have hb4 := carry_bounded Q L ha.2.2.1 (L - 4) (by omega)
  have hc1 := (folded_carry_transition Q L 1 (by omega) ha.2.2.2.1).2
  have hc2 := (folded_carry_transition Q L 2 (by omega) ha.2.2.2.1).2
  have hc3 := (folded_carry_transition Q L 3 (by omega) ha.2.2.2.1).2
  rw [hi1, hq1] at hc1
  rw [hi2, hq2] at hc2
  rw [hi3] at hc3
  have hh1 : carry Q (L - 1) = 0 := by omega
  have hh2 : carry Q (L - 2) = 0 := by omega
  have hd0 := folded_delay_update Q L 0 ha.1 ha.2.2.2.1
  simp only [Nat.zero_add, Nat.sub_zero, hq0, hh1] at hd0
  have hd1 := folded_delay_update Q L 1 (by omega) ha.2.2.2.1
  rw [hi1, hq1, hh2] at hd1
  have hd2 := folded_delay_update Q L 2 (by omega) ha.2.2.2.1
  rw [hi2, hq2, hc3] at hd2
  have he0 := next_column_overflow_outer Q L ha.1 hg
  rw [hq0, hl1] at he0
  have hS0 : S 0 = 2 := by
    change nextColumns Q L 0 = 2
    omega
  have he1 := folded_emission_overflow Q L 1 (by omega) hg
  rw [hl1, hq1, hd0] at he1
  have hS1 : S 1 = 2 := by
    change nextColumns Q L 1 = 2
    omega
  have he2 := folded_emission_overflow Q L 2 (by omega) hg
  rw [hl2, hq2, hd1] at he2
  have hS2 : S 2 = 7 := by
    change nextColumns Q L 2 = 7
    omega
  have he3 := folded_emission_overflow Q L 3 (by omega) hg
  rw [hl3, hd2] at he3
  have hS3 : S 3 = thirdValue 7 (Q 3) (carry Q (L - 4)) := by
    exact he3
  let p := profileState S (L + 1) hS.2.2.1 h0 1 (by omega)
  let q := profileState S (L + 1) hS.2.2.1 h0 2 (by omega)
  let r := profileState S (L + 1) hS.2.2.1 h0 3 (by omega)
  let s := profileState S (L + 1) hS.2.2.1 h0 4 (by omega)
  have e0 := profile_edgeB S (L + 1) hS.2.2.1 hS.2.2.2.1
    h0 h1 0 (by omega) (hsmall 0 (by omega))
  have e1 := profile_edgeB S (L + 1) hS.2.2.1 hS.2.2.2.1
    h0 h1 1 (by omega) (hsmall 1 (by omega))
  have e2 := profile_edgeB S (L + 1) hS.2.2.1 hS.2.2.2.1
    h0 h1 2 (by omega) (hsmall 2 (by omega))
  have e3 := profile_edgeB S (L + 1) hS.2.2.1 hS.2.2.2.1
    h0 h1 3 (by omega) (hsmall 3 (by omega))
  rw [profileState_zero S (L + 1) hS.2.2.1 h0 h1] at e0
  have es0 : (⟨S 0, by have hb := hS.2.2.1 0 (by omega); omega⟩ : Symbol) = 2 := by
    apply Fin.ext
    exact hS0
  have es1 : (⟨S 1, by have hb := hS.2.2.1 1 (by omega); omega⟩ : Symbol) = 2 := by
    apply Fin.ext
    exact hS1
  have es2 : (⟨S 2, by have hb := hS.2.2.1 2 (by omega); omega⟩ : Symbol) = 7 := by
    apply Fin.ext
    exact hS2
  have es3 : (⟨S 3, by have hb := hS.2.2.1 3 (by omega); omega⟩ : Symbol) =
      thirdSymbol 7 (Q 3) (carry Q (L - 4)) := by
    apply Fin.ext
    exact hS3
  rw [es0] at e0
  rw [es1] at e1
  rw [es2] at e2
  rw [es3] at e3
  have hr := zero_seven_boundary p q r e0 e1 e2
  have hm := (edgeB_masks r s (thirdSymbol 7 (Q 3) (carry Q (L - 4))) e3).2
  exact zero_seven_fourth_mask
    ⟨Q 3, by have hb := ha.2.2.1 3 (by omega); omega⟩
    ⟨carry Q (L - 4), by omega⟩ r hr hm

private theorem canonical_1000_zero_seven_fourth (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L) (hL : 4 ≤ L)
    (hg : carry (columnSum d L) L = 1)
    (h0 : carry (nextColumns (columnSum d L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d L) L) (L + 1)) (L + 1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d L) L)
      (L + 1)) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (step (step (step (step n)))))
    (hq0 : columnSum d L 0 = 11)
    (hq1 : columnSum d L 1 = 0) (hq2 : columnSum d L 2 = 7) :
    columnSum d L 3 = 0 := by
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
  apply whole_word_zero_seven_fourth (columnSum d L) L
    (NormalizationBridge.canonical_admissible n d L hcan) hL hg h0 h1
    ?_ hq0 hq1 hq2
  simpa only [hpost] using hsmall

private theorem physical_second_support (U : Nat → Nat) (L : Nat)
    (hU : Admissible L U) (hL : 3 ≤ L)
    (hcU : carry U L = 0)
    (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hQ : Q U L 0 = 11)
    (hallowed : Allowed (Q U L 1)) :
    Support (U 1) (T U L 1) (R U L 1) (Q U L 1)
      (carry U (L - 2)) (carry (T U L) (L - 2))
      (carry (R U L) (L - 2)) := by
  apply (scalar_support_iff _ _ _ _ _ _ _).mp
  rcases second_column_data U L hU hL hcU hcT hcR hQ with
    ⟨ha, hb, hc, hh, hk, hj, h0, he, h1, hf, h2, hg⟩
  exact ⟨ha, hb, hc, hh, hk, hj, h0, he, h1, hf, h2, hg, hallowed⟩

private theorem zero_coordinates (a b c h k j : Nat)
    (hs : Support a b c 0 h k j) :
    a = 7 ∧ b = 15 ∧ c = 10 ∧ h = 1 ∧ k = 0 ∧ j = 0 := by
  rcases hs with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
  all_goals rcases hc with ⟨hca, hcb, hcc, hcz, hch, hck, hcj⟩
  all_goals omega

private theorem canonical_zero_seven_forward_fourth (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L)
    (hL : 4 ≤ L)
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
    (hpal : Palindrome (step (step (step (step (step (step (step (n)))))))))
    (hQone : Q (columnSum d L) L 1 = 0)
    (hQtwo : Q (columnSum d L) L 2 = 7) :
    Q (columnSum d L) L 3 = 0 := by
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
  have h := canonical_1000_zero_seven_fourth
    (step (step (step n))) (DecimalDigits.output (R (columnSum d L) L)) L hcanQ hL
    (by rw [← hQrow]; exact hg)
    (by rw [← hQrow]; exact h0)
    (by rw [← hQrow]; exact h1)
    (by rw [← hQrow]; exact h2) hpal
    (by rw [← hQrow]; exact hQ)
    (by rw [← hQrow]; exact hQone)
    (by rw [← hQrow]; exact hQtwo)
  simpa only [← hQrow] using h


/-- The same physical fourth columns, including all reflected carry overlaps. -/
private theorem zero_seven_fourth_data (U : Nat → Nat) (L : Nat)
    (hU : Admissible L U) (hL : 4 ≤ L)
    (hcU : carry U L = 0)
    (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hQ : Q U L 0 = 11)
    (hUone : U 1 = 7) (hTone : T U L 1 = 15) (hRone : R U L 1 = 10)
    (hUtwo : U 2 = 10) (hTtwo : T U L 2 = 1) (hRtwo : R U L 2 = 3)
    (hUhigh : carry U (L - 3) = 1)
    (hThigh : carry (T U L) (L - 3) = 0)
    (hRhigh : carry (R U L) (L - 3) = 0) :
    ThirdData 10 1 3 1 0 0 (U 3) (T U L 3) (R U L 3) (Q U L 3)
      (carry U (L - 4)) (carry (T U L) (L - 4))
      (carry (R U L) (L - 4)) := by
  have hT : Admissible L (T U L) := by
    simpa only [T, nextWidth, hcU, if_true] using
      NormalizationBridge.admissible_next U L hU
  have hR : Admissible L (R U L) := by
    simpa only [R, nextWidth, hcT, if_true] using
      NormalizationBridge.admissible_next (T U L) L hT
  obtain ⟨_, _, _, hUlow1, hTlow1, hRlow1, _, _, _⟩ :=
    outer_chain U L hU (by omega) hcU hcT hcR hQ
  have hUlow2 : carry U 2 = 0 := by
    change (U 1 + carry U 1) / 10 = 0
    omega
  have hTlow2 : carry (T U L) 2 = 1 := by
    change (T U L 1 + carry (T U L) 1) / 10 = 1
    omega
  have hRlow2 : carry (R U L) 2 = 1 := by
    change (R U L 1 + carry (R U L) 1) / 10 = 1
    omega
  have hUlow3 : carry U 3 = 1 := by
    change (U 2 + carry U 2) / 10 = 1
    omega
  have hTlow3 : carry (T U L) 3 = 0 := by
    change (T U L 2 + carry (T U L) 2) / 10 = 0
    omega
  have hRlow3 : carry (R U L) 3 = 0 := by
    change (R U L 2 + carry (R U L) 2) / 10 = 0
    omega
  have hi : 3 < L := by omega
  have hindex : L - 1 - 3 = L - 4 := by omega
  have hUtransition := (folded_carry_transition U L 3 hi hU.2.2.2.1).2
  have hTtransition := (folded_carry_transition (T U L) L 3 hi hT.2.2.2.1).2
  have hRtransition := (folded_carry_transition (R U L) L 3 hi hR.2.2.2.1).2
  rw [hindex, hUhigh] at hUtransition
  rw [hindex, hThigh] at hTtransition
  rw [hindex, hRhigh] at hRtransition
  have hUemit := folded_emission_no_overflow U L 3 hi hU.2.2.2.1 hcU
  have hTemit := folded_emission_no_overflow (T U L) L 3 hi hT.2.2.2.1 hcT
  have hRemit := folded_emission_no_overflow (R U L) L 3 hi hR.2.2.2.1 hcR
  simp only [hindex, hUlow3] at hUemit
  simp only [hindex, hTlow3] at hTemit
  simp only [hindex, hRlow3] at hRemit
  exact ⟨hU.2.2.1 3 hi, hT.2.2.1 3 hi, hR.2.2.1 3 hi,
    carry_bounded U L hU.2.2.1 (L - 4) (by omega),
    carry_bounded (T U L) L hT.2.2.1 (L - 4) (by omega),
    carry_bounded (R U L) L hR.2.2.1 (L - 4) (by omega),
    hUtransition, hUemit, hTtransition, hTemit, hRtransition, hRemit⟩

theorem canonical_0001000_zero_seven_fourth (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L)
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
    (hpal : Palindrome (step (step (step (step (step (step (step (n)))))))))
    (hQone : Q (columnSum d L) L 1 = 0)
    (hQtwo : Q (columnSum d L) L 2 = 7) :
    5 ≤ L ∧ columnSum d L 0 = 1 ∧ columnSum d L 1 = 7 ∧
      columnSum d L 2 = 10 ∧ columnSum d L 3 = 9 ∧
      Q (columnSum d L) L 3 = 0 ∧
      carry (columnSum d L) (L - 4) = 1 ∧
      carry (T (columnSum d L) L) (L - 4) = 0 ∧
      carry (R (columnSum d L) L) (L - 4) = 0 := by
  let U := columnSum d L
  change Q U L 1 = 0 at hQone
  change Q U L 2 = 7 at hQtwo
  have hU : Admissible L U :=
    NormalizationBridge.canonical_admissible n d L hcan
  have hUzero : U 0 = 1 := (outer_chain U L hU hL hcU hcT hcR hQ).1
  have hallowed : Allowed (Q U L 1) := by rw [hQone]; decide
  have hs := physical_second_support U L hU hL hcU hcT hcR hQ hallowed
  have hs0 : Support (U 1) (T U L 1) (R U L 1) 0
      (carry U (L - 2)) (carry (T U L) (L - 2))
      (carry (R U L) (L - 2)) := by
    simpa only [hQone] using hs
  obtain ⟨hUone, hTone, hRone, hUhigh2, hThigh2, hRhigh2⟩ :=
    zero_coordinates _ _ _ _ _ _ hs0
  have ht : ThirdData 7 15 10 1 0 0
      (U 2) (T U L 2) (R U L 2) 7
      (carry U (L - 3)) (carry (T U L) (L - 3))
      (carry (R U L) (L - 3)) := by
    simpa only [ThirdData, hUone, hTone, hRone, hUhigh2, hThigh2, hRhigh2, hQtwo] using
      third_column_data U L hU hL hcU hcT hcR hQ
  obtain ⟨hUtwo, hTtwo, hRtwo, hUhigh3, hThigh3, hRhigh3⟩ :=
    OuterElevenZeroSevenScalar.third_tuple
      (U 2) (T U L 2) (R U L 2)
      (carry U (L - 3)) (carry (T U L) (L - 3))
      (carry (R U L) (L - 3)) ht
  have hL4 : 4 ≤ L := by
    by_cases hgood : 4 ≤ L
    · exact hgood
    · have hwidth : L = 3 := by omega
      have hsym := hU.2.2.2.1 0 (by omega)
      have heq : U 0 = U 2 := by simpa only [hwidth] using hsym
      omega
  have hQthree : Q U L 3 = 0 :=
    canonical_zero_seven_forward_fourth n d L hcan hL4
      hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hQtwo
  have hfourth := zero_seven_fourth_data U L hU hL4 hcU hcT hcR hQ
    hUone hTone hRone hUtwo hTtwo hRtwo hUhigh3 hThigh3 hRhigh3
  rw [hQthree] at hfourth
  obtain ⟨hUthree, hTthree, hRthree, hUhigh4, hThigh4, hRhigh4⟩ :=
    OuterElevenZeroSevenScalar.fourth_tuple
      (U 3) (T U L 3) (R U L 3)
      (carry U (L - 4)) (carry (T U L) (L - 4))
      (carry (R U L) (L - 4)) hfourth
  have hL5 : 5 ≤ L := by
    by_cases hgood : 5 ≤ L
    · exact hgood
    · have hwidth : L = 4 := by omega
      have hsym := hU.2.2.2.1 0 (by omega)
      have heq : U 0 = U 3 := by simpa only [hwidth] using hsym
      omega
  exact ⟨hL5, hUzero, hUone, hUtwo, hUthree, hQthree, hUhigh4, hThigh4, hRhigh4⟩

#print axioms canonical_0001000_zero_seven_fourth
end P196.Actual196NongrowthAdjacency.OuterElevenZeroSevenFourth
