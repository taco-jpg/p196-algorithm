import P196.Orbit196.NongrowthWindows.OuterEleven.Support
import P196.Orbit196.NongrowthWindows.OuterEleven.ForwardPrefix
import P196.Orbit196.NongrowthWindows.OuterEleven.ScalarSupport
import P196.Orbit196.NongrowthWindows.OuterEleven.ZeroBranch.ThirdRestriction

/-!
SOURCE_ONLY. Exact zero-branch third-column projection.
The same canonical word follows the complete literal0001000 history and
the supplied seventh-output palindrome. All physical carry states remain
shared. This conditional projection does not exclude actual196 occurrences.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenZeroThirdProjection

open DecimalDigits FoldedDecimal Lychrel196
open P196.Agent9.InverseFibers
open Incoming1000Prefix OuterElevenForwardPrefix
open OuterElevenSupport OuterElevenScalarSupport OuterElevenThirdColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem second_value_two (w e : Nat) (hw : w ≤ 18) (he : e ≤ 1) :
    secondValue 11 0 ((w + e) / 10) = 2 := by
  unfold secondValue
  omega

private theorem two_two_boundary : ∀ p q : ProductState,
    edgeB (2 : Symbol) 0 p = true →
    edgeB (2 : Symbol) p q = true → p = 0 ∧ (q = 0 ∨ q = 4) := by decide

private theorem zero_third_mask_support : ∀ w : Symbol, ∀ e : Fin 2,
    ∀ q : ProductState, (q = 0 ∨ q = 4) →
    outgoingB (thirdSymbol 0 w.val e.val) q = true →
    w.val ∈ [0,1,2,4,5,6,7,10,11,13,14,15,16] := by decide

private theorem shared_zero_third (w e : Nat)
    (hw : w ≤ 18) (he : e ≤ 1) (p q r : ProductState)
    (h0 : edgeB (2 : Symbol) 0 p = true)
    (h1 : edgeB (secondSymbol 11 0 ((w + e) / 10)) p q = true)
    (h2 : edgeB (thirdSymbol 0 w e) q r = true) :
    w ∈ [0,1,2,4,5,6,7,10,11,13,14,15,16] := by
  have hsecond : secondSymbol 11 0 ((w + e) / 10) = (2 : Symbol) := by
    apply Fin.ext
    exact second_value_two w e hw he
  rw [hsecond] at h1
  have hq := (two_two_boundary p q h0 h1).2
  have hmask := (edgeB_masks q r (thirdSymbol 0 w e) h2).2
  exact zero_third_mask_support ⟨w, by omega⟩ ⟨e, by omega⟩ q hq hmask

private theorem whole_word_zero_third (Q : Nat → Nat) (L : Nat)
    (ha : Admissible L Q) (hL : 3 ≤ L)
    (hg : carry Q L = 1)
    (h0 : carry (nextColumns Q L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns Q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ i, i < L + 1 →
      nextColumns (nextColumns (nextColumns Q L) (L + 1)) (L + 1) i ≤ 9)
    (hq0 : Q 0 = 11) (hq1 : Q 1 = 0) :
    Q 2 ∈ [0,1,2,4,5,6,7,10,11,13,14,15,16] := by
  let S := nextColumns Q L
  have hw : nextWidth Q L = L + 1 := by simp only [nextWidth, hg, Nat.one_ne_zero, if_false]
  have hS : Admissible (L + 1) S := by
    have hn := NormalizationBridge.admissible_next Q L ha
    rw [hw] at hn
    exact hn
  have hlow1 : carry Q 1 = 1 := by
    change (Q 0 + 0) / 10 = 1
    omega
  have hlow2 : carry Q 2 = (Q 1 + 1) / 10 := by
    change (Q 1 + carry Q 1) / 10 = (Q 1 + 1) / 10
    rw [hlow1]
  have hindex1 : L - 1 - 1 = L - 2 := by omega
  have hindex2 : L - 1 - 2 = L - 3 := by omega
  have hhigh1 := (folded_carry_transition Q L 1 (by omega) ha.2.2.2.1).2
  have hhigh2 := (folded_carry_transition Q L 2 (by omega) ha.2.2.2.1).2
  rw [hindex1] at hhigh1
  rw [hindex2] at hhigh2
  have hdelay0 := folded_delay_update Q L 0 ha.1 ha.2.2.2.1
  simp only [Nat.zero_add, Nat.sub_zero, hq0] at hdelay0
  have hdelay1 := folded_delay_update Q L 1 (by omega) ha.2.2.2.1
  rw [hindex1] at hdelay1
  have he0 := next_column_overflow_outer Q L ha.1 hg
  rw [hq0, hlow1] at he0
  have hS0 : S 0 = 2 := by
    change nextColumns Q L 0 = 2
    omega
  have he1 := folded_emission_overflow Q L 1 (by omega) hg
  rw [hlow1, hdelay0, hhigh1, hhigh2] at he1
  have hS1 : S 1 = secondValue 11 (Q 1) ((Q 2 + carry Q (L - 3)) / 10) := he1
  have he2 := folded_emission_overflow Q L 2 (by omega) hg
  rw [hlow2, hdelay1, hhigh2] at he2
  have hS2 : S 2 = thirdValue (Q 1) (Q 2) (carry Q (L - 3)) := he2

  let p := profileState S (L + 1) hS.2.2.1 h0 1 (by omega)
  let q := profileState S (L + 1) hS.2.2.1 h0 2 (by omega)
  let r := profileState S (L + 1) hS.2.2.1 h0 3 (by omega)
  have e0 := profile_edgeB S (L + 1) hS.2.2.1 hS.2.2.2.1
    h0 h1 0 (by omega) (hsmall 0 (by omega))
  have e1 := profile_edgeB S (L + 1) hS.2.2.1 hS.2.2.2.1
    h0 h1 1 (by omega) (hsmall 1 (by omega))
  have e2 := profile_edgeB S (L + 1) hS.2.2.1 hS.2.2.2.1
    h0 h1 2 (by omega) (hsmall 2 (by omega))
  rw [profileState_zero S (L + 1) hS.2.2.1 h0 h1] at e0
  have es0 : (⟨S 0, by have hb := hS.2.2.1 0 (by omega); omega⟩ : Symbol) = 2 := by
    apply Fin.ext
    exact hS0
  have es1 : (⟨S 1, by have hb := hS.2.2.1 1 (by omega); omega⟩ : Symbol) =
      secondSymbol 11 (Q 1) ((Q 2 + carry Q (L - 3)) / 10) := by
    apply Fin.ext
    exact hS1
  have es2 : (⟨S 2, by have hb := hS.2.2.1 2 (by omega); omega⟩ : Symbol) =
      thirdSymbol (Q 1) (Q 2) (carry Q (L - 3)) := by
    apply Fin.ext
    exact hS2
  rw [es0] at e0
  rw [es1] at e1
  rw [es2] at e2
  have hQ2 := ha.2.2.1 2 (by omega)
  have hcarry := carry_bounded Q L ha.2.2.1 (L - 3) (by omega)
  rw [hq1] at e1 e2
  exact shared_zero_third (Q 2) (carry Q (L - 3))
    hQ2 hcarry p q r e0 e1 e2

private theorem canonical_1000_zero_third (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L) (hL : 3 ≤ L)
    (hg : carry (columnSum d L) L = 1)
    (h0 : carry (nextColumns (columnSum d L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d L) L) (L + 1)) (L + 1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d L) L)
      (L + 1)) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (step (step (step (step n)))))
    (hq0 : columnSum d L 0 = 11)
    (hq1 : columnSum d L 1 = 0) :
    columnSum d L 2 ∈ [0,1,2,4,5,6,7,10,11,13,14,15,16] := by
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
  apply whole_word_zero_third (columnSum d L) L
    (NormalizationBridge.canonical_admissible n d L hcan) hL hg h0 h1
    ?_ hq0 hq1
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

private theorem canonical_zero_forward_cases (n : Nat) (d : Nat → Nat) (L : Nat)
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
    (hQone : Q (columnSum d L) L 1 = 0) :
    Q (columnSum d L) L 2 ∈ [0,1,2,4,5,6,7,10,11,13,14,15,16] := by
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
  have h := canonical_1000_zero_third
    (step (step (step n))) (DecimalDigits.output (R (columnSum d L) L)) L hcanQ hL
    (by rw [← hQrow]; exact hg)
    (by rw [← hQrow]; exact h0)
    (by rw [← hQrow]; exact h1)
    (by rw [← hQrow]; exact h2) hpal
    (by rw [← hQrow]; exact hQ)
    (by rw [← hQrow]; exact hQone)
  simpa only [← hQrow] using h



/-- Complete canonical0001000 history, including the final palindrome.
The source and output coefficients are those of this SAME ordinary orbit. -/
theorem canonical_0001000_zero_third (n : Nat) (d : Nat → Nat) (L : Nat)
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
    (hQone : Q (columnSum d L) L 1 = 0) :
    columnSum d L 0 = 1 ∧ columnSum d L 1 = 7 ∧
      (columnSum d L 2 = 10 ∨ columnSum d L 2 = 11) ∧
      Q (columnSum d L) L 2 ∈ [4,5,6,7,10,11,13,14,15,16] := by
  let U := columnSum d L
  change Q U L 1 = 0 at hQone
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
      (U 2) (T U L 2) (R U L 2) (Q U L 2)
      (carry U (L - 3)) (carry (T U L) (L - 3))
      (carry (R U L) (L - 3)) := by
    simpa only [ThirdData, hUone, hTone, hRone, hUhigh2, hThigh2, hRhigh2] using
      third_column_data U L hU hL hcU hcT hcR hQ
  have hforward := canonical_zero_forward_cases n d L hcan hL
    hcU hcT hcR hQ hg h0 h1 h2 hpal hQone
  have hprojection := OuterElevenThirdColumn.zero_third_scalar_restriction
    (U 2) (T U L 2) (R U L 2) (Q U L 2)
    (carry U (L - 3)) (carry (T U L) (L - 3))
    (carry (R U L) (L - 3)) ht hforward
  exact ⟨hUzero, hUone, hprojection.1, hprojection.2⟩

#print axioms canonical_0001000_zero_third
end P196.Actual196NongrowthAdjacency.OuterElevenZeroThirdProjection
