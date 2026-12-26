import P196.Actual196NongrowthAdjacency.Incoming1000Prefix
import P196.Actual196NongrowthAdjacency.OuterElevenThirdColumn

/-!
Excluded continuation: exact shared forward prefix after an outer-eleven growth.
All new endpoints are UNCOMPILED. The accepted incoming1000/Profiles APIs
supply the same physical word 和 shared boundary states. No complete-word
realizability or all-time196 exclusion is inferred from a finite path.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenForwardPrefix

open DecimalDigits FoldedDecimal Lychrel196
open P196.Agent9.InverseFibers
open Incoming1000Prefix

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def thirdValue (z w e : Nat) : Nat :=
  (w + (z + 1) / 10) % 10 + (z + (w + e) / 10) % 10

def thirdSymbol (z w e : Nat) : Symbol :=
  ⟨thirdValue z w e, by
    have h0 := Nat.mod_lt (w + (z + 1) / 10) (by decide : 0 < 10)
    have h1 := Nat.mod_lt (z + (w + e) / 10) (by decide : 0 < 10)
    unfold thirdValue
    omega⟩

private theorem second_value_four (z w e : Nat)
    (hz : z = 2 ∨ z = 11) (hw : w ≤ 18) (he : e ≤ 1) :
    secondValue 11 z ((w + e) / 10) = 4 := by
  rcases hz with rfl | rfl <;> unfold secondValue <;> omega

private theorem two_four_boundary : ∀ p q : ProductState,
    edgeB (2 : Symbol) 0 p = true →
    edgeB (4 : Symbol) p q = true → p = 4 ∧ q = 5 := by decide

private theorem third_mask_support : ∀ z w : Symbol, ∀ e : Fin 2,
    (z.val = 2 ∨ z.val = 11) →
    outgoingB (thirdSymbol z.val w.val e.val) 5 = true →
    w.val = 7 ∨ w.val = 16 := by decide

private theorem nine_from_five : ∀ r : ProductState,
    edgeB (9 : Symbol) 5 r = true → r = 5 := by decide

/-- The three edges share both intermediate states. The high carry
entering Q's third reflected column is the SAME e in both emissions. -/
theorem shared_growth_third (z w e : Nat)
    (hz : z = 2 ∨ z = 11) (hw : w ≤ 18) (he : e ≤ 1)
    (p q r : ProductState)
    (h0 : edgeB (2 : Symbol) 0 p = true)
    (h1 : edgeB (secondSymbol 11 z ((w + e) / 10)) p q = true)
    (h2 : edgeB (thirdSymbol z w e) q r = true) :
    (w = 7 ∨ w = 16) ∧ thirdValue z w e = 9 ∧
      p = 4 ∧ q = 5 ∧ r = 5 := by
  have hsecond : secondSymbol 11 z ((w + e) / 10) = (4 : Symbol) := by
    apply Fin.ext
    exact second_value_four z w e hz hw he
  rw [hsecond] at h1
  obtain ⟨hp, hq⟩ := two_four_boundary p q h0 h1
  have hmask := (edgeB_masks q r (thirdSymbol z w e) h2).2
  rw [hq] at hmask
  have hz19 : z < 19 := by rcases hz with hz | hz <;> omega
  have hcases := third_mask_support ⟨z, hz19⟩ ⟨w, by omega⟩
    ⟨e, by omega⟩ hz hmask
  have hthird : thirdValue z w e = 9 := by
    rcases hz with rfl | rfl <;>
      rcases hcases with rfl | rfl <;> unfold thirdValue <;> omega
  have hsymbol : thirdSymbol z w e = (9 : Symbol) := by
    apply Fin.ext
    exact hthird
  rw [hq, hsymbol] at h2
  exact ⟨hcases, hthird, hp, hq, nine_from_five r h2⟩

/-- One complete outer-eleven growth followed by the same two nongrowth
scans 和 their coefficientwise-small terminal row. No new inverse word,
carry port, or independent intermediate product state is selected. -/
theorem whole_word_third (Q : Nat → Nat) (L : Nat)
    (ha : Admissible L Q) (hL : 3 ≤ L)
    (hg : carry Q L = 1)
    (h0 : carry (nextColumns Q L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns Q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ i, i < L + 1 →
      nextColumns (nextColumns (nextColumns Q L) (L + 1)) (L + 1) i ≤ 9)
    (hq0 : Q 0 = 11) (hq1 : Q 1 = 2 ∨ Q 1 = 11) :
    (Q 2 = 7 ∨ Q 2 = 16) ∧
      nextColumns Q L 0 = 2 ∧
      nextColumns Q L 1 = 4 ∧
      nextColumns Q L 2 = 9 := by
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
  have hf := shared_growth_third (Q 1) (Q 2) (carry Q (L - 3))
    hq1 hQ2 hcarry p q r e0 e1 e2
  have hSfour : S 1 = 4 :=
    hS1.trans (second_value_four (Q 1) (Q 2) (carry Q (L - 3)) hq1 hQ2 hcarry)
  exact ⟨hf.1, hS0, hSfour, hS2.trans hf.2.1⟩

/-- Original canonical1000 history, with all four literal terminal
carry decisions explicit 和 the same fourth-output palindrome. -/
theorem canonical_1000_third (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L) (hL : 3 ≤ L)
    (hg : carry (columnSum d L) L = 1)
    (h0 : carry (nextColumns (columnSum d L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d L) L) (L + 1)) (L + 1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d L) L)
      (L + 1)) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (step (step (step (step n)))))
    (hq0 : columnSum d L 0 = 11)
    (hq1 : columnSum d L 1 = 2 ∨ columnSum d L 1 = 11) :
    (columnSum d L 2 = 7 ∨ columnSum d L 2 = 16) ∧
      nextColumns (columnSum d L) L 0 = 2 ∧
      nextColumns (columnSum d L) L 1 = 4 ∧
      nextColumns (columnSum d L) L 2 = 9 := by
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
  apply whole_word_third (columnSum d L) L
    (NormalizationBridge.canonical_admissible n d L hcan) hL hg h0 h1
    ?_ hq0 hq1
  simpa only [hpost] using hsmall

/-- Keep both complete third-column tuples for Q1=2. The fixed
second-column tuple comes from the existing scalar support certificate.
The future Q high carry is not any of hn,kn,jn in this statement. -/
theorem two_third_of_backward_data (x y v w hn kn jn : Nat)
    (hd : OuterElevenThirdColumn.ThirdData 7 15 11 1 1 0 x y v w hn kn jn)
    (hforward : w = 7 ∨ w = 16) :
    (x = 15 ∧ y = 11 ∧ v = 3 ∧ w = 7 ∧ hn = 1 ∧ kn = 0 ∧ jn = 0) ∨
    (x = 16 ∧ y = 13 ∧ v = 7 ∧ w = 16 ∧ hn = 1 ∧ kn = 0 ∧ jn = 1) := by
  rcases hd with ⟨hx, hy, hv, hhn, hkn, hjn, hh, hey, hk, hev, hj, hew⟩
  rcases hforward with rfl | rfl
  · left
    refine ⟨?_, ?_, ?_, rfl, ?_, ?_, ?_⟩ <;> omega
  · right
    refine ⟨?_, ?_, ?_, rfl, ?_, ?_, ?_⟩ <;> omega

/-- Keep the complete third-column tuple for Q1=11. This is a
conditional composition with the existing backward ThirdData; it neither
constructs a complete word nor asserts positive predecessor existence. -/
theorem eleven_third_of_backward_data (x y v w hn kn jn : Nat)
    (hd : OuterElevenThirdColumn.ThirdData 8 17 15 1 1 1 x y v w hn kn jn)
    (hforward : w = 7 ∨ w = 16) :
    x = 18 ∧ y = 16 ∧ v = 13 ∧ w = 7 ∧ hn = 0 ∧ kn = 0 ∧ jn = 0 := by
  rcases hd with ⟨hx, hy, hv, hhn, hkn, hjn, hh, hey, hk, hev, hj, hew⟩
  rcases hforward with rfl | rfl
  · refine ⟨?_, ?_, ?_, rfl, ?_, ?_, ?_⟩ <;> omega
  · exfalso
    omega

#print axioms shared_growth_third
#print axioms whole_word_third
#print axioms canonical_1000_third
#print axioms two_third_of_backward_data
#print axioms eleven_third_of_backward_data
end P196.Actual196NongrowthAdjacency.OuterElevenForwardPrefix
