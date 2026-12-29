import P196.Direct196Nongrowth.Earlier000NeutralFlatEscapes
import P196.Direct196Nongrowth.Earlier000NineTenLowImage

/-! SOURCE_ONLY_UNCOMPILED.
Complete terminal continuations of the existing three width10 physical controls.
The prior U/V/R/G witness is reused in full. These finite controls do not assert
literal196 incidence or exclude an arbitrary first-nonnine spatial state.
The only all-low control has an earlier palindrome through the existing band API. -/
namespace P196.Direct196Nongrowth.Earlier000NeutralFlatTerminalControls
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000NeutralFlatEscapes
open P196.Direct196Nongrowth.Earlier000NineTenLowImage
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def escapeE (k i : Nat) : Nat :=
  match k with
  | 0 => ([1,1,0,0,0,0,0,0,0,1,1] : List Nat).getD i 0
  | 1 => ([1,0,9,9,14,8,14,9,9,0,1] : List Nat).getD i 0
  | _ => ([1,0,9,9,17,14,17,9,9,0,1] : List Nat).getD i 0

def escapeB (k i : Nat) : Nat :=
  match k with
  | 0 => ([2,2,0,0,0,0,0,0,0,2,2] : List Nat).getD i 0
  | 1 => ([2,1,9,9,8,18,8,9,9,1,2] : List Nat).getD i 0
  | _ => ([2,1,9,9,15,10,15,9,9,1,2] : List Nat).getD i 0

def escapeD (k i : Nat) : Nat :=
  match k with
  | 0 => ([4,4,0,0,0,0,0,0,0,4,4] : List Nat).getD i 0
  | 1 => ([4,2,18,18,17,16,17,18,18,2,4] : List Nat).getD i 0
  | _ => ([4,3,9,9,11,2,11,9,9,3,4] : List Nat).getD i 0

private theorem terminal_index (i : Nat) (hi : i < 11) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
    i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by
  omega

private theorem terminal_rows (k : Nat) (hk : k ≤ 2) (i : Nat) (hi : i < 11) :
    (escapeE k i ≤ 18 ∧ escapeB k i ≤ 18 ∧ escapeD k i ≤ 18) ∧
    (escapeE k i = escapeE k (11 - 1 - i) ∧
      escapeB k i = escapeB k (11 - 1 - i) ∧
      escapeD k i = escapeD k (11 - 1 - i)) ∧
    (nextColumns (escapeG k) 10 i = escapeE k i ∧
      nextColumns (escapeE k) 11 i = escapeB k i ∧
      nextColumns (escapeB k) 11 i = escapeD k i) := by
  have hK : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  have hI := terminal_index i hi
  rcases hK with rfl | rfl | rfl <;>
    rcases hI with rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> decide

private theorem admissible_eleven (q : Nat → Nat)
    (h0 : 0 < q 0) (hb : ∀ i, i < 11 → q i ≤ 18)
    (hs : ∀ i, i < 11 → q i = q (11 - 1 - i))
    (hCenter : q 5 % 2 = 0) : Admissible 11 q := by
  refine ⟨by decide, h0, hb, hs, ?_⟩
  intro i hi hMid
  have hI : i = 5 := by omega
  subst i
  exact hCenter

/-- Retain the complete existing physical control and attach every terminal row. -/
theorem neutral_flat_terminal_profiles (k : Nat) (hk : k ≤ 2) :
    (Admissible 10 (escapeU k) ∧ Admissible 10 (escapeV k) ∧
    Admissible 10 (escapeR k) ∧ Admissible 10 (escapeG k) ∧
    (∀ i, i < 10 →
      nextColumns (escapeU k) 10 i = escapeV k i ∧
      nextColumns (escapeV k) 10 i = escapeR k i ∧
      nextColumns (escapeR k) 10 i = escapeG k i) ∧
    (carry (escapeU k) 10 = 0 ∧ carry (escapeV k) 10 = 0 ∧
      carry (escapeR k) 10 = 0 ∧ carry (escapeG k) 10 = 1 ∧
      escapeU k 0 = 1 ∧ escapeU k 1 = 6 ∧ escapeU k 2 = 4 ∧
      escapeU k 3 = 12 + k ∧ escapeG k 0 = 10 ∧
      escapeG k 1 = 9 ∧ escapeG k 2 = 9 ∧ escapeG k 3 = 9 ∧
      carry (escapeU k) 3 = 0 ∧ carry (escapeV k) 3 = 1 ∧
      carry (escapeR k) 3 = 0 ∧ carry (escapeU k) 7 = 1 ∧
      carry (escapeV k) 7 = 0 ∧ carry (escapeR k) 7 = 1 ∧
      carry (escapeU k) 4 = 1 ∧
      (k = 0 → carry (escapeV k) 4 = 0 ∧ carry (escapeR k) 4 = 0 ∧
        carry (escapeU k) 6 = 0 ∧ carry (escapeV k) 6 = 0 ∧
        carry (escapeR k) 6 = 1) ∧
      (k = 1 → carry (escapeV k) 4 = 0 ∧ carry (escapeR k) 4 = 1 ∧
        carry (escapeU k) 6 = 0 ∧ carry (escapeV k) 6 = 1 ∧
        carry (escapeR k) 6 = 1) ∧
      (k = 2 → carry (escapeV k) 4 = 1 ∧ carry (escapeR k) 4 = 0 ∧
        carry (escapeU k) 6 = 1 ∧ carry (escapeV k) 6 = 0 ∧
        carry (escapeR k) 6 = 1)) ∧
    (∃ n d, 0 < n ∧ Canonical n d 10 ∧
      ∀ i, i < 10 → columnSum d 10 i = escapeU k i)) ∧
    Admissible 11 (escapeE k) ∧ Admissible 11 (escapeB k) ∧
    Admissible 11 (escapeD k) ∧
    (∀ i, i < 11 →
      nextColumns (escapeG k) 10 i = escapeE k i ∧
      nextColumns (escapeE k) 11 i = escapeB k i ∧
      nextColumns (escapeB k) 11 i = escapeD k i) ∧
    (carry (escapeE k) 11 = 0 ∧ carry (escapeB k) 11 = 0 ∧
      carry (escapeD k) 11 = 0) ∧
    (nextWidth (escapeG k) 10 = 11 ∧ nextWidth (escapeE k) 11 = 11 ∧
      nextWidth (escapeB k) 11 = 11 ∧ nextWidth (escapeD k) 11 = 11) ∧ escapeD k 0 = 4 := by
  have hOld := neutral_flat_three_escapes k hk
  have hK : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  have hHeads :
      0 < escapeE k 0 ∧ 0 < escapeB k 0 ∧ 0 < escapeD k 0 ∧
      escapeE k 5 % 2 = 0 ∧ escapeB k 5 % 2 = 0 ∧ escapeD k 5 % 2 = 0 := by
    rcases hK with rfl | rfl | rfl <;> decide
  have hE : Admissible 11 (escapeE k) :=
    admissible_eleven (escapeE k) hHeads.1
      (fun i hi => (terminal_rows k hk i hi).1.1)
      (fun i hi => (terminal_rows k hk i hi).2.1.1) hHeads.2.2.2.1
  have hB : Admissible 11 (escapeB k) :=
    admissible_eleven (escapeB k) hHeads.2.1
      (fun i hi => (terminal_rows k hk i hi).1.2.1)
      (fun i hi => (terminal_rows k hk i hi).2.1.2.1) hHeads.2.2.2.2.1
  have hD : Admissible 11 (escapeD k) :=
    admissible_eleven (escapeD k) hHeads.2.2.1
      (fun i hi => (terminal_rows k hk i hi).1.2.2)
      (fun i hi => (terminal_rows k hk i hi).2.1.2.2) hHeads.2.2.2.2.2
  have hFlags : carry (escapeE k) 11 = 0 ∧ carry (escapeB k) 11 = 0 ∧
      carry (escapeD k) 11 = 0 := by
    rcases hK with rfl | rfl | rfl <;> decide
  have hGrow : carry (escapeG k) 10 = 1 := hOld.2.2.2.2.2.1.2.2.2.1
  have hWidths :
      nextWidth (escapeG k) 10 = 11 ∧ nextWidth (escapeE k) 11 = 11 ∧
      nextWidth (escapeB k) 11 = 11 ∧ nextWidth (escapeD k) 11 = 11 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [nextWidth, hGrow, Nat.one_ne_zero, if_false]
    · simp only [nextWidth, hFlags.1, if_true]
    · simp only [nextWidth, hFlags.2.1, if_true]
    · simp only [nextWidth, hFlags.2.2, if_true]
  have hHeadD : escapeD k 0 = 4 := by
    rcases hK with rfl | rfl | rfl <;> decide
  exact ⟨hOld, hE, hB, hD, (fun i hi => (terminal_rows k hk i hi).2.2),
    hFlags, hWidths, hHeadD⟩

/-- The original all-low terminal condition selects exactly the first control. -/
theorem neutral_flat_terminal_all_low_iff (k : Nat) (hk : k ≤ 2) :
    (∀ i, i < 11 → escapeD k i ≤ 9) ↔ k = 0 := by
  have hK : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  constructor
  · intro hLow
    rcases hK with hZero | hOne | hTwo
    · exact hZero
    · have hBad := hLow 2 (by decide)
      rw [hOne] at hBad
      change (18 : Nat) ≤ 9 at hBad
      exact False.elim ((by decide : ¬ (18 : Nat) ≤ 9) hBad)
    · have hBad := hLow 4 (by decide)
      rw [hTwo] at hBad
      change (11 : Nat) ≤ 9 at hBad
      exact False.elim ((by decide : ¬ (11 : Nat) ≤ 9) hBad)
  · intro hZero
    subst k
    have hFinite : ∀ i : Fin 11, escapeD 0 i.val ≤ 9 := by decide
    intro i hi
    exact hFinite ⟨i, hi⟩

/-- On the SAME canonical G, a palindrome four steps later forces the first
control and a palindrome two steps later. No earliest-hit premise is hidden. -/
theorem canonical_terminal_escape_earlier_palindrome
    (n k : Nat) (d : Nat → Nat) (hk : k ≤ 2)
    (hcan : Canonical n d 10)
    (hColumns : ∀ i, i < 10 → columnSum d 10 i = escapeG k i)
    (hpal : Palindrome (orbit n 4)) :
    k = 0 ∧ Palindrome (orbit n 2) := by
  have hFull := neutral_flat_terminal_profiles k hk
  obtain ⟨_hE, _hB, _hD, hMaps, _hFlags, hWidths, hHeadD⟩ := hFull.2
  obtain ⟨hWG, hWE, hWB, _hWD⟩ := hWidths
  obtain ⟨e, he, hErep⟩ := representation_next n d (escapeG k) 10 hcan hColumns
  have he11 : Canonical (orbit n 1) e 11 := by
    simpa only [hWG] using he
  have hEColumns : ∀ i, i < 11 → columnSum e 11 i = escapeE k i := by
    intro i hi
    have hiG : i < nextWidth (escapeG k) 10 := by simpa only [hWG] using hi
    have hEq : columnSum e 11 i = nextColumns (escapeG k) 10 i := by
      simpa only [hWG] using hErep i hiG
    exact hEq.trans (hMaps i hi).1
  obtain ⟨b, hb, hBrep⟩ :=
    representation_next (orbit n 1) e (escapeE k) 11 he11 hEColumns
  have hb11 : Canonical (orbit n 2) b 11 := by
    simpa only [hWE] using hb
  have hBColumns : ∀ i, i < 11 → columnSum b 11 i = escapeB k i := by
    intro i hi
    have hiE : i < nextWidth (escapeE k) 11 := by simpa only [hWE] using hi
    have hEq : columnSum b 11 i = nextColumns (escapeE k) 11 i := by
      simpa only [hWE] using hBrep i hiE
    exact hEq.trans (hMaps i hi).2.1
  obtain ⟨z, hz, hDrep⟩ :=
    representation_next (orbit n 2) b (escapeB k) 11 hb11 hBColumns
  have hz11 : Canonical (orbit n 3) z 11 := by
    simpa only [hWB] using hz
  have hDColumns : ∀ i, i < 11 → columnSum z 11 i = escapeD k i := by
    intro i hi
    have hiB : i < nextWidth (escapeB k) 11 := by simpa only [hWB] using hi
    have hEq : columnSum z 11 i = nextColumns (escapeB k) 11 i := by
      simpa only [hWB] using hDrep i hiB
    exact hEq.trans (hMaps i hi).2.2
  change Palindrome (step (orbit n 3)) at hpal
  rw [← hz11.2.2.2] at hpal
  have hBad := (step_palindrome_iff z 11 hz11.1 hz11.2.1 hz11.2.2.1).mp hpal
  have hLow : ∀ i, i < 11 → escapeD k i ≤ 9 := by
    rcases hBad with hLow | hHigh
    · intro i hi
      simpa only [hDColumns i hi] using hLow i hi
    · have hImpossible : (4 : Nat) = 11 :=
        ((hDColumns 0 (by decide)).trans hHeadD).symm.trans hHigh.1
      cases hImpossible
  have hZero : k = 0 := (neutral_flat_terminal_all_low_iff k hk).1 hLow
  have hHead : columnSum d 10 0 = 10 := by
    rw [hColumns 0 (by decide), hZero]
    rfl
  have hBand : ∀ i, i < 10 → columnSum d 10 i = 9 ∨ columnSum d 10 i = 10 := by
    intro i hi
    rw [hColumns i hi, hZero]
    have hFinite : ∀ j : Fin 10, escapeG 0 j.val = 9 ∨ escapeG 0 j.val = 10 := by
      decide
    exact hFinite ⟨i, hi⟩
  exact ⟨hZero, canonical_nine_ten_palindrome_after_two n 10 d hcan hHead hBand⟩

#print axioms neutral_flat_terminal_profiles
#print axioms neutral_flat_terminal_all_low_iff
#print axioms canonical_terminal_escape_earlier_palindrome
end P196.Direct196Nongrowth.Earlier000NeutralFlatTerminalControls

