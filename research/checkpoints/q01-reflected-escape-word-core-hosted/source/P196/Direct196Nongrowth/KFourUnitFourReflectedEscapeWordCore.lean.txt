import P196.Foundations.LychrelDigitSums

/-!
A complete symmetric decimal word with a positive reflected escape.
This is a different seed. No occurrence on the orbit of 196 is asserted.
SOURCE_ONLY_UNCOMPILED: finite kernel-checkable obligations only.
-/
namespace Direct196Nongrowth.KFourUnitFourReflectedEscapeWordCore
open Lychrel196 DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false

def wordWidth : Nat → Nat
  | 0 => 48
  | 1 => 48
  | 2 => 49
  | 3 => 49
  | 4 => 49
  | 5 => 50
  | 6 => 50
  | 7 => 51
  | 8 => 51
  | 9 => 51
  | 10 => 51
  | 11 => 51
  | _ => 0

def wordDigits (t i : Nat) : Nat :=
  match t with
  | 0 => ([2, 4, 0, 1, 3, 1, 0, 4, 3, 4, 0, 0, 4, 7, 6, 2, 4, 1, 0, 9, 8, 8, 8, 8, 9, 9, 9, 9, 9, 0, 2, 4, 2, 7, 8, 5, 0, 0, 5, 4, 5, 0, 1, 3, 1, 0, 5, 4] : List Nat).getD i 0
  | 1 => ([6, 9, 0, 2, 6, 2, 0, 9, 7, 9, 0, 0, 9, 5, 4, 5, 8, 3, 0, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 1, 3, 8, 4, 3, 6, 0, 1, 0, 9, 7, 9, 0, 2, 6, 2, 0, 9, 6] : List Nat).getD i 0
  | 2 => ([2, 9, 1, 4, 2, 5, 0, 8, 5, 9, 1, 1, 9, 1, 8, 9, 6, 7, 1, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 2, 6, 6, 0, 8, 1, 0, 2, 0, 8, 5, 9, 1, 4, 2, 5, 0, 8, 3, 1] : List Nat).getD i 0
  | 3 => ([3, 2, 0, 5, 7, 7, 4, 9, 4, 5, 0, 2, 1, 2, 9, 7, 7, 3, 8, 9, 5, 5, 5, 5, 5, 5, 5, 5, 6, 0, 8, 3, 7, 7, 0, 2, 1, 2, 9, 4, 5, 0, 5, 7, 7, 4, 9, 2, 4] : List Nat).getD i 0
  | 4 => ([7, 4, 9, 9, 4, 5, 0, 0, 0, 0, 0, 5, 2, 4, 9, 4, 5, 7, 6, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 0, 7, 7, 4, 5, 0, 5, 2, 4, 9, 9, 9, 9, 9, 4, 5, 0, 0, 5, 7] : List Nat).getD i 0
  | 5 => ([4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 9, 9, 9, 9, 4, 4, 1, 4, 2, 2, 2, 2, 2, 2, 2, 4, 0, 3, 5, 0, 0, 0, 0, 5, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 4, 1] : List Nat).getD i 0
  | 6 => ([5, 4, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 4, 5, 0, 0, 0, 5, 9, 4, 4, 6, 4, 4, 4, 4, 4, 4, 6, 4, 4, 9, 4, 9, 9, 9, 4, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 5] : List Nat).getD i 0
  | 7 => ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 9, 8, 2, 9, 8, 8, 8, 8, 8, 2, 9, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1] : List Nat).getD i 0
  | 8 => ([1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 7, 7, 2, 2, 7, 7, 7, 7, 7, 2, 2, 7, 8, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1] : List Nat).getD i 0
  | 9 => ([2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 9, 5, 5, 5, 4, 4, 5, 5, 5, 5, 5, 4, 4, 6, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2] : List Nat).getD i 0
  | 10 => ([4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 9, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 2, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4] : List Nat).getD i 0
  | 11 => ([8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 9, 3, 0, 0, 0, 0, 2, 2, 2, 0, 0, 0, 0, 3, 9, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8] : List Nat).getD i 0
  | _ => 0

def wordNumber : Nat → Nat
  | 0 => 450131054500587242099999888890142674004340131042
  | 1 => 690262097901063483198888888880385459009790262096
  | 2 => 1380524195802018066287777777771769819119580524192
  | 3 => 4294775054921207738065555555598377921205494775023
  | 4 => 7500549999942505477021111111206754942500000549947
  | 5 => 14999999999995000053042222222414499995000000000004
  | 6 => 55000000000054999494464444446449500054999999999945
  | 7 => 110000000000000000088928888892899000000000000000000
  | 8 => 110000000000000001087227777722779000000000000000011
  | 9 => 220000000000000002064455555445559100000000000000022
  | 10 => 440000000000000004020000111000019300000000000000044
  | 11 => 880000000000000007930000222000039700000000000000088
  | _ => 0

def wordColumns (t : Nat) : Nat → Nat :=
  columnSum (wordDigits t) (wordWidth t)

def wordMode : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 0
  | 4 => 1
  | 5 => 0
  | 6 => 1
  | 7 => 0
  | 8 => 0
  | 9 => 0
  | 10 => 0
  | _ => 0

private theorem width_bounds :
    ∀ t : Fin 12, 0 < wordWidth t ∧ wordWidth t ≤ 51 := by decide +kernel

private theorem digit_bounds :
    ∀ t : Fin 12, ∀ i : Fin 51, wordDigits t i ≤ 9 := by decide +kernel

private theorem leading_digits :
    ∀ t : Fin 12, 0 < wordDigits t (wordWidth t - 1) := by decide +kernel

private theorem literal_values :
    ∀ t : Fin 12, value (wordDigits t) (wordWidth t) = wordNumber t := by
  decide +kernel

theorem word_canonical (t : Nat) (ht : t < 12) :
    Canonical (wordNumber t) (wordDigits t) (wordWidth t) := by
  have hw := width_bounds ⟨t, ht⟩
  refine ⟨hw.1, ?_, leading_digits ⟨t, ht⟩, literal_values ⟨t, ht⟩⟩
  intro i hi
  exact digit_bounds ⟨t, ht⟩ ⟨i, Nat.lt_of_lt_of_le hi hw.2⟩

theorem word_admissible (t : Nat) (ht : t < 12) :
    Admissible (wordWidth t) (wordColumns t) :=
  NormalizationBridge.canonical_admissible (wordNumber t) (wordDigits t) (wordWidth t)
    (word_canonical t ht)

private theorem column_values :
    ∀ t : Fin 11, value (wordColumns t) (wordWidth t) = wordNumber (t + 1) := by
  decide +kernel

theorem word_step (t : Nat) (ht : t < 11) :
    step (wordNumber t) = wordNumber (t + 1) := by
  exact (step_eq_word_value (wordNumber t) (wordDigits t) (wordColumns t)
    (wordWidth t) (word_canonical t (by omega)) (fun _ _ => rfl)).trans
      (column_values ⟨t, ht⟩)

private theorem closed_map_0 :
    ∀ i, i < 48 →
      nextColumns (wordColumns 0) 48 i = wordColumns 1 i := by
  have h : ∀ i : Fin 48,
      nextColumns (wordColumns 0) 48 i = wordColumns 1 i := by
    decide +kernel
  exact fun i hi => h ⟨i, hi⟩

private theorem closed_map_1 :
    ∀ i, i < 49 →
      nextColumns (wordColumns 1) 48 i = wordColumns 2 i := by
  have h : ∀ i : Fin 49,
      nextColumns (wordColumns 1) 48 i = wordColumns 2 i := by
    decide +kernel
  exact fun i hi => h ⟨i, hi⟩

private theorem closed_map_2 :
    ∀ i, i < 49 →
      nextColumns (wordColumns 2) 49 i = wordColumns 3 i := by
  have h : ∀ i : Fin 49,
      nextColumns (wordColumns 2) 49 i = wordColumns 3 i := by
    decide +kernel
  exact fun i hi => h ⟨i, hi⟩

private theorem closed_map_3 :
    ∀ i, i < 49 →
      nextColumns (wordColumns 3) 49 i = wordColumns 4 i := by
  have h : ∀ i : Fin 49,
      nextColumns (wordColumns 3) 49 i = wordColumns 4 i := by
    decide +kernel
  exact fun i hi => h ⟨i, hi⟩

private theorem closed_map_4 :
    ∀ i, i < 50 →
      nextColumns (wordColumns 4) 49 i = wordColumns 5 i := by
  have h : ∀ i : Fin 50,
      nextColumns (wordColumns 4) 49 i = wordColumns 5 i := by
    decide +kernel
  exact fun i hi => h ⟨i, hi⟩

private theorem closed_map_5 :
    ∀ i, i < 50 →
      nextColumns (wordColumns 5) 50 i = wordColumns 6 i := by
  have h : ∀ i : Fin 50,
      nextColumns (wordColumns 5) 50 i = wordColumns 6 i := by
    decide +kernel
  exact fun i hi => h ⟨i, hi⟩

private theorem closed_map_6 :
    ∀ i, i < 51 →
      nextColumns (wordColumns 6) 50 i = wordColumns 7 i := by
  have h : ∀ i : Fin 51,
      nextColumns (wordColumns 6) 50 i = wordColumns 7 i := by
    decide +kernel
  exact fun i hi => h ⟨i, hi⟩

private theorem closed_map_7 :
    ∀ i, i < 51 →
      nextColumns (wordColumns 7) 51 i = wordColumns 8 i := by
  have h : ∀ i : Fin 51,
      nextColumns (wordColumns 7) 51 i = wordColumns 8 i := by
    decide +kernel
  exact fun i hi => h ⟨i, hi⟩

private theorem closed_map_8 :
    ∀ i, i < 51 →
      nextColumns (wordColumns 8) 51 i = wordColumns 9 i := by
  have h : ∀ i : Fin 51,
      nextColumns (wordColumns 8) 51 i = wordColumns 9 i := by
    decide +kernel
  exact fun i hi => h ⟨i, hi⟩

private theorem closed_map_9 :
    ∀ i, i < 51 →
      nextColumns (wordColumns 9) 51 i = wordColumns 10 i := by
  have h : ∀ i : Fin 51,
      nextColumns (wordColumns 9) 51 i = wordColumns 10 i := by
    decide +kernel
  exact fun i hi => h ⟨i, hi⟩

private theorem closed_map_10 :
    ∀ i, i < 51 →
      nextColumns (wordColumns 10) 51 i = wordColumns 11 i := by
  have h : ∀ i : Fin 51,
      nextColumns (wordColumns 10) 51 i = wordColumns 11 i := by
    decide +kernel
  exact fun i hi => h ⟨i, hi⟩

theorem word_map (t i : Nat) (ht : t < 11) (hi : i < wordWidth (t + 1)) :
    nextColumns (wordColumns t) (wordWidth t) i = wordColumns (t + 1) i := by
  have hCases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact closed_map_0 i hi
  · exact closed_map_1 i hi
  · exact closed_map_2 i hi
  · exact closed_map_3 i hi
  · exact closed_map_4 i hi
  · exact closed_map_5 i hi
  · exact closed_map_6 i hi
  · exact closed_map_7 i hi
  · exact closed_map_8 i hi
  · exact closed_map_9 i hi
  · exact closed_map_10 i hi

theorem word_modes (t : Nat) (ht : t < 11) :
    carry (wordColumns t) (wordWidth t) = wordMode t := by
  have h : ∀ t : Fin 11, carry (wordColumns t) (wordWidth t) = wordMode t := by
    decide +kernel
  exact h ⟨t, ht⟩

private def mismatchIndex : Nat → Nat
  | 0 => 0
  | 1 => 11
  | 2 => 0
  | 3 => 0
  | 4 => 1
  | 5 => 0
  | 6 => 1
  | 7 => 0
  | 8 => 17
  | 9 => 17
  | 10 => 17
  | _ => 0

private theorem mismatches :
    ∀ t : Fin 11, mismatchIndex t < wordWidth t ∧
      wordDigits t (mismatchIndex t) ≠
        wordDigits t (wordWidth t - 1 - mismatchIndex t) := by decide +kernel

theorem word_nonpalindrome (t : Nat) (ht : t < 11) :
    ¬ Palindrome (wordNumber t) := by
  have hc := word_canonical t (by omega)
  intro hp
  have hv : Palindrome (value (wordDigits t) (wordWidth t)) := by
    simpa only [hc.2.2.2] using hp
  have hs := (palindrome_value_iff (wordDigits t) (wordWidth t)
    hc.2.1 (Or.inr hc.2.2.1)).mp hv
  have hm := mismatches ⟨t, ht⟩
  exact hm.2 (hs (mismatchIndex t) hm.1)

theorem word_terminal_palindrome : Palindrome (wordNumber 11) := by
  have hc := word_canonical 11 (by decide)
  have hd : ∀ i, i < 51 → wordDigits 11 i = wordDigits 11 (51 - 1 - i) := by
    have h : ∀ i : Fin 51, wordDigits 11 i = wordDigits 11 (51 - 1 - i.val) := by
      decide +kernel
    exact fun i hi => h ⟨i, hi⟩
  have hp := (palindrome_value_iff (wordDigits 11) 51
    hc.2.1 (Or.inr hc.2.2.1)).mpr hd
  simpa only [hc.2.2.2] using hp

theorem word_orbit :
    ∀ t, t ≤ 11 → orbit (wordNumber 0) t = wordNumber t := by
  intro t
  induction t with
  | zero => intro _ht; rfl
  | succ t ih =>
    intro ht
    change step (orbit (wordNumber 0) t) = wordNumber (t + 1)
    rw [ih (by omega)]
    exact word_step t (by omega)

theorem word_first_palindrome :
    (∀ t, t < 11 → ¬ Palindrome (orbit (wordNumber 0) t)) ∧
      Palindrome (orbit (wordNumber 0) 11) := by
  constructor
  · intro t ht
    rw [word_orbit t (by omega)]
    exact word_nonpalindrome t ht
  · simpa only [word_orbit 11 (by decide)] using word_terminal_palindrome

theorem word_final_low : ∀ i, i < 51 → wordColumns 10 i ≤ 9 := by
  have h : ∀ i : Fin 51, wordColumns 10 i ≤ 9 := by decide +kernel
  exact fun i hi => h ⟨i, hi⟩

theorem word_phase :
    ∀ t, t < 12 →
      wordNumber t % 9 = (196 * 2 ^ (101 + t)) % 9 ∧
      wordNumber t % 11 = 0 ∧
      (101 + t) + 11 ≤ 4 * wordWidth t ∧
      2 * wordWidth t ≤ (101 + t) + 7 := by
  have h : ∀ t : Fin 12,
      wordNumber t % 9 = (196 * 2 ^ (101 + t.val)) % 9 ∧
      wordNumber t % 11 = 0 ∧
      (101 + t.val) + 11 ≤ 4 * wordWidth t ∧
      2 * wordWidth t ≤ (101 + t.val) + 7 := by decide +kernel
  exact fun t ht => h ⟨t, ht⟩

theorem word_high_and_escape :
    wordColumns 1 2 = 0 ∧ wordColumns 1 12 = 9 ∧
    wordColumns 1 11 = 1 ∧ wordColumns 0 13 = 15 ∧
    wordColumns 4 12 = 4 ∧ wordColumns 4 16 = 9 ∧
    wordColumns 4 17 = 14 ∧ wordColumns 4 18 = 13 ∧
    carry (wordColumns 4) (49 - 18) = 1 ∧
    wordColumns 7 17 = 0 ∧ wordColumns 7 18 = 9 ∧
    wordColumns 7 19 = 17 := by decide +kernel

#print axioms wordWidth
#print axioms wordDigits
#print axioms wordNumber
#print axioms wordColumns
#print axioms wordMode
#print axioms word_canonical
#print axioms word_admissible
#print axioms word_step
#print axioms word_map
#print axioms word_modes
#print axioms word_nonpalindrome
#print axioms word_terminal_palindrome
#print axioms word_orbit
#print axioms word_first_palindrome
#print axioms word_final_low
#print axioms word_phase
#print axioms word_high_and_escape

end Direct196Nongrowth.KFourUnitFourReflectedEscapeWordCore
