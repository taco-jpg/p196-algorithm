import P196.Foundations.LychrelDigitSums

/-!
One fixed K34 physical reverse-add chain. Its twelve numbers have the
actual196 clock residues 102 through 113, but actual196 membership and
the earlier actual history are not asserted. The first local palindrome
is eleven steps after this unrelated positive seed.
SOURCE_ONLY_UNCOMPILED. No native evaluation or resource override.
-/
namespace Direct196Nongrowth.KFourUnitFourK34Physical

open Lychrel196 DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false

def wordNumber : Nat → Nat
  | 0 => 3529520302582430000352952030258243
  | 1 => 6958040605174960000695804060517496
  | 2 => 13905191209260920001390519120926092
  | 3 => 42968093400770230004296809340077023
  | 4 => 75045097791639470007504509779163947
  | 5 => 149981295582180040014998129558218004
  | 6 => 550794151504079450055079415150407945
  | 7 => 1100498203019050000110049820301905000
  | 8 => 1105589233308450110110558923330845011
  | 9 => 2211069566607000220221106956660700022
  | 10 => 4411140233203011440441114023320301144
  | 11 => 8822170466407122880882217046640712288
  | _ => 0

def wordWidth : Nat → Nat
  | 0 => 34
  | 1 => 34
  | 2 => 35
  | 3 => 35
  | 4 => 35
  | 5 => 36
  | 6 => 36
  | 7 => 37
  | 8 => 37
  | 9 => 37
  | 10 => 37
  | 11 => 37
  | _ => 0

def wordDigits (t i : Nat) : Nat :=
  match t with
  | 0 => ([3, 4, 2, 8, 5, 2, 0, 3, 0, 2, 5, 9, 2, 5, 3, 0, 0, 0, 0, 3, 4, 2, 8, 5, 2, 0, 3, 0, 2, 5, 9, 2, 5, 3] : List Nat).getD i 0
  | 1 => ([6, 9, 4, 7, 1, 5, 0, 6, 0, 4, 0, 8, 5, 9, 6, 0, 0, 0, 0, 6, 9, 4, 7, 1, 5, 0, 6, 0, 4, 0, 8, 5, 9, 6] : List Nat).getD i 0
  | 2 => ([2, 9, 0, 6, 2, 9, 0, 2, 1, 9, 1, 5, 0, 9, 3, 1, 0, 0, 0, 2, 9, 0, 6, 2, 9, 0, 2, 1, 9, 1, 5, 0, 9, 3, 1] : List Nat).getD i 0
  | 3 => ([3, 2, 0, 7, 7, 0, 0, 4, 3, 9, 0, 8, 6, 9, 2, 4, 0, 0, 0, 3, 2, 0, 7, 7, 0, 0, 4, 3, 9, 0, 8, 6, 9, 2, 4] : List Nat).getD i 0
  | 4 => ([7, 4, 9, 3, 6, 1, 9, 7, 7, 9, 0, 5, 4, 0, 5, 7, 0, 0, 0, 7, 4, 9, 3, 6, 1, 9, 7, 7, 9, 0, 5, 4, 0, 5, 7] : List Nat).getD i 0
  | 5 => ([4, 0, 0, 8, 1, 2, 8, 5, 5, 9, 2, 1, 8, 9, 9, 4, 1, 0, 0, 4, 0, 0, 8, 1, 2, 8, 5, 5, 9, 2, 1, 8, 9, 9, 4, 1] : List Nat).getD i 0
  | 6 => ([5, 4, 9, 7, 0, 4, 0, 5, 1, 5, 1, 4, 9, 7, 0, 5, 5, 0, 0, 5, 4, 9, 7, 0, 4, 0, 5, 1, 5, 1, 4, 9, 7, 0, 5, 5] : List Nat).getD i 0
  | 7 => ([0, 0, 0, 5, 0, 9, 1, 0, 3, 0, 2, 8, 9, 4, 0, 0, 1, 1, 0, 0, 0, 0, 5, 0, 9, 1, 0, 3, 0, 2, 8, 9, 4, 0, 0, 1, 1] : List Nat).getD i 0
  | 8 => ([1, 1, 0, 5, 4, 8, 0, 3, 3, 3, 2, 9, 8, 5, 5, 0, 1, 1, 0, 1, 1, 0, 5, 4, 8, 0, 3, 3, 3, 2, 9, 8, 5, 5, 0, 1, 1] : List Nat).getD i 0
  | 9 => ([2, 2, 0, 0, 0, 7, 0, 6, 6, 6, 5, 9, 6, 0, 1, 1, 2, 2, 0, 2, 2, 0, 0, 0, 7, 0, 6, 6, 6, 5, 9, 6, 0, 1, 1, 2, 2] : List Nat).getD i 0
  | 10 => ([4, 4, 1, 1, 0, 3, 0, 2, 3, 3, 2, 0, 4, 1, 1, 1, 4, 4, 0, 4, 4, 1, 1, 0, 3, 0, 2, 3, 3, 2, 0, 4, 1, 1, 1, 4, 4] : List Nat).getD i 0
  | 11 => ([8, 8, 2, 2, 1, 7, 0, 4, 6, 6, 4, 0, 7, 1, 2, 2, 8, 8, 0, 8, 8, 2, 2, 1, 7, 0, 4, 6, 6, 4, 0, 7, 1, 2, 2, 8, 8] : List Nat).getD i 0
  | _ => 0

def wordRow (t : Nat) : Nat → Nat :=
  columnSum (wordDigits t) (wordWidth t)

private theorem word_data_0 :
    0 < wordWidth 0 ∧ wordWidth 0 ≤ 37 ∧
      0 < wordDigits 0 (wordWidth 0 - 1) ∧
      value (wordDigits 0) (wordWidth 0) = wordNumber 0 ∧
      (∀ i : Fin 37, wordDigits 0 i ≤ 9) := by
  decide +kernel

private theorem word_data_1 :
    0 < wordWidth 1 ∧ wordWidth 1 ≤ 37 ∧
      0 < wordDigits 1 (wordWidth 1 - 1) ∧
      value (wordDigits 1) (wordWidth 1) = wordNumber 1 ∧
      (∀ i : Fin 37, wordDigits 1 i ≤ 9) := by
  decide +kernel

private theorem word_data_2 :
    0 < wordWidth 2 ∧ wordWidth 2 ≤ 37 ∧
      0 < wordDigits 2 (wordWidth 2 - 1) ∧
      value (wordDigits 2) (wordWidth 2) = wordNumber 2 ∧
      (∀ i : Fin 37, wordDigits 2 i ≤ 9) := by
  decide +kernel

private theorem word_data_3 :
    0 < wordWidth 3 ∧ wordWidth 3 ≤ 37 ∧
      0 < wordDigits 3 (wordWidth 3 - 1) ∧
      value (wordDigits 3) (wordWidth 3) = wordNumber 3 ∧
      (∀ i : Fin 37, wordDigits 3 i ≤ 9) := by
  decide +kernel

private theorem word_data_4 :
    0 < wordWidth 4 ∧ wordWidth 4 ≤ 37 ∧
      0 < wordDigits 4 (wordWidth 4 - 1) ∧
      value (wordDigits 4) (wordWidth 4) = wordNumber 4 ∧
      (∀ i : Fin 37, wordDigits 4 i ≤ 9) := by
  decide +kernel

private theorem word_data_5 :
    0 < wordWidth 5 ∧ wordWidth 5 ≤ 37 ∧
      0 < wordDigits 5 (wordWidth 5 - 1) ∧
      value (wordDigits 5) (wordWidth 5) = wordNumber 5 ∧
      (∀ i : Fin 37, wordDigits 5 i ≤ 9) := by
  decide +kernel

private theorem word_data_6 :
    0 < wordWidth 6 ∧ wordWidth 6 ≤ 37 ∧
      0 < wordDigits 6 (wordWidth 6 - 1) ∧
      value (wordDigits 6) (wordWidth 6) = wordNumber 6 ∧
      (∀ i : Fin 37, wordDigits 6 i ≤ 9) := by
  decide +kernel

private theorem word_data_7 :
    0 < wordWidth 7 ∧ wordWidth 7 ≤ 37 ∧
      0 < wordDigits 7 (wordWidth 7 - 1) ∧
      value (wordDigits 7) (wordWidth 7) = wordNumber 7 ∧
      (∀ i : Fin 37, wordDigits 7 i ≤ 9) := by
  decide +kernel

private theorem word_data_8 :
    0 < wordWidth 8 ∧ wordWidth 8 ≤ 37 ∧
      0 < wordDigits 8 (wordWidth 8 - 1) ∧
      value (wordDigits 8) (wordWidth 8) = wordNumber 8 ∧
      (∀ i : Fin 37, wordDigits 8 i ≤ 9) := by
  decide +kernel

private theorem word_data_9 :
    0 < wordWidth 9 ∧ wordWidth 9 ≤ 37 ∧
      0 < wordDigits 9 (wordWidth 9 - 1) ∧
      value (wordDigits 9) (wordWidth 9) = wordNumber 9 ∧
      (∀ i : Fin 37, wordDigits 9 i ≤ 9) := by
  decide +kernel

private theorem word_data_10 :
    0 < wordWidth 10 ∧ wordWidth 10 ≤ 37 ∧
      0 < wordDigits 10 (wordWidth 10 - 1) ∧
      value (wordDigits 10) (wordWidth 10) = wordNumber 10 ∧
      (∀ i : Fin 37, wordDigits 10 i ≤ 9) := by
  decide +kernel

private theorem word_data_11 :
    0 < wordWidth 11 ∧ wordWidth 11 ≤ 37 ∧
      0 < wordDigits 11 (wordWidth 11 - 1) ∧
      value (wordDigits 11) (wordWidth 11) = wordNumber 11 ∧
      (∀ i : Fin 37, wordDigits 11 i ≤ 9) := by
  decide +kernel

private theorem column_data_0 :
    nextWidth (wordRow 0) (wordWidth 0) = wordWidth (0 + 1) ∧
      (∀ i : Fin 37, i.val < wordWidth (0 + 1) →
        nextColumns (wordRow 0) (wordWidth 0) i = wordRow (0 + 1) i) := by
  decide +kernel

private theorem step_data_0 :
    step (wordNumber 0) = wordNumber (0 + 1) := by
  decide +kernel

private theorem column_data_1 :
    nextWidth (wordRow 1) (wordWidth 1) = wordWidth (1 + 1) ∧
      (∀ i : Fin 37, i.val < wordWidth (1 + 1) →
        nextColumns (wordRow 1) (wordWidth 1) i = wordRow (1 + 1) i) := by
  decide +kernel

private theorem step_data_1 :
    step (wordNumber 1) = wordNumber (1 + 1) := by
  decide +kernel

private theorem column_data_2 :
    nextWidth (wordRow 2) (wordWidth 2) = wordWidth (2 + 1) ∧
      (∀ i : Fin 37, i.val < wordWidth (2 + 1) →
        nextColumns (wordRow 2) (wordWidth 2) i = wordRow (2 + 1) i) := by
  decide +kernel

private theorem step_data_2 :
    step (wordNumber 2) = wordNumber (2 + 1) := by
  decide +kernel

private theorem column_data_3 :
    nextWidth (wordRow 3) (wordWidth 3) = wordWidth (3 + 1) ∧
      (∀ i : Fin 37, i.val < wordWidth (3 + 1) →
        nextColumns (wordRow 3) (wordWidth 3) i = wordRow (3 + 1) i) := by
  decide +kernel

private theorem step_data_3 :
    step (wordNumber 3) = wordNumber (3 + 1) := by
  decide +kernel

private theorem column_data_4 :
    nextWidth (wordRow 4) (wordWidth 4) = wordWidth (4 + 1) ∧
      (∀ i : Fin 37, i.val < wordWidth (4 + 1) →
        nextColumns (wordRow 4) (wordWidth 4) i = wordRow (4 + 1) i) := by
  decide +kernel

private theorem step_data_4 :
    step (wordNumber 4) = wordNumber (4 + 1) := by
  decide +kernel

private theorem column_data_5 :
    nextWidth (wordRow 5) (wordWidth 5) = wordWidth (5 + 1) ∧
      (∀ i : Fin 37, i.val < wordWidth (5 + 1) →
        nextColumns (wordRow 5) (wordWidth 5) i = wordRow (5 + 1) i) := by
  decide +kernel

private theorem step_data_5 :
    step (wordNumber 5) = wordNumber (5 + 1) := by
  decide +kernel

private theorem column_data_6 :
    nextWidth (wordRow 6) (wordWidth 6) = wordWidth (6 + 1) ∧
      (∀ i : Fin 37, i.val < wordWidth (6 + 1) →
        nextColumns (wordRow 6) (wordWidth 6) i = wordRow (6 + 1) i) := by
  decide +kernel

private theorem step_data_6 :
    step (wordNumber 6) = wordNumber (6 + 1) := by
  decide +kernel

private theorem column_data_7 :
    nextWidth (wordRow 7) (wordWidth 7) = wordWidth (7 + 1) ∧
      (∀ i : Fin 37, i.val < wordWidth (7 + 1) →
        nextColumns (wordRow 7) (wordWidth 7) i = wordRow (7 + 1) i) := by
  decide +kernel

private theorem step_data_7 :
    step (wordNumber 7) = wordNumber (7 + 1) := by
  decide +kernel

private theorem column_data_8 :
    nextWidth (wordRow 8) (wordWidth 8) = wordWidth (8 + 1) ∧
      (∀ i : Fin 37, i.val < wordWidth (8 + 1) →
        nextColumns (wordRow 8) (wordWidth 8) i = wordRow (8 + 1) i) := by
  decide +kernel

private theorem step_data_8 :
    step (wordNumber 8) = wordNumber (8 + 1) := by
  decide +kernel

private theorem column_data_9 :
    nextWidth (wordRow 9) (wordWidth 9) = wordWidth (9 + 1) ∧
      (∀ i : Fin 37, i.val < wordWidth (9 + 1) →
        nextColumns (wordRow 9) (wordWidth 9) i = wordRow (9 + 1) i) := by
  decide +kernel

private theorem step_data_9 :
    step (wordNumber 9) = wordNumber (9 + 1) := by
  decide +kernel

private theorem column_data_10 :
    nextWidth (wordRow 10) (wordWidth 10) = wordWidth (10 + 1) ∧
      (∀ i : Fin 37, i.val < wordWidth (10 + 1) →
        nextColumns (wordRow 10) (wordWidth 10) i = wordRow (10 + 1) i) := by
  decide +kernel

private theorem step_data_10 :
    step (wordNumber 10) = wordNumber (10 + 1) := by
  decide +kernel

private theorem nonpalindrome_0 : ¬ Palindrome (wordNumber 0) := by
  decide +kernel

private theorem nonpalindrome_1 : ¬ Palindrome (wordNumber 1) := by
  decide +kernel

private theorem nonpalindrome_2 : ¬ Palindrome (wordNumber 2) := by
  decide +kernel

private theorem nonpalindrome_3 : ¬ Palindrome (wordNumber 3) := by
  decide +kernel

private theorem nonpalindrome_4 : ¬ Palindrome (wordNumber 4) := by
  decide +kernel

private theorem nonpalindrome_5 : ¬ Palindrome (wordNumber 5) := by
  decide +kernel

private theorem nonpalindrome_6 : ¬ Palindrome (wordNumber 6) := by
  decide +kernel

private theorem nonpalindrome_7 : ¬ Palindrome (wordNumber 7) := by
  decide +kernel

private theorem nonpalindrome_8 : ¬ Palindrome (wordNumber 8) := by
  decide +kernel

private theorem nonpalindrome_9 : ¬ Palindrome (wordNumber 9) := by
  decide +kernel

private theorem nonpalindrome_10 : ¬ Palindrome (wordNumber 10) := by
  decide +kernel

private theorem residue_data_0 :
    wordNumber 0 % 11 = 0 ∧
      wordNumber 0 % 9 = (196 * 2 ^ (102 + 0)) % 9 := by
  decide +kernel

private theorem residue_data_1 :
    wordNumber 1 % 11 = 0 ∧
      wordNumber 1 % 9 = (196 * 2 ^ (102 + 1)) % 9 := by
  decide +kernel

private theorem residue_data_2 :
    wordNumber 2 % 11 = 0 ∧
      wordNumber 2 % 9 = (196 * 2 ^ (102 + 2)) % 9 := by
  decide +kernel

private theorem residue_data_3 :
    wordNumber 3 % 11 = 0 ∧
      wordNumber 3 % 9 = (196 * 2 ^ (102 + 3)) % 9 := by
  decide +kernel

private theorem residue_data_4 :
    wordNumber 4 % 11 = 0 ∧
      wordNumber 4 % 9 = (196 * 2 ^ (102 + 4)) % 9 := by
  decide +kernel

private theorem residue_data_5 :
    wordNumber 5 % 11 = 0 ∧
      wordNumber 5 % 9 = (196 * 2 ^ (102 + 5)) % 9 := by
  decide +kernel

private theorem residue_data_6 :
    wordNumber 6 % 11 = 0 ∧
      wordNumber 6 % 9 = (196 * 2 ^ (102 + 6)) % 9 := by
  decide +kernel

private theorem residue_data_7 :
    wordNumber 7 % 11 = 0 ∧
      wordNumber 7 % 9 = (196 * 2 ^ (102 + 7)) % 9 := by
  decide +kernel

private theorem residue_data_8 :
    wordNumber 8 % 11 = 0 ∧
      wordNumber 8 % 9 = (196 * 2 ^ (102 + 8)) % 9 := by
  decide +kernel

private theorem residue_data_9 :
    wordNumber 9 % 11 = 0 ∧
      wordNumber 9 % 9 = (196 * 2 ^ (102 + 9)) % 9 := by
  decide +kernel

private theorem residue_data_10 :
    wordNumber 10 % 11 = 0 ∧
      wordNumber 10 % 9 = (196 * 2 ^ (102 + 10)) % 9 := by
  decide +kernel

private theorem residue_data_11 :
    wordNumber 11 % 11 = 0 ∧
      wordNumber 11 % 9 = (196 * 2 ^ (102 + 11)) % 9 := by
  decide +kernel


private theorem word_data (t : Nat) (ht : t < 12) :
    0 < wordWidth t ∧ wordWidth t ≤ 37 ∧
      0 < wordDigits t (wordWidth t - 1) ∧
      value (wordDigits t) (wordWidth t) = wordNumber t ∧
      (∀ i : Fin 37, wordDigits t i ≤ 9) := by
  have hc : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact word_data_0
  · exact word_data_1
  · exact word_data_2
  · exact word_data_3
  · exact word_data_4
  · exact word_data_5
  · exact word_data_6
  · exact word_data_7
  · exact word_data_8
  · exact word_data_9
  · exact word_data_10
  · exact word_data_11

private theorem column_data (t : Nat) (ht : t < 11) :
    nextWidth (wordRow t) (wordWidth t) = wordWidth (t + 1) ∧
      (∀ i : Fin 37, i.val < wordWidth (t + 1) →
        nextColumns (wordRow t) (wordWidth t) i = wordRow (t + 1) i) := by
  have hc : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact column_data_0
  · exact column_data_1
  · exact column_data_2
  · exact column_data_3
  · exact column_data_4
  · exact column_data_5
  · exact column_data_6
  · exact column_data_7
  · exact column_data_8
  · exact column_data_9
  · exact column_data_10

theorem word_canonical (t : Nat) (ht : t < 12) :
    Canonical (wordNumber t) (wordDigits t) (wordWidth t) := by
  have h := word_data t ht
  refine ⟨h.1, ?_, h.2.2.1, h.2.2.2.1⟩
  intro i hi
  exact h.2.2.2.2 ⟨i, Nat.lt_of_lt_of_le hi h.2.1⟩

theorem word_admissible (t : Nat) (ht : t < 12) :
    Admissible (wordWidth t) (wordRow t) := by
  exact NormalizationBridge.canonical_admissible
    (wordNumber t) (wordDigits t) (wordWidth t) (word_canonical t ht)

theorem word_step (t : Nat) (ht : t < 11) :
    step (wordNumber t) = wordNumber (t + 1) := by
  have hc : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact step_data_0
  · exact step_data_1
  · exact step_data_2
  · exact step_data_3
  · exact step_data_4
  · exact step_data_5
  · exact step_data_6
  · exact step_data_7
  · exact step_data_8
  · exact step_data_9
  · exact step_data_10

theorem word_next_width (t : Nat) (ht : t < 11) :
    nextWidth (wordRow t) (wordWidth t) = wordWidth (t + 1) :=
  (column_data t ht).1

theorem word_columns (t : Nat) (ht : t < 11) (i : Nat)
    (hi : i < wordWidth (t + 1)) :
    nextColumns (wordRow t) (wordWidth t) i = wordRow (t + 1) i := by
  have hwidth := (word_data (t + 1) (by omega)).2.1
  exact (column_data t ht).2 ⟨i, Nat.lt_of_lt_of_le hi hwidth⟩ hi

theorem word_orbit (t : Nat) (ht : t ≤ 11) :
    orbit (wordNumber 0) t = wordNumber t := by
  revert ht
  induction t with
  | zero =>
      intro _
      rfl
  | succ t ih =>
      intro ht
      change step (orbit (wordNumber 0) t) = wordNumber (t + 1)
      rw [ih (by omega)]
      exact word_step t (by omega)

private theorem word_nonpalindrome (t : Nat) (ht : t < 11) :
    ¬ Palindrome (wordNumber t) := by
  have hc : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact nonpalindrome_0
  · exact nonpalindrome_1
  · exact nonpalindrome_2
  · exact nonpalindrome_3
  · exact nonpalindrome_4
  · exact nonpalindrome_5
  · exact nonpalindrome_6
  · exact nonpalindrome_7
  · exact nonpalindrome_8
  · exact nonpalindrome_9
  · exact nonpalindrome_10

theorem word_first_palindrome :
    Palindrome (orbit (wordNumber 0) 11) ∧
      (∀ t, t < 11 → ¬ Palindrome (orbit (wordNumber 0) t)) := by
  constructor
  · rw [word_orbit 11 (by decide)]
    decide +kernel
  · intro t ht
    rw [word_orbit t (by omega)]
    exact word_nonpalindrome t ht

private theorem orbit_mod9_formula (n k : Nat) :
    orbit n k % 9 = (n * 2 ^ k) % 9 := by
  induction k with
  | zero => simp only [orbit, Nat.pow_zero, Nat.mul_one]
  | succ k ih =>
      change step (orbit n k) % 9 = (n * 2 ^ (k + 1)) % 9
      rw [step_mod9]
      calc
        (2 * orbit n k) % 9 =
            ((2 % 9) * (orbit n k % 9)) % 9 := Nat.mul_mod _ _ _
        _ = ((2 % 9) * ((n * 2 ^ k) % 9)) % 9 := by rw [ih]
        _ = (2 * (n * 2 ^ k)) % 9 := (Nat.mul_mod _ _ _).symm
        _ = (n * 2 ^ (k + 1)) % 9 := by
          rw [Nat.pow_succ]
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

private theorem residue_data (t : Nat) (ht : t < 12) :
    wordNumber t % 11 = 0 ∧
      wordNumber t % 9 = (196 * 2 ^ (102 + t)) % 9 := by
  have hc : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact residue_data_0
  · exact residue_data_1
  · exact residue_data_2
  · exact residue_data_3
  · exact residue_data_4
  · exact residue_data_5
  · exact residue_data_6
  · exact residue_data_7
  · exact residue_data_8
  · exact residue_data_9
  · exact residue_data_10
  · exact residue_data_11

theorem word_clock_residues (t : Nat) (ht : t < 12) :
    wordNumber t % 11 = orbit 196 (102 + t) % 11 ∧
      wordNumber t % 9 = orbit 196 (102 + t) % 9 := by
  have h := residue_data t ht
  have hz := AstraModular.orbit_mod11_eq_zero_of_six_le
    196 (102 + t) (by decide) (by omega)
  constructor
  · exact h.1.trans hz.symm
  · rw [orbit_mod9_formula]
    exact h.2

theorem word_age_clock :
    110 ≤ (112 : Nat) ∧ 112 + 2 ≤ 4 * wordWidth 1 ∧
      2 * wordWidth 1 + 2 ≤ 112 ∧ 28 ≤ wordWidth 1 ∧
      112 - 10 = 102 ∧ 112 - 9 = 103 ∧ 112 + 1 = 113 := by
  decide +kernel

/-- The older K33 control is incompatible with the accepted late-orbit
mod11 invariant. This does not assert any actual membership of K34. -/
theorem rejected_k33_not_late_orbit (t : Nat) (ht : 110 ≤ t) :
    orbit 196 (t - 10) ≠ 352952030258243000352952030258243 := by
  intro he
  have h := AstraModular.orbit_mod11_eq_zero_of_six_le
    196 (t - 10) (by decide) (by omega)
  rw [he] at h
  have hn : 352952030258243000352952030258243 % 11 = 7 := by decide +kernel
  omega

#print axioms wordNumber
#print axioms wordWidth
#print axioms wordDigits
#print axioms wordRow
#print axioms word_canonical
#print axioms word_admissible
#print axioms word_step
#print axioms word_next_width
#print axioms word_columns
#print axioms word_orbit
#print axioms word_first_palindrome
#print axioms word_clock_residues
#print axioms word_age_clock
#print axioms rejected_k33_not_late_orbit

end Direct196Nongrowth.KFourUnitFourK34Physical
