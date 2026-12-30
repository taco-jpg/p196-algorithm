import P196.Direct196Nongrowth.KFourUnitFourReflectedEscapeWordCore
open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.KFourUnitFourReflectedEscapeWordCore
set_option autoImplicit false
set_option Elab.async false

example (t : Nat) : wordWidth t =
    (match t with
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
    | _ => 0) := rfl

example (t i : Nat) : wordDigits t i =
    (match t with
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
    | _ => 0) := rfl

example (t : Nat) : wordNumber t =
    (match t with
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
    | _ => 0) := rfl

example (t i : Nat) : wordColumns t i =
    columnSum (wordDigits t) (wordWidth t) i := rfl

example (t : Nat) : wordMode t =
    (match t with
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
    | _ => 0) := rfl

example (t : Nat) (ht : t < 12) :
    Canonical (wordNumber t) (wordDigits t) (wordWidth t) :=
  Direct196Nongrowth.KFourUnitFourReflectedEscapeWordCore.word_canonical t ht

example (t : Nat) (ht : t < 12) :
    Admissible (wordWidth t) (wordColumns t) :=
  Direct196Nongrowth.KFourUnitFourReflectedEscapeWordCore.word_admissible t ht

example (t : Nat) (ht : t < 11) :
    step (wordNumber t) = wordNumber (t + 1) :=
  Direct196Nongrowth.KFourUnitFourReflectedEscapeWordCore.word_step t ht

example (t i : Nat) (ht : t < 11) (hi : i < wordWidth (t + 1)) :
    nextColumns (wordColumns t) (wordWidth t) i = wordColumns (t + 1) i :=
  Direct196Nongrowth.KFourUnitFourReflectedEscapeWordCore.word_map t i ht hi

example (t : Nat) (ht : t < 11) :
    carry (wordColumns t) (wordWidth t) = wordMode t :=
  Direct196Nongrowth.KFourUnitFourReflectedEscapeWordCore.word_modes t ht

example (t : Nat) (ht : t < 11) :
    ¬ Palindrome (wordNumber t) :=
  Direct196Nongrowth.KFourUnitFourReflectedEscapeWordCore.word_nonpalindrome t ht

example : Palindrome (wordNumber 11) :=
  Direct196Nongrowth.KFourUnitFourReflectedEscapeWordCore.word_terminal_palindrome

example (t : Nat) (ht : t ≤ 11) : orbit (wordNumber 0) t = wordNumber t :=
  Direct196Nongrowth.KFourUnitFourReflectedEscapeWordCore.word_orbit t ht

example :
    (∀ t, t < 11 → ¬ Palindrome (orbit (wordNumber 0) t)) ∧
      Palindrome (orbit (wordNumber 0) 11) :=
  Direct196Nongrowth.KFourUnitFourReflectedEscapeWordCore.word_first_palindrome

example (i : Nat) (hi : i < 51) : wordColumns 10 i ≤ 9 :=
  Direct196Nongrowth.KFourUnitFourReflectedEscapeWordCore.word_final_low i hi

example (t : Nat) (ht : t < 12) :
    wordNumber t % 9 = (196 * 2 ^ (101 + t)) % 9 ∧
    wordNumber t % 11 = 0 ∧
    (101 + t) + 11 ≤ 4 * wordWidth t ∧
    2 * wordWidth t ≤ (101 + t) + 7 :=
  Direct196Nongrowth.KFourUnitFourReflectedEscapeWordCore.word_phase t ht

example :
    wordColumns 1 2 = 0 ∧ wordColumns 1 12 = 9 ∧
    wordColumns 1 11 = 1 ∧ wordColumns 0 13 = 15 ∧
    wordColumns 4 12 = 4 ∧ wordColumns 4 16 = 9 ∧
    wordColumns 4 17 = 14 ∧ wordColumns 4 18 = 13 ∧
    carry (wordColumns 4) (49 - 18) = 1 ∧
    wordColumns 7 17 = 0 ∧ wordColumns 7 18 = 9 ∧
    wordColumns 7 19 = 17 :=
  Direct196Nongrowth.KFourUnitFourReflectedEscapeWordCore.word_high_and_escape

#print axioms Direct196Nongrowth.KFourUnitFourReflectedEscapeWordCore.wordWidth
#print axioms Direct196Nongrowth.KFourUnitFourReflectedEscapeWordCore.wordDigits
#print axioms Direct196Nongrowth.KFourUnitFourReflectedEscapeWordCore.wordNumber
#print axioms Direct196Nongrowth.KFourUnitFourReflectedEscapeWordCore.wordColumns
#print axioms Direct196Nongrowth.KFourUnitFourReflectedEscapeWordCore.wordMode
#print axioms Direct196Nongrowth.KFourUnitFourReflectedEscapeWordCore.word_canonical
#print axioms Direct196Nongrowth.KFourUnitFourReflectedEscapeWordCore.word_admissible
#print axioms Direct196Nongrowth.KFourUnitFourReflectedEscapeWordCore.word_step
#print axioms Direct196Nongrowth.KFourUnitFourReflectedEscapeWordCore.word_map
#print axioms Direct196Nongrowth.KFourUnitFourReflectedEscapeWordCore.word_modes
#print axioms Direct196Nongrowth.KFourUnitFourReflectedEscapeWordCore.word_nonpalindrome
#print axioms Direct196Nongrowth.KFourUnitFourReflectedEscapeWordCore.word_terminal_palindrome
#print axioms Direct196Nongrowth.KFourUnitFourReflectedEscapeWordCore.word_orbit
#print axioms Direct196Nongrowth.KFourUnitFourReflectedEscapeWordCore.word_first_palindrome
#print axioms Direct196Nongrowth.KFourUnitFourReflectedEscapeWordCore.word_final_low
#print axioms Direct196Nongrowth.KFourUnitFourReflectedEscapeWordCore.word_phase
#print axioms Direct196Nongrowth.KFourUnitFourReflectedEscapeWordCore.word_high_and_escape
