import P196.Foundations.LychrelDigitSums

/-!
Counterexamples to extending the complete-B five-row centre exclusion
using only the same five prefix rows, their growth flags, and binary output.
These are ordinary histories of explicitly different starting integers.
No membership in the orbit of196, or verdict about196, is asserted.
The oldest values and every displayed successor are divisible by11 and not by3.
-/
namespace Actual196FiveRowBinaryObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def numericDigits (n i : Nat) : Nat := n / 10 ^ i % 10

def sumWord (n L : Nat) : List Nat :=
  (List.range L).map (columnSum (numericDigits n) L)

def prefixThree (n L : Nat) : List Nat :=
  [columnSum (numericDigits n) L 0,
   columnSum (numericDigits n) L 1,
   columnSum (numericDigits n) L 2]

private theorem digits_bounded (n i : Nat) : numericDigits n i ≤ 9 := by
  have h := Nat.mod_lt (n / 10 ^ i) (by decide : 0 < 10)
  unfold numericDigits
  omega

private theorem canonical_from_values (n L : Nat)
    (hL : 0 < L) (hlead : 0 < numericDigits n (L-1))
    (hvalue : value (numericDigits n) L = n) :
    Canonical n (numericDigits n) L :=
  ⟨hL,fun i _ => digits_bounded n i,hlead,hvalue⟩

def even0 : Nat := 991418181818631690459972008000000000000000004080
def even1 : Nat := 1071818181818631690460772287954096136818181818279
def even2 : Nat := 10800000000004948595058595058595057504999999999980
def even3 : Nat := 19799999999945523654643654643654642445000000000781
def even4 : Nat := 38499999999999948300278300278300275000000000000572
def even5 : Nat := 66000000000000005500665500665500660000000000000055
def even6 : Nat := 121000000000000012101222101222101210000000000000121

/-- Exact ordinary arithmetic, followed by a palindrome. -/
theorem even_chain_and_palindrome :
    step even0 = even1 ∧
    step even1 = even2 ∧
    step even2 = even3 ∧
    step even3 = even4 ∧
    step even4 = even5 ∧
    step even5 = even6 ∧
    Palindrome even6 ∧ ¬ Palindrome even5 := by
  decide +kernel

/-- Six canonical rows share the required B-history prefixes.
All source widths are at least47. The final B word is nonfull. -/
theorem even_history_shape :
    Canonical even0 (numericDigits even0) 48 ∧
    Canonical even1 (numericDigits even1) 49 ∧
    Canonical even2 (numericDigits even2) 50 ∧
    Canonical even3 (numericDigits even3) 50 ∧
    Canonical even4 (numericDigits even4) 50 ∧
    Canonical even5 (numericDigits even5) 50 ∧
    DecimalDigits.carry (columnSum (numericDigits even0) 48) 48 = 1 ∧
    DecimalDigits.carry (columnSum (numericDigits even1) 49) 49 = 1 ∧
    DecimalDigits.carry (columnSum (numericDigits even2) 50) 50 = 0 ∧
    DecimalDigits.carry (columnSum (numericDigits even3) 50) 50 = 0 ∧
    DecimalDigits.carry (columnSum (numericDigits even4) 50) 50 = 0 ∧
    DecimalDigits.carry (columnSum (numericDigits even5) 50) 50 = 1 ∧
    prefixThree even0 48 = [9,17,1] ∧
    prefixThree even1 49 = [10,7,9] ∧
    prefixThree even2 50 = [1,8,17] ∧
    prefixThree even3 50 = [2,17,14] ∧
    prefixThree even4 50 = [5,15,9] ∧
    prefixThree even5 50 = [11,11,0] ∧
    (sumWord even4 50).take (14+4) =
      [5,15] ++ List.replicate 14 9 ++ [15,5] ∧
    (sumWord even5 50).take (14+4) =
      [11,11] ++ List.replicate 14 0 ++ [11,11] ∧
    (sumWord even5 50).all (fun q => decide (q=0 ∨ q=11)) = true ∧
    4 ≤ 14 ∧ 2*14+8 ≤ 50 ∧
    [even0,even1,even2,even3,even4,even5,even6].all
      (fun n => decide (n % 11 = 0 ∧ n % 3 ≠ 0)) = true := by
  refine ⟨canonical_from_values even0 48
    (by decide) (by decide +kernel) (by decide +kernel),
    canonical_from_values even1 49
    (by decide) (by decide +kernel) (by decide +kernel),
    canonical_from_values even2 50
    (by decide) (by decide +kernel) (by decide +kernel),
    canonical_from_values even3 50
    (by decide) (by decide +kernel) (by decide +kernel),
    canonical_from_values even4 50
    (by decide) (by decide +kernel) (by decide +kernel),
    canonical_from_values even5 50
    (by decide) (by decide +kernel) (by decide +kernel), ?_⟩
  decide +kernel

/-- The same explicit ordinary orbit reaches a palindrome in six steps. -/
theorem even_sixth_palindrome : Palindrome (orbit even0 6) := by
  decide +kernel

def odd0 : Nat := 9918181818181818181818181818181818186308000000000000000000000000000000000000080
def odd1 : Nat := 10718181818181818181818181818181818186316036818181818181818181818181818181818279
def odd2 : Nat := 108000000000000000000000000000000000049377404999999999999999999999999999999999980
def odd3 : Nat := 197999999999999999999999999999999999454151345000000000000000000000000000000000781
def odd4 : Nat := 384999999999999999999999999999999999997302800000000000000000000000000000000000572
def odd5 : Nat := 660000000000000000000000000000000000005506600000000000000000000000000000000000055
def odd6 : Nat := 1210000000000000000000000000000000000012112100000000000000000000000000000000000121

/-- Exact ordinary arithmetic, followed by a palindrome. -/
theorem odd_chain_and_palindrome :
    step odd0 = odd1 ∧
    step odd1 = odd2 ∧
    step odd2 = odd3 ∧
    step odd3 = odd4 ∧
    step odd4 = odd5 ∧
    step odd5 = odd6 ∧
    Palindrome odd6 ∧ ¬ Palindrome odd5 := by
  decide +kernel

/-- Six canonical rows share the required B-history prefixes.
All source widths are at least47. The final B word is nonfull. -/
theorem odd_history_shape :
    Canonical odd0 (numericDigits odd0) 79 ∧
    Canonical odd1 (numericDigits odd1) 80 ∧
    Canonical odd2 (numericDigits odd2) 81 ∧
    Canonical odd3 (numericDigits odd3) 81 ∧
    Canonical odd4 (numericDigits odd4) 81 ∧
    Canonical odd5 (numericDigits odd5) 81 ∧
    DecimalDigits.carry (columnSum (numericDigits odd0) 79) 79 = 1 ∧
    DecimalDigits.carry (columnSum (numericDigits odd1) 80) 80 = 1 ∧
    DecimalDigits.carry (columnSum (numericDigits odd2) 81) 81 = 0 ∧
    DecimalDigits.carry (columnSum (numericDigits odd3) 81) 81 = 0 ∧
    DecimalDigits.carry (columnSum (numericDigits odd4) 81) 81 = 0 ∧
    DecimalDigits.carry (columnSum (numericDigits odd5) 81) 81 = 1 ∧
    prefixThree odd0 79 = [9,17,1] ∧
    prefixThree odd1 80 = [10,7,9] ∧
    prefixThree odd2 81 = [1,8,17] ∧
    prefixThree odd3 81 = [2,17,14] ∧
    prefixThree odd4 81 = [5,15,9] ∧
    prefixThree odd5 81 = [11,11,0] ∧
    (sumWord odd4 81).take (36+4) =
      [5,15] ++ List.replicate 36 9 ++ [15,5] ∧
    (sumWord odd5 81).take (36+4) =
      [11,11] ++ List.replicate 36 0 ++ [11,11] ∧
    (sumWord odd5 81).all (fun q => decide (q=0 ∨ q=11)) = true ∧
    4 ≤ 36 ∧ 2*36+8 ≤ 81 ∧
    [odd0,odd1,odd2,odd3,odd4,odd5,odd6].all
      (fun n => decide (n % 11 = 0 ∧ n % 3 ≠ 0)) = true := by
  refine ⟨canonical_from_values odd0 79
    (by decide) (by decide +kernel) (by decide +kernel),
    canonical_from_values odd1 80
    (by decide) (by decide +kernel) (by decide +kernel),
    canonical_from_values odd2 81
    (by decide) (by decide +kernel) (by decide +kernel),
    canonical_from_values odd3 81
    (by decide) (by decide +kernel) (by decide +kernel),
    canonical_from_values odd4 81
    (by decide) (by decide +kernel) (by decide +kernel),
    canonical_from_values odd5 81
    (by decide) (by decide +kernel) (by decide +kernel), ?_⟩
  decide +kernel

/-- The same explicit ordinary orbit reaches a palindrome in six steps. -/
theorem odd_sixth_palindrome : Palindrome (orbit odd0 6) := by
  decide +kernel

#print axioms even_chain_and_palindrome
#print axioms even_history_shape
#print axioms even_sixth_palindrome
#print axioms odd_chain_and_palindrome
#print axioms odd_history_shape
#print axioms odd_sixth_palindrome

end Actual196FiveRowBinaryObstruction
