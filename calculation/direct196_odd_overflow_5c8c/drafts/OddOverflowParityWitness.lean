import P196.Agent2OverflowFibers.Agent2OverflowActual
import P196.Foundations.LychrelDigitSums

/-!
A concrete odd-width overflowing source with odd paired coefficients.
Every word below is the complete word, and every ordinary representation
uses the same orbit starting at 807392608. This is a counterexample to a
proposed parity obstruction, not a membership claim for the orbit of 196.
The separate grammar companion uses the existing ZeroGapBSecond edges.
-/
namespace Direct196Overflow.OddOverflowParityWitness

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open Lychrel196
open P196.Agent2.OverflowFibers (ActualOverflowFiber carryAt)

def source : List Nat := [16,0,13,5,18,5,13,0,16]
def middle : List Nat := [4,9,14,14,9,4]
def target : List Nat := [7,7,4,9,14,14,9,4,7,7]
def nineWord : List Nat := [14,14,9,9,9,9,9,9,14,14]
def zeroElevenWord : List Nat := [11,0,11,0,0,0,0,0,11,0,11]
def initialNumber : Nat := 807392608

/-- The quotient digits of the single ordinary orbit used throughout. -/
def rowDigits (t i : Nat) : Nat :=
  orbit initialNumber t / 10 ^ i % 10

private theorem row_digits_bounded (t i : Nat) : rowDigits t i ≤ 9 := by
  unfold rowDigits
  omega

theorem source_canonical :
    P196.Agent2.OverflowFibers.Canonical source := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, ?_⟩
  · intro x hx
    simp only [source, List.mem_cons, List.not_mem_nil, or_false] at hx
    omega
  · intro _
    decide +kernel

theorem source_carry_and_centre :
    source.length = 9 ∧ source.length % 2 = 1 ∧
    carryAt source 0 source.length = 1 ∧
    source[source.length / 2]! = 18 := by
  decide +kernel

/-- Literal Agent8 normalization and reflection, including the full target. -/
theorem word_trajectory :
    Agent8.orbit source 1 = target ∧
    Agent8.orbit source 2 = nineWord ∧
    Agent8.orbit source 4 = zeroElevenWord := by
  decide +kernel

theorem actual_overflow_fiber :
    ActualOverflowFiber 9 target source := by
  exact ⟨source_carry_and_centre.1, source_canonical,
    source_carry_and_centre.2.2.1, word_trajectory.1⟩

theorem target_middle_shape :
    target = 7 :: 7 :: (middle ++ [7,7]) ∧
    middle.reverse = middle ∧ middle.length = 6 := by
  decide +kernel

theorem target_no_overflow_to_nine :
    carryAt target 0 target.length = 0 ∧
    Agent8.stepWord target = nineWord := by
  decide +kernel

theorem source_odd_entries :
    source[2]! = 13 ∧ source[3]! = 5 ∧
    source[2]! % 2 = 1 ∧ source[3]! % 2 = 1 := by
  decide +kernel

theorem source_not_all_even : ¬ (∀ a ∈ source, a % 2 = 0) := by
  intro h
  have he := h 13 (by decide +kernel)
  have hn : (13 : Nat) % 2 ≠ 0 := by decide +kernel
  exact hn he

/-- Complete canonical source representation and its actual overflow carry. -/
theorem source_realization :
    DecimalDigits.Canonical initialNumber (rowDigits 0) 9 ∧
    (∀ i, i < 9 →
      DecimalDigits.columnSum (rowDigits 0) 9 i = source.getD i 0) ∧
    DecimalDigits.carry (DecimalDigits.columnSum (rowDigits 0) 9) 9 = 1 := by
  refine ⟨?_, ?_, by decide +kernel⟩
  · exact ⟨by decide +kernel, fun i _ => row_digits_bounded 0 i,
      by decide +kernel, by decide +kernel⟩
  · have hc : ∀ i : Fin 9,
        DecimalDigits.columnSum (rowDigits 0) 9 i.val =
          source.getD i.val 0 := by
      decide +kernel
    intro i hi
    exact hc ⟨i,hi⟩

theorem target_realization :
    DecimalDigits.Canonical (orbit initialNumber 1) (rowDigits 1) 10 ∧
    (∀ i, i < 10 →
      DecimalDigits.columnSum (rowDigits 1) 10 i = target.getD i 0) ∧
    DecimalDigits.carry (DecimalDigits.columnSum (rowDigits 1) 10) 10 = 0 := by
  refine ⟨?_, ?_, by decide +kernel⟩
  · exact ⟨by decide +kernel, fun i _ => row_digits_bounded 1 i,
      by decide +kernel, by decide +kernel⟩
  · have hc : ∀ i : Fin 10,
        DecimalDigits.columnSum (rowDigits 1) 10 i.val =
          target.getD i.val 0 := by
      decide +kernel
    intro i hi
    exact hc ⟨i,hi⟩

/-- The time-two word has exactly six central nines and four outer fourteens. -/
theorem nine_word_realization :
    DecimalDigits.Canonical (orbit initialNumber 2) (rowDigits 2) 10 ∧
    (∀ i, i < 10 →
      DecimalDigits.columnSum (rowDigits 2) 10 i = nineWord.getD i 0) := by
  constructor
  · exact ⟨by decide +kernel, fun i _ => row_digits_bounded 2 i,
      by decide +kernel, by decide +kernel⟩
  · have hc : ∀ i : Fin 10,
        DecimalDigits.columnSum (rowDigits 2) 10 i.val =
          nineWord.getD i.val 0 := by
      decide +kernel
    intro i hi
    exact hc ⟨i,hi⟩

theorem zero_eleven_word_realization :
    DecimalDigits.Canonical (orbit initialNumber 4) (rowDigits 4) 11 ∧
    (∀ i, i < 11 →
      DecimalDigits.columnSum (rowDigits 4) 11 i = zeroElevenWord.getD i 0) := by
  constructor
  · exact ⟨by decide +kernel, fun i _ => row_digits_bounded 4 i,
      by decide +kernel, by decide +kernel⟩
  · have hc : ∀ i : Fin 11,
        DecimalDigits.columnSum (rowDigits 4) 11 i.val =
          zeroElevenWord.getD i.val 0 := by
      decide +kernel
    intro i hi
    exact hc ⟨i,hi⟩

theorem ordinary_trajectory :
    orbit initialNumber 0 = 807392608 ∧
    orbit initialNumber 1 = 1613686316 ∧
    orbit initialNumber 2 = 7750549477 ∧
    orbit initialNumber 3 = 15500000054 ∧
    orbit initialNumber 4 = 60500000605 ∧
    orbit initialNumber 5 = 111100001111 := by
  decide +kernel

theorem residue_phase :
    initialNumber % 99 = 88 ∧ 11 ∣ initialNumber := by
  decide +kernel

/-- The whole five-source prefix is nonpalindromic; its next state is a palindrome. -/
theorem first_palindrome_at_five :
    (∀ t, t < 5 → ¬ Palindrome (orbit initialNumber t)) ∧
    Palindrome (orbit initialNumber 5) := by
  constructor
  · exact noPalindromeFor_sound 5 initialNumber (by decide +kernel)
  · decide +kernel

#print axioms source_canonical
#print axioms source_carry_and_centre
#print axioms word_trajectory
#print axioms actual_overflow_fiber
#print axioms target_middle_shape
#print axioms target_no_overflow_to_nine
#print axioms source_odd_entries
#print axioms source_not_all_even
#print axioms source_realization
#print axioms target_realization
#print axioms nine_word_realization
#print axioms zero_eleven_word_realization
#print axioms ordinary_trajectory
#print axioms residue_phase
#print axioms first_palindrome_at_five

end Direct196Overflow.OddOverflowParityWitness
