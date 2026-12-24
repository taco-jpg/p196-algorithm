import P196.Direct196Overflow.AOddSourcePrefix
import P196.Direct196Overflow.ZeroGapANine

/-!
A width61 ordinary counterexample that survives the existing three-column
forward guard. It has the complete symmetric A-nine predecessor contract,
residue88 modulo99 and odd source coefficients. The single ordinary orbit
is displayed through its first palindrome at time5. No actual196 membership
is asserted. The source width exceeds47; no actual late clock is inferred.
-/
namespace Direct196Overflow.AOddGuardedCounterexample

set_option autoImplicit false
set_option Elab.async false

open Lychrel196
open P196.Agent2.OverflowFibers (ActualOverflowFiber carryAt)
open Direct196Overflow.ZeroGapBSecond (State)
open Direct196Overflow.ZeroGapBFull (Edge)

def source : List Nat :=
  [16,9,13,5,4,5,4,5,4,5,4,5,4,5,4,5,4,5,4,5,4,5,4,5,4,5,4,5,4,5,18,5,4,5,4,5,4,5,4,5,4,5,4,5,4,5,4,5,4,5,4,5,4,5,4,5,4,5,13,9,16]

def middle : List Nat :=
  [4,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,14,14,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,4]

def target : List Nat :=
  [7,7,4,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,14,14,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,4,7,7]

def initialNumber : Nat := 8573232323232323232323232323239222222222222222222222222222648

def digits (i : Nat) : Nat := initialNumber / 10 ^ i % 10

theorem source_canonical :
    P196.Agent2.OverflowFibers.Canonical source := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, ?_⟩
  · intro a ha
    simp only [source, List.mem_cons, List.not_mem_nil, or_false] at ha
    omega
  · intro _
    decide +kernel

theorem actual_overflow_fiber :
    ActualOverflowFiber 61 target source := by
  exact ⟨by decide +kernel, source_canonical,
    by decide +kernel, by decide +kernel⟩

theorem source_odd_and_centre :
    source.length = 61 ∧ source.length % 2 = 1 ∧
    source[source.length / 2]! = 18 ∧
    source[2]! = 13 ∧ source[2]! % 2 = 1 := by
  decide +kernel

theorem source_not_all_even : ¬ (∀ a ∈ source, a % 2 = 0) := by
  intro h
  have he := h 13 (by decide +kernel)
  have hn : (13 : Nat) % 2 ≠ 0 := by decide +kernel
  exact hn he

/-- Complete target shape, actual next carry0 and the named A word at m57. -/
theorem complete_target_contract :
    target = 7 :: 7 :: (middle ++ [7,7]) ∧
    middle.length = 58 ∧ middle.reverse = middle ∧
    carryAt target 0 target.length = 0 ∧
    Agent8.stepWord target = ZeroGapAFull.nineFourteen 57 := by
  decide +kernel

theorem middle_run :
    RegularInverse.Run Edge State.s00 middle State.s00 := by
  refine ⟨State.s01, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s01, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s01, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s01, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s01, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s01, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s01, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s01, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s01, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s01, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s01, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s01, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s01, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s01, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s01, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s01, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s01, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s01, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s01, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s01, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s01, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s01, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s01, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s01, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s01, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s01, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s01, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s01, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s11, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s10, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s10, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s10, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s10, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s10, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s10, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s10, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s10, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s10, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s10, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s10, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s10, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s10, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s10, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s10, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s10, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s10, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s10, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s10, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s10, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s10, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s10, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s10, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s10, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s10, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s10, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s10, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s10, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  exact ⟨State.s00, by simp [Edge,ZeroGapBSecond.edges], rfl⟩

/-- Reuse the local prefix theorem's lookup; the4194-key data is unchanged. -/
theorem guarded_prefix :
    source.take 3 = [16,9,13] ∧
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode (source.take 3)) = some 0 ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset (source.take 3) := by
  have hp : source.take 3 = [16,9,13] := by decide +kernel
  refine ⟨hp, ?_, ?_⟩
  · rw [hp]
    exact AOddSourcePrefix.surviving_16913_lookup
  · change (Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode (source.take 3))).isSome = true
    rw [hp, AOddSourcePrefix.surviving_16913_lookup]
    rfl

/-- One positive ordinary integer realizes every source column and its carry. -/
theorem ordinary_realization :
    0 < initialNumber ∧ DecimalDigits.Canonical initialNumber digits 61 ∧
    (∀ i, i < 61 → DecimalDigits.columnSum digits 61 i = source.getD i 0) ∧
    DecimalDigits.carry (DecimalDigits.columnSum digits 61) 61 = 1 := by
  refine ⟨by decide +kernel, ?_, ?_, by decide +kernel⟩
  · refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
    intro i _
    unfold digits
    omega
  · have hc : ∀ i : Fin 61,
        DecimalDigits.columnSum digits 61 i.val = source.getD i.val 0 := by
      decide +kernel
    intro i hi
    exact hc ⟨i,hi⟩

theorem residue_phase :
    initialNumber % 99 = 88 ∧ 11 ∣ initialNumber := by
  decide +kernel

theorem ordinary_trajectory :
    orbit initialNumber 0 = 8573232323232323232323232323239222222222222222222222222222648 ∧
    orbit initialNumber 1 = 17035454545454545454545454545468545454545454545454545454546406 ∧
    orbit initialNumber 2 = 77500000000000000000000000000054999999999999999999999999999477 ∧
    orbit initialNumber 3 = 155000000000000000000000000000000000000000000000000000000000054 ∧
    orbit initialNumber 4 = 605000000000000000000000000000000000000000000000000000000000605 ∧
    orbit initialNumber 5 = 1111000000000000000000000000000000000000000000000000000000001111 := by
  decide +kernel

theorem first_palindrome_at_five :
    (∀ t, t < 5 → ¬ Palindrome (orbit initialNumber t)) ∧
    Palindrome (orbit initialNumber 5) := by
  constructor
  · exact noPalindromeFor_sound 5 initialNumber (by decide +kernel)
  · decide +kernel

/-- All retained physical, complete-word, grammar, residue and prefix-guard
conditions hold for the SAME width61 ordinary source with an odd column. -/
theorem guarded_complete_A_counterexample :
    ∃ n : Nat, ∃ d : Nat → Nat, ∃ q v : List Nat,
      0 < n ∧ DecimalDigits.Canonical n d 61 ∧
      (∀ i, i < 61 → DecimalDigits.columnSum d 61 i = q.getD i 0) ∧
      n % 99 = 88 ∧ 11 ∣ n ∧
      ActualOverflowFiber 61 (7 :: 7 :: (v ++ [7,7])) q ∧
      v.length = 58 ∧ v.reverse = v ∧
      RegularInverse.Run Edge State.s00 v State.s00 ∧
      Agent124.Forward.Mem Agent124.FwdW3.fset (q.take 3) ∧
      ¬ (∀ a ∈ q, a % 2 = 0) ∧
      Agent8.stepWord (7 :: 7 :: (v ++ [7,7])) = ZeroGapAFull.nineFourteen 57 ∧
      (∀ t, t < 5 → ¬ Palindrome (orbit n t)) ∧
      Palindrome (orbit n 5) := by
  refine ⟨initialNumber, digits, source, middle,
    ordinary_realization.1, ordinary_realization.2.1, ordinary_realization.2.2.1,
    residue_phase.1, residue_phase.2, ?_,
    complete_target_contract.2.1, complete_target_contract.2.2.1,
    middle_run, guarded_prefix.2.2, source_not_all_even, ?_,
    first_palindrome_at_five.1, first_palindrome_at_five.2⟩
  · rw [← complete_target_contract.1]
    exact actual_overflow_fiber
  · rw [← complete_target_contract.1]
    exact complete_target_contract.2.2.2.2

#print axioms source_canonical
#print axioms actual_overflow_fiber
#print axioms source_odd_and_centre
#print axioms source_not_all_even
#print axioms complete_target_contract
#print axioms middle_run
#print axioms guarded_prefix
#print axioms ordinary_realization
#print axioms residue_phase
#print axioms ordinary_trajectory
#print axioms first_palindrome_at_five
#print axioms guarded_complete_A_counterexample

end Direct196Overflow.AOddGuardedCounterexample
