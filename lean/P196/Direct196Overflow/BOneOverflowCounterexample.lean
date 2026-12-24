import P196.Direct196Overflow.BFourthActual
import P196.Agent2OverflowFibers.Agent2OverflowActual
import P196.Foundations.LychrelDigitSums
import P196.Direct196Overflow.ZeroGapBFull

/-!
The already saved width47 one-overflow control, formalized without a new
search. One positive ordinary integer realizes the exact complete words,
the old source guard, residue88, and a first palindrome at time5.
It does not assert actual196 occurrence or a preceding second overflow.
-/
namespace Direct196Overflow.BOneOverflowCounterexample

set_option autoImplicit false
set_option Elab.async false

open Lychrel196
open P196.Agent2.OverflowFibers (ActualOverflowFiber carryAt)
open ZeroGapBSecond (State)
open ZeroGapBFull (Edge)

def source : List Nat := [10,7,9,9,9,9,9,9,9,14,9,9,4,7,4,9,9,14,11,14,9,9,4,16,4,9,9,14,11,14,9,9,4,7,4,9,9,14,9,9,9,9,9,9,9,7,10]
def intermediate : List Nat := [1,8,17,9,9,9,9,9,9,4,4,9,14,11,11,14,9,4,7,7,4,9,14,11,11,14,9,4,7,7,4,9,14,11,11,14,9,4,4,9,9,9,9,9,9,17,8,1]
def target : List Nat := [2,17,14,9,9,9,9,9,9,9,9,9,9,4,4,9,9,9,14,14,9,9,9,4,4,9,9,9,14,14,9,9,9,4,4,9,9,9,9,9,9,9,9,9,9,14,17,2]
def middle : List Nat := [14,9,9,9,9,9,9,9,9,9,9,4,4,9,9,9,14,14,9,9,9,4,4,9,9,9,14,14,9,9,9,4,4,9,9,9,9,9,9,9,9,9,9,14]
def initialNumber : Nat := 54555555575524255767552824475744232447444444435
def digits (i : Nat) : Nat := initialNumber / 10 ^ i % 10
def imageDigits (t i : Nat) : Nat := orbit initialNumber t / 10 ^ i % 10

theorem source_canonical :
    P196.Agent2.OverflowFibers.Canonical source := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, ?_⟩
  · intro a ha
    simp only [source, List.mem_cons, List.not_mem_nil, or_false] at ha
    omega
  · intro _
    decide +kernel

theorem coherent_word_chain :
    ActualOverflowFiber 47 intermediate source ∧
    carryAt intermediate 0 intermediate.length = 0 ∧
    Agent8.stepWord intermediate = target := by
  refine ⟨?_,by decide +kernel,by decide +kernel⟩
  exact ⟨by decide +kernel,source_canonical,
    by decide +kernel,by decide +kernel⟩

theorem complete_B_contract :
    target = 2 :: 17 :: (middle ++ [17,2]) ∧
    middle.length = 44 ∧ middle.reverse = middle ∧
    carryAt target 0 target.length = 0 ∧
    Agent8.stepWord target = ZeroGapB.source 44 ∧
    Agent8.stepWord (ZeroGapB.source 44) = ZeroGapB.target 44 11 := by
  decide +kernel

theorem middle_run :
    RegularInverse.Run Edge State.s11 middle State.s11 := by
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
  refine ⟨State.s00, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s01, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s01, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s01, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s01, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s11, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s10, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s10, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s10, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s10, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s00, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s01, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s01, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s01, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s01, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s11, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s10, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s10, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s10, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s10, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
  refine ⟨State.s00, by simp [Edge,ZeroGapBSecond.edges], ?_⟩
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
  exact ⟨State.s11, by simp [Edge,ZeroGapBSecond.edges], rfl⟩

/-- The same ordinary source lies in the previously accepted guard. -/
theorem residue_and_guard :
    initialNumber % 99 = 88 ∧ 11 ∣ initialNumber ∧
    source.take 3 = [10,7,9] ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset (source.take 3) := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  change (Agent124.CodeCert.lookupC Agent124.FwdW3.fset
    (SevenColumn.Certificate.wordCode (source.take 3))).isSome = true
  rw [show source.take 3 = [10,7,9] by decide +kernel,
    BFourthActual.source_prefix_lookup]
  rfl

theorem ordinary_realization :
    0 < initialNumber ∧ DecimalDigits.Canonical initialNumber digits 47 ∧
    (∀ i, i < 47 → DecimalDigits.columnSum digits 47 i = source.getD i 0) ∧
    DecimalDigits.carry (DecimalDigits.columnSum digits 47) 47 = 1 := by
  refine ⟨by decide +kernel,?_,?_,by decide +kernel⟩
  · refine ⟨by decide +kernel,?_,by decide +kernel,by decide +kernel⟩
    intro i _
    unfold digits
    omega
  · have hc : ∀ i : Fin 47,
        DecimalDigits.columnSum digits 47 i.val = source.getD i.val 0 := by
      decide +kernel
    intro i hi
    exact hc ⟨i,hi⟩

/-- Both complete output rows are also tied directly to the SAME integer
orbit; this does not infer complete realization from a prefix witness. -/
theorem ordinary_output_rows :
    DecimalDigits.Canonical (orbit initialNumber 1) (imageDigits 1) 48 ∧
    DecimalDigits.Canonical (orbit initialNumber 2) (imageDigits 2) 48 ∧
    (∀ i, i < 48 →
      DecimalDigits.columnSum (imageDigits 1) 48 i = intermediate.getD i 0 ∧
      DecimalDigits.columnSum (imageDigits 2) 48 i = target.getD i 0) := by
  refine ⟨?_,?_,?_⟩
  · refine ⟨by decide +kernel,?_,by decide +kernel,by decide +kernel⟩
    intro i _
    unfold imageDigits
    omega
  · refine ⟨by decide +kernel,?_,by decide +kernel,by decide +kernel⟩
    intro i _
    unfold imageDigits
    omega
  · have hc : ∀ i : Fin 48,
        DecimalDigits.columnSum (imageDigits 1) 48 i.val =
          intermediate.getD i.val 0 ∧
        DecimalDigits.columnSum (imageDigits 2) 48 i.val =
          target.getD i.val 0 := by
      decide +kernel
    intro i hi
    exact hc ⟨i,hi⟩

theorem ordinary_trajectory :
    orbit initialNumber 0 = 54555555575524255767552824475744232447444444435 ∧
    orbit initialNumber 1 = 108000000049947500524995650052499475004999999980 ∧
    orbit initialNumber 2 = 197999999450522494775052249477505224945000000781 ∧
    orbit initialNumber 3 = 384999999999945000549994500054999450000000000572 ∧
    orbit initialNumber 4 = 660000000000000000000000000000000000000000000055 ∧
    orbit initialNumber 5 = 1210000000000000000000000000000000000000000000121 := by
  decide +kernel

theorem first_palindrome_at_five :
    (∀ t, t < 5 → ¬ Palindrome (orbit initialNumber t)) ∧
    Palindrome (orbit initialNumber 5) := by
  constructor
  · exact noPalindromeFor_sound 5 initialNumber (by decide +kernel)
  · decide +kernel

/-- One overflowing predecessor, the old guard, complete B grammar, width47
and the actual residue phase do not alone exclude the first palindrome. -/
theorem guarded_complete_B_counterexample :
    ∃ n : Nat, ∃ d : Nat → Nat, ∃ q w v : List Nat,
      0 < n ∧ DecimalDigits.Canonical n d 47 ∧
      (∀ i, i < 47 → DecimalDigits.columnSum d 47 i = q.getD i 0) ∧
      n % 99 = 88 ∧ 11 ∣ n ∧
      ActualOverflowFiber 47 w q ∧
      carryAt w 0 w.length = 0 ∧
      Agent8.stepWord w = 2 :: 17 :: (v ++ [17,2]) ∧
      v.length = 44 ∧ v.reverse = v ∧
      RegularInverse.Run Edge State.s11 v State.s11 ∧
      Agent124.Forward.Mem Agent124.FwdW3.fset (q.take 3) ∧
      (∀ t, t < 5 → ¬ Palindrome (orbit n t)) ∧
      Palindrome (orbit n 5) := by
  refine ⟨initialNumber,digits,source,intermediate,middle,
    ordinary_realization.1,ordinary_realization.2.1,
    ordinary_realization.2.2.1,residue_and_guard.1,residue_and_guard.2.1,
    coherent_word_chain.1,coherent_word_chain.2.1,?_,
    complete_B_contract.2.1,complete_B_contract.2.2.1,middle_run,
    residue_and_guard.2.2.2,first_palindrome_at_five.1,
    first_palindrome_at_five.2⟩
  exact coherent_word_chain.2.2.trans complete_B_contract.1

#print axioms source_canonical
#print axioms coherent_word_chain
#print axioms complete_B_contract
#print axioms middle_run
#print axioms residue_and_guard
#print axioms ordinary_realization
#print axioms ordinary_output_rows
#print axioms ordinary_trajectory
#print axioms first_palindrome_at_five
#print axioms guarded_complete_B_counterexample

end Direct196Overflow.BOneOverflowCounterexample
