import Lean
import P196.Direct196Overflow.BActualFourEighteenFiveHighBlock
import P196.Direct196Overflow.EighthBoundaryTrace
import P196.Direct196Overflow.ActualPrefixFromTwo

/-!
SOURCE_ONLY_UNCOMPILED.
The complete saved raw depth-three subtree for [14,2,8,9,8,18,1]
has thirteen oldest candidates. Twelve supplied physical traces are empty.
The remaining oldest head [1,15,5] is absent from the unchanged invariant.
All three actual predecessor rows and full maps are retained. Original
numeric width bounds and in-width symmetry discharge every caller guard.
No inverse enumeration, orbit scan or invariant regeneration is performed.
-/
namespace Direct196Overflow.BFourteenTwoEightNineCap
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection SevenColumn.Certificate
open Agent124.CodeCert Agent124.Forward
open Direct196Overflow.BSavedSevenPathEighthObstructions
open Direct196Overflow.EighthBoundaryTrace
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

macro "reuseThirdPrevious[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BActualFourEighteenFiveHighBlock
  let space := `Direct196Overflow.BActualFourEighteenFiveHighBlock
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

def oldestCandidates : List (List Nat) :=
  [[1,15,5,5,18,6,7],
    [12,7,4,7,9,4,9],
    [12,7,4,7,18,4,9],
    [12,7,4,16,18,4,9],
    [12,7,13,7,9,4,9],
    [12,7,13,7,18,4,9],
    [12,7,13,16,18,4,9],
    [12,16,4,7,9,4,9],
    [12,16,4,7,18,4,9],
    [12,16,4,16,18,4,9],
    [12,16,13,7,9,4,9],
    [12,16,13,7,18,4,9],
    [12,16,13,16,18,4,9]]

set_option maxHeartbeats 0 in
theorem cached_raw_rows :
    (∀ w : List Nat, w ∈ fastPrefixPredecessors [14,2,8,9,8,18,1] →
      w ∈ [[7,1,4,4,14,8,10]]) ∧
    (∀ w : List Nat, w ∈ fastPrefixPredecessors [7,1,4,4,14,8,10] →
      w ∈ [[3,10,11,11,16,13,14]]) ∧
    (∀ w : List Nat, w ∈ fastPrefixPredecessors [3,10,11,11,16,13,14] →
      w ∈ oldestCandidates) := by
  have firstChecked :
      (fastPrefixPredecessors [14,2,8,9,8,18,1]).all
        (fun w => decide (w ∈ [[7,1,4,4,14,8,10]])) = true := by
    decide +kernel
  have secondChecked :
      (fastPrefixPredecessors [7,1,4,4,14,8,10]).all
        (fun w => decide (w ∈ [[3,10,11,11,16,13,14]])) = true := by
    decide +kernel
  have thirdChecked :
      (fastPrefixPredecessors [3,10,11,11,16,13,14]).all
        (fun w => decide (w ∈ oldestCandidates)) = true := by
    decide +kernel
  refine ⟨?_, ?_, ?_⟩
  · intro w member
    exact of_decide_eq_true ((List.all_eq_true.mp firstChecked) w member)
  · intro w member
    exact of_decide_eq_true ((List.all_eq_true.mp secondChecked) w member)
  · intro w member
    exact of_decide_eq_true ((List.all_eq_true.mp thirdChecked) w member)

set_option maxHeartbeats 0 in
private theorem all_oldest_checked :
    oldestCandidates.all (fun w =>
      decide (w.take 3 = [1,15,5] ∨
        propagate [w, [3,10,11,11,16,13,14], [7,1,4,4,14,8,10],
          [14,2,8,9,8,18,1]] (List.range 19) = [])) = true := by
  decide +kernel

theorem oldest_candidate_alternative
    (w : List Nat) (member : w ∈ oldestCandidates) :
    w.take 3 = [1,15,5] ∨
      propagate [w, [3,10,11,11,16,13,14], [7,1,4,4,14,8,10],
        [14,2,8,9,8,18,1]] (List.range 19) = [] := by
  exact of_decide_eq_true ((List.all_eq_true.mp all_oldest_checked) w member)

set_option maxHeartbeats 0 in
private theorem oldest_prefix_lookup_false :
    (lookupC Agent124.FwdW3.fset (wordCode [1,15,5])).isSome = false := by
  decide +kernel

private theorem room_of_head (n : Nat) (q : Nat → Nat)
    (three : 3 ≤ n) (ad : Admissible n q)
    (head : wordPrefix q 7 = [14,2,8,9,8,18,1]) : 11 ≤ n := by
  have h0 := congrArg (fun w : List Nat => w.getD 0 0) head
  change q 0 = 14 at h0
  have h1 := congrArg (fun w : List Nat => w.getD 1 0) head
  change q 1 = 2 at h1
  have h2 := congrArg (fun w : List Nat => w.getD 2 0) head
  change q 2 = 8 at h2
  have h3 := congrArg (fun w : List Nat => w.getD 3 0) head
  change q 3 = 9 at h3
  have h4 := congrArg (fun w : List Nat => w.getD 4 0) head
  change q 4 = 8 at h4
  have h5 := congrArg (fun w : List Nat => w.getD 5 0) head
  change q 5 = 18 at h5
  have h6 := congrArg (fun w : List Nat => w.getD 6 0) head
  change q 6 = 1 at h6
  by_cases room : 11 ≤ n
  · exact room
  have casesN : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨
      n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
  rcases casesN with case3 | case4 | case5 | case6 | case7 | case8 | case9 | case10
  · subst n
    have symmetric := ad.2.2.2.1 0 (by decide)
    change q 0 = q 2 at symmetric
    omega
  · subst n
    have symmetric := ad.2.2.2.1 0 (by decide)
    change q 0 = q 3 at symmetric
    omega
  · subst n
    have symmetric := ad.2.2.2.1 0 (by decide)
    change q 0 = q 4 at symmetric
    omega
  · subst n
    have symmetric := ad.2.2.2.1 0 (by decide)
    change q 0 = q 5 at symmetric
    omega
  · subst n
    have symmetric := ad.2.2.2.1 0 (by decide)
    change q 0 = q 6 at symmetric
    omega
  · subst n
    have symmetric := ad.2.2.2.1 1 (by decide)
    change q 1 = q 6 at symmetric
    omega
  · subst n
    have symmetric := ad.2.2.2.1 2 (by decide)
    change q 2 = q 6 at symmetric
    omega
  · subst n
    have symmetric := ad.2.2.2.1 3 (by decide)
    change q 3 = q 6 at symmetric
    omega

theorem actual_fourteen_two_eight_nine_impossible
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7 = [14,2,8,9,8,18,1]) : False := by
  obtain ⟨e, W, canE, lower, upper⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  obtain ⟨sameWidth, _⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique can canE
  have three : 3 ≤ n := by omega
  have adD := canonical_admissible _ _ _ can
  have room : 11 ≤ n := room_of_head n (columnSum d n) three adD head
  have clock : 15 ≤ t := by omega
  obtain ⟨a, nA, canA, widthA, sevenA, adA, memberA, stepA⟩ :=
    reuseThirdPrevious[previous_with_fast_head] t n d [14,2,8,9,8,18,1]
      (by omega) (by omega) can head
  have headA : wordPrefix (columnSum a nA) 7 = [7,1,4,4,14,8,10] :=
    List.mem_singleton.mp (cached_raw_rows.1 _ memberA)
  obtain ⟨b, nB, canB, widthB, sevenB, adB, memberB, stepB⟩ :=
    reuseThirdPrevious[previous_with_fast_head] (t-1) nA a [7,1,4,4,14,8,10]
      (by omega) (by omega) canA headA
  have headB : wordPrefix (columnSum b nB) 7 = [3,10,11,11,16,13,14] :=
    List.mem_singleton.mp (cached_raw_rows.2.1 _ memberB)
  obtain ⟨c, nC, canC, widthC, sevenC, adC, memberC, stepC⟩ :=
    reuseThirdPrevious[previous_with_fast_head] ((t-1)-1) nB b [3,10,11,11,16,13,14]
      (by omega) (by omega) canB headB
  have memberOldest : wordPrefix (columnSum c nC) 7 ∈ oldestCandidates :=
    cached_raw_rows.2.2 _ memberC
  rcases oldest_candidate_alternative _ memberOldest with forbidden | empty
  · have headThree : wordPrefix (columnSum c nC) 3 = [1,15,5] := by
      have takeThree : wordPrefix (columnSum c nC) 3 =
          (wordPrefix (columnSum c nC) 7).take 3 := by
        rw [wordPrefix_eq_range_map, wordPrefix_eq_range_map]
        rfl
      exact takeThree.trans forbidden
    have actualMember :=
      (Direct196Overflow.ActualPrefixFromTwo.actual_prefix_mem_from_two
        (((t-1)-1)-1) nC c canC (by omega)).2
    change (lookupC Agent124.FwdW3.fset
      (wordCode (wordPrefix (columnSum c nC) 3))).isSome = true at actualMember
    rw [headThree, oldest_prefix_lookup_false] at actualMember
    exact Bool.false_ne_true actualMember
  · have emptyActual :
        propagate [wordPrefix (columnSum c nC) 7,
          wordPrefix (columnSum b nB) 7, wordPrefix (columnSum a nA) 7,
          wordPrefix (columnSum d n) 7] (List.range 19) = [] := by
      simpa only [headB, headA, head] using empty
    exact three_step_empty_impossible nC nB nA n
      (columnSum c nC) (columnSum b nB) (columnSum a nA) (columnSum d n)
      (by omega) adC stepC.1 stepC.2
      (by omega) adB stepB.1 stepB.2
      (by omega) adA stepA.1 stepA.2
      (adD.2.2.1 7 (by omega)) emptyActual

#print axioms oldestCandidates
#print axioms cached_raw_rows
#print axioms oldest_candidate_alternative
#print axioms actual_fourteen_two_eight_nine_impossible
end Direct196Overflow.BFourteenTwoEightNineCap
