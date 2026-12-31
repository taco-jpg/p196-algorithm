import Lean
import P196.Direct196Overflow.BActualFourEighteenFiveHighBlock
import P196.Direct196Overflow.ActualPrefixFromTwo
import P196.Direct196Overflow.EighthBoundaryTrace

/-!
SOURCE_ONLY_UNCOMPILED.
All eleven cached depth-three raw predecessor paths for one terminal head:
eight recorded empty physical traces and three oldest-prefix exclusions.
The original clock-two invariant is used only on the SAME oldest actual row.
No outside-width support, arbitrary inverse realization or new inverse scan.
-/
namespace Direct196Overflow.BFourteenElevenEightNineCap
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Agent124.CodeCert Agent124.Forward
open Direct196Overflow.EighthBoundaryTrace
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

macro "reuseFourthPrevious[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BActualFourEighteenFiveHighBlock
  let space := `Direct196Overflow.BActualFourEighteenFiveHighBlock
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

def recordedBlocks : List (List (List Nat)) :=
  [[1,16,7,15,15,5,7],[3,12,16,11,11,11,14],[7,5,14,4,4,4,10],[14,11,8,9,8,9,1]] ::
  [[12,18,7,4,7,4,9],[3,12,16,11,11,11,14],[7,5,14,4,4,4,10],[14,11,8,9,8,9,1]] ::
  [[12,18,7,4,16,4,9],[3,12,16,11,11,11,14],[7,5,14,4,4,4,10],[14,11,8,9,8,9,1]] ::
  [[12,18,7,13,7,4,9],[3,12,16,11,11,11,14],[7,5,14,4,4,4,10],[14,11,8,9,8,9,1]] ::
  [[12,18,7,13,16,4,9],[3,12,16,11,11,11,14],[7,5,14,4,4,4,10],[14,11,8,9,8,9,1]] ::
  [[12,18,16,4,7,4,9],[3,12,16,11,11,11,14],[7,5,14,4,4,4,10],[14,11,8,9,8,9,1]] ::
  [[12,18,16,4,16,4,9],[3,12,16,11,11,11,14],[7,5,14,4,4,4,10],[14,11,8,9,8,9,1]] ::
  [[12,18,16,13,7,4,9],[3,12,16,11,11,11,14],[7,5,14,4,4,4,10],[14,11,8,9,8,9,1]] ::
  [[12,18,16,13,16,4,9],[3,12,16,11,11,11,14],[7,5,14,4,4,4,10],[14,11,8,9,8,9,1]] ::
  [[1,16,7,17,0,2,7],[3,12,16,14,1,4,15],[7,5,14,9,3,9,10],[14,11,8,9,8,9,1]] ::
  [[1,16,7,17,0,3,12],[3,12,16,14,1,7,5],[7,5,14,9,3,14,10],[14,11,8,9,8,9,1]] :: []

set_option maxHeartbeats 0 in
private theorem all_raw_paths_checked :
    (fastPrefixPredecessors [14,11,8,9,8,9,1]).all (fun a =>
      (fastPrefixPredecessors a).all (fun b =>
        (fastPrefixPredecessors b).all (fun c =>
          decide ([c,b,a,[14,11,8,9,8,9,1]] ∈ recordedBlocks)))) = true := by
  decide +kernel

theorem cached_tree_coverage
    (a b c : List Nat)
    (ha : a ∈ fastPrefixPredecessors [14,11,8,9,8,9,1])
    (hb : b ∈ fastPrefixPredecessors a)
    (hc : c ∈ fastPrefixPredecessors b) :
    [c,b,a,[14,11,8,9,8,9,1]] ∈ recordedBlocks := by
  have checkA := (List.all_eq_true.mp all_raw_paths_checked) a ha
  have checkB := (List.all_eq_true.mp checkA) b hb
  exact of_decide_eq_true ((List.all_eq_true.mp checkB) c hc)

set_option maxHeartbeats 0 in
private theorem all_recorded_cases :
    recordedBlocks.all (fun heads =>
      decide ((heads.getD 0 []).take 3 = [1,16,7] ∨
        propagate heads (List.range 19) = [])) = true := by
  decide +kernel

theorem recorded_case
    (a b c : List Nat)
    (member : [c,b,a,[14,11,8,9,8,9,1]] ∈ recordedBlocks) :
    c.take 3 = [1,16,7] ∨
      propagate [c,b,a,[14,11,8,9,8,9,1]] (List.range 19) = [] := by
  exact of_decide_eq_true ((List.all_eq_true.mp all_recorded_cases)
    [c,b,a,[14,11,8,9,8,9,1]] member)

set_option maxHeartbeats 0 in
theorem forbidden_oldest_prefix :
    ¬ Mem Agent124.FwdW3.fset [1,16,7] := by
  show ¬ (lookupC Agent124.FwdW3.fset (SevenColumn.Certificate.wordCode [1,16,7])).isSome = true
  decide +kernel

private theorem room_from_head (n : Nat) (q : Nat → Nat)
    (three : 3 ≤ n) (ad : Admissible n q)
    (head : wordPrefix q 7 = [14,11,8,9,8,9,1]) : 11 ≤ n := by
  have h0 := congrArg (fun w : List Nat => w.getD 0 0) head
  change q 0 = 14 at h0
  have h1 := congrArg (fun w : List Nat => w.getD 1 0) head
  change q 1 = 11 at h1
  have h2 := congrArg (fun w : List Nat => w.getD 2 0) head
  change q 2 = 8 at h2
  have h3 := congrArg (fun w : List Nat => w.getD 3 0) head
  change q 3 = 9 at h3
  have h4 := congrArg (fun w : List Nat => w.getD 4 0) head
  change q 4 = 8 at h4
  have h5 := congrArg (fun w : List Nat => w.getD 5 0) head
  change q 5 = 9 at h5
  have h6 := congrArg (fun w : List Nat => w.getD 6 0) head
  change q 6 = 1 at h6
  by_cases room : 11 ≤ n
  · exact room
  have casesN : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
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

theorem actual_fourteen_eleven_eight_nine_impossible
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7 = [14,11,8,9,8,9,1]) : False := by
  obtain ⟨e,W,canE,lower,upper⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  obtain ⟨sameWidth,_⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique can canE
  have adD := canonical_admissible _ _ _ can
  have room : 11 ≤ n := room_from_head n (columnSum d n) (by omega) adD head
  have clock : 15 ≤ t := by omega
  obtain ⟨a,nA,canA,widthA,sevenA,adA,memberA,stepA⟩ :=
    reuseFourthPrevious[previous_with_fast_head] t n d [14,11,8,9,8,9,1]
      (by omega) (by omega) can head
  obtain ⟨b,nB,canB,widthB,sevenB,adB,memberB,stepB⟩ :=
    reuseFourthPrevious[previous_with_fast_head] (t-1) nA a
      (wordPrefix (columnSum a nA) 7) (by omega) (by omega) canA rfl
  obtain ⟨c,nC,canC,widthC,sevenC,adC,memberC,stepC⟩ :=
    reuseFourthPrevious[previous_with_fast_head] ((t-1)-1) nB b
      (wordPrefix (columnSum b nB) 7) (by omega) (by omega) canB rfl
  have coverage := cached_tree_coverage
    (wordPrefix (columnSum a nA) 7) (wordPrefix (columnSum b nB) 7)
    (wordPrefix (columnSum c nC) 7) memberA memberB memberC
  rcases recorded_case _ _ _ coverage with rejected | empty
  · have earlyMember :=
      (Direct196Overflow.ActualPrefixFromTwo.actual_prefix_mem_from_two
        (((t-1)-1)-1) nC c canC (by omega)).2
    have oldest : wordPrefix (columnSum c nC) 3 = [1,16,7] := by
      change (wordPrefix (columnSum c nC) 7).take 3 = [1,16,7]
      exact rejected
    rw [oldest] at earlyMember
    exact forbidden_oldest_prefix earlyMember
  · have emptyActual :
        propagate [wordPrefix (columnSum c nC) 7,wordPrefix (columnSum b nB) 7,
          wordPrefix (columnSum a nA) 7,wordPrefix (columnSum d n) 7]
          (List.range 19) = [] := by
      rw [head]
      exact empty
    exact three_step_empty_impossible nC nB nA n
      (columnSum c nC) (columnSum b nB) (columnSum a nA) (columnSum d n)
      (by omega) adC stepC.1 stepC.2
      (by omega) adB stepB.1 stepB.2
      (by omega) adA stepA.1 stepA.2
      (adD.2.2.1 7 (by omega)) emptyActual

#print axioms recordedBlocks
#print axioms cached_tree_coverage
#print axioms recorded_case
#print axioms forbidden_oldest_prefix
#print axioms actual_fourteen_eleven_eight_nine_impossible
end Direct196Overflow.BFourteenElevenEightNineCap
