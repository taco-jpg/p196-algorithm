import Lean
import P196.Direct196Overflow.BActualFourEighteenFiveHighBlock
import P196.Direct196Overflow.EighthBoundaryTrace

/-!
SOURCE_ONLY_UNCOMPILED.
Two complete cached depth-three predecessor subtrees, with8 and1 recorded
physical traces. Finite membership checks cover every raw predecessor.
The SAME canonical rows retain full maps. Existing numeric width bounds
and in-width symmetry discharge all clock/room premises. No outside-width
digit-function support assumption or invariant filter is used.
-/
namespace Direct196Overflow.BTwoCompleteEighthCaps
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Direct196Overflow.BSavedSevenPathEighthObstructions
open Direct196Overflow.EighthBoundaryTrace
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

macro "reuseEighthPrevious[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BActualFourEighteenFiveHighBlock
  let space := `Direct196Overflow.BActualFourEighteenFiveHighBlock
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

def firstCandidates : List (List Nat) :=
  [[12,18,18,18,6,1,8], [12,18,18,18,6,1,17], [12,18,18,18,6,10,8], [12,18,18,18,6,10,17], [12,18,18,18,15,1,8], [12,18,18,18,15,1,17], [12,18,18,18,15,10,8], [12,18,18,18,15,10,17]]

def forbiddenBlocks : List (List (List Nat)) :=
  firstCandidates.map (fun c =>
    [c, [3,12,18,18,15,7,9], [7,5,18,18,11,15,18], [14,11,17,18,4,12,17]]) ++
  [[[12,18,18,18,18,4,9], [3,12,18,18,18,13,14],
    [7,5,18,18,18,8,10], [14,11,17,18,17,18,1]]]

private theorem all_members_sound (a b : List (List Nat))
    (checked : a.all (fun w => decide (w ∈ b)) = true) :
    ∀ w, w ∈ a → w ∈ b := by
  intro w member
  exact of_decide_eq_true ((List.all_eq_true.mp checked) w member)

set_option maxHeartbeats 0 in
theorem cached_raw_rows :
    (∀ w : List Nat, w ∈ fastPrefixPredecessors [14,11,17,18,4,12,17] →
      w ∈ [[7,5,18,18,11,15,18]]) ∧
    (∀ w : List Nat, w ∈ fastPrefixPredecessors [7,5,18,18,11,15,18] →
      w ∈ [[3,12,18,18,15,7,9]]) ∧
    (∀ w : List Nat, w ∈ fastPrefixPredecessors [3,12,18,18,15,7,9] →
      w ∈ firstCandidates) ∧
    (∀ w : List Nat, w ∈ fastPrefixPredecessors [14,11,17,18,17,18,1] →
      w ∈ [[7,5,18,18,18,8,10]]) ∧
    (∀ w : List Nat, w ∈ fastPrefixPredecessors [7,5,18,18,18,8,10] →
      w ∈ [[3,12,18,18,18,13,14]]) ∧
    (∀ w : List Nat, w ∈ fastPrefixPredecessors [3,12,18,18,18,13,14] →
      w ∈ [[12,18,18,18,18,4,9]]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply all_members_sound
    decide +kernel

set_option maxHeartbeats 0 in
private theorem all_recorded_empty :
    forbiddenBlocks.all (fun heads =>
      decide (propagate heads (List.range 19) = [])) = true := by
  decide +kernel

theorem recorded_blocks_empty
    (heads : List (List Nat)) (member : heads ∈ forbiddenBlocks) :
    propagate heads (List.range 19) = [] := by
  exact of_decide_eq_true ((List.all_eq_true.mp all_recorded_empty) heads member)

private theorem room_first (n : Nat) (q : Nat → Nat)
    (three : 3 ≤ n) (ad : Admissible n q)
    (head : wordPrefix q 7 = [14,11,17,18,4,12,17]) : 11 ≤ n := by
  have h0 := congrArg (fun w : List Nat => w.getD 0 0) head
  change q 0 = 14 at h0
  have h1 := congrArg (fun w : List Nat => w.getD 1 0) head
  change q 1 = 11 at h1
  have h2 := congrArg (fun w : List Nat => w.getD 2 0) head
  change q 2 = 17 at h2
  have h3 := congrArg (fun w : List Nat => w.getD 3 0) head
  change q 3 = 18 at h3
  have h4 := congrArg (fun w : List Nat => w.getD 4 0) head
  change q 4 = 4 at h4
  have h5 := congrArg (fun w : List Nat => w.getD 5 0) head
  change q 5 = 12 at h5
  have h6 := congrArg (fun w : List Nat => w.getD 6 0) head
  change q 6 = 17 at h6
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
    have symmetric := ad.2.2.2.1 3 (by decide)
    change q 3 = q 5 at symmetric
    omega
  · subst n
    have symmetric := ad.2.2.2.1 3 (by decide)
    change q 3 = q 6 at symmetric
    omega

private theorem room_second (n : Nat) (q : Nat → Nat)
    (three : 3 ≤ n) (ad : Admissible n q)
    (head : wordPrefix q 7 = [14,11,17,18,17,18,1]) : 11 ≤ n := by
  have h0 := congrArg (fun w : List Nat => w.getD 0 0) head
  change q 0 = 14 at h0
  have h1 := congrArg (fun w : List Nat => w.getD 1 0) head
  change q 1 = 11 at h1
  have h2 := congrArg (fun w : List Nat => w.getD 2 0) head
  change q 2 = 17 at h2
  have h3 := congrArg (fun w : List Nat => w.getD 3 0) head
  change q 3 = 18 at h3
  have h4 := congrArg (fun w : List Nat => w.getD 4 0) head
  change q 4 = 17 at h4
  have h5 := congrArg (fun w : List Nat => w.getD 5 0) head
  change q 5 = 18 at h5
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

private theorem actual_room_clock
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7 = [14,11,17,18,4,12,17] ∨
      wordPrefix (columnSum d n) 7 = [14,11,17,18,17,18,1]) :
    11 ≤ n ∧ 3 ≤ t := by
  obtain ⟨e, W, canE, lower, upper⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  obtain ⟨sameWidth, _⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique can canE
  have three : 3 ≤ n := by omega
  have ad := canonical_admissible _ _ _ can
  have room : 11 ≤ n := by
    rcases head with first | second
    · exact room_first n (columnSum d n) three ad first
    · exact room_second n (columnSum d n) three ad second
  exact ⟨room, by omega⟩

theorem actual_fourteen_eleven_seventeen_four_twelve_impossible
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7 = [14,11,17,18,4,12,17]) : False := by
  obtain ⟨room, clock⟩ := actual_room_clock t n d can (Or.inl head)
  obtain ⟨a, nA, canA, widthA, sevenA, adA, memberA, stepA⟩ :=
    reuseEighthPrevious[previous_with_fast_head] t n d [14,11,17,18,4,12,17]
      (by omega) (by omega) can head
  have headA : wordPrefix (columnSum a nA) 7 = [7,5,18,18,11,15,18] :=
    List.mem_singleton.mp (cached_raw_rows.1 _ memberA)
  obtain ⟨b, nB, canB, widthB, sevenB, adB, memberB, stepB⟩ :=
    reuseEighthPrevious[previous_with_fast_head] (t-1) nA a [7,5,18,18,11,15,18]
      (by omega) (by omega) canA headA
  have headB : wordPrefix (columnSum b nB) 7 = [3,12,18,18,15,7,9] :=
    List.mem_singleton.mp (cached_raw_rows.2.1 _ memberB)
  obtain ⟨c, nC, canC, widthC, sevenC, adC, memberC, stepC⟩ :=
    reuseEighthPrevious[previous_with_fast_head] ((t-1)-1) nB b [3,12,18,18,15,7,9]
      (by omega) (by omega) canB headB
  have block :
      [wordPrefix (columnSum c nC) 7, wordPrefix (columnSum b nB) 7,
        wordPrefix (columnSum a nA) 7, wordPrefix (columnSum d n) 7] ∈
        forbiddenBlocks := by
    rw [headB, headA, head]
    unfold forbiddenBlocks
    apply List.mem_append.mpr
    apply Or.inl
    exact List.mem_map.mpr
      ⟨wordPrefix (columnSum c nC) 7, cached_raw_rows.2.2.1 _ memberC, rfl⟩
  have adD := canonical_admissible _ _ _ can
  exact three_step_empty_impossible nC nB nA n
    (columnSum c nC) (columnSum b nB) (columnSum a nA) (columnSum d n)
    (by omega) adC stepC.1 stepC.2
    (by omega) adB stepB.1 stepB.2
    (by omega) adA stepA.1 stepA.2
    (adD.2.2.1 7 (by omega)) (recorded_blocks_empty _ block)

theorem actual_fourteen_eleven_seventeen_seventeen_eighteen_impossible
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7 = [14,11,17,18,17,18,1]) : False := by
  obtain ⟨room, clock⟩ := actual_room_clock t n d can (Or.inr head)
  obtain ⟨a, nA, canA, widthA, sevenA, adA, memberA, stepA⟩ :=
    reuseEighthPrevious[previous_with_fast_head] t n d [14,11,17,18,17,18,1]
      (by omega) (by omega) can head
  have headA : wordPrefix (columnSum a nA) 7 = [7,5,18,18,18,8,10] :=
    List.mem_singleton.mp (cached_raw_rows.2.2.2.1 _ memberA)
  obtain ⟨b, nB, canB, widthB, sevenB, adB, memberB, stepB⟩ :=
    reuseEighthPrevious[previous_with_fast_head] (t-1) nA a [7,5,18,18,18,8,10]
      (by omega) (by omega) canA headA
  have headB : wordPrefix (columnSum b nB) 7 = [3,12,18,18,18,13,14] :=
    List.mem_singleton.mp (cached_raw_rows.2.2.2.2.1 _ memberB)
  obtain ⟨c, nC, canC, widthC, sevenC, adC, memberC, stepC⟩ :=
    reuseEighthPrevious[previous_with_fast_head] ((t-1)-1) nB b [3,12,18,18,18,13,14]
      (by omega) (by omega) canB headB
  have block :
      [wordPrefix (columnSum c nC) 7, wordPrefix (columnSum b nB) 7,
        wordPrefix (columnSum a nA) 7, wordPrefix (columnSum d n) 7] ∈
        forbiddenBlocks := by
    rw [headB, headA, head]
    unfold forbiddenBlocks
    have headC : wordPrefix (columnSum c nC) 7 = [12,18,18,18,18,4,9] :=
      List.mem_singleton.mp (cached_raw_rows.2.2.2.2.2 _ memberC)
    rw [headC]
    exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
  have adD := canonical_admissible _ _ _ can
  exact three_step_empty_impossible nC nB nA n
    (columnSum c nC) (columnSum b nB) (columnSum a nA) (columnSum d n)
    (by omega) adC stepC.1 stepC.2
    (by omega) adB stepB.1 stepB.2
    (by omega) adA stepA.1 stepA.2
    (adD.2.2.1 7 (by omega)) (recorded_blocks_empty _ block)

#print axioms firstCandidates
#print axioms forbiddenBlocks
#print axioms cached_raw_rows
#print axioms recorded_blocks_empty
#print axioms actual_fourteen_eleven_seventeen_four_twelve_impossible
#print axioms actual_fourteen_eleven_seventeen_seventeen_eighteen_impossible
end Direct196Overflow.BTwoCompleteEighthCaps
