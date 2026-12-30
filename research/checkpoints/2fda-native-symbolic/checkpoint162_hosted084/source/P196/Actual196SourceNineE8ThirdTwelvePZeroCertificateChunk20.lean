import P196.Actual196SourceNineE8ThirdTwelvePZeroFramework

/-!
Bounded exact saved-graph certificate, chunk 20.
Each complete predecessor equality is an original saved row, with all ordered
outputs retained. Known leaves use only the six named public terminal guards.
The conjunction export exposes all local proof terms without adding row-by-row
public endpoints. No accepted proof or earlier chunk is recomputed here.
-/
namespace Actual196SourceNineE8ThirdTwelvePZeroCertificate

open SevenColumn
open Actual196SourceNineE8TwoThreeFifthCertificate
open Actual196SourceNineE8ThirdTwelvePZeroFramework

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem node0640 : PZeroAncestorDead [3,8,18,10,11,0,7] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0641 : PZeroAncestorDead [6,17,17,2,3,1,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,2,3,1,14] = [[3,8,18,10,11,0,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0640

private theorem node0642 : PZeroAncestorDead [13,15,15,5,6,3,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,5,6,3,8] = [[6,17,17,2,3,1,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0641

private theorem node0643 : PZeroAncestorDead [3,8,18,10,11,0,9] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0644 : PZeroAncestorDead [6,17,17,2,3,1,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,2,3,1,18] = [[3,8,18,10,11,0,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0643

private theorem node0645 : PZeroAncestorDead [13,15,15,5,6,3,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,5,6,3,17] = [[6,17,17,2,3,1,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0644

private theorem node0646 : PZeroAncestorDead [3,8,18,10,11,2,12] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0647 : PZeroAncestorDead [6,17,17,2,3,6,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,2,3,6,4] = [[3,8,18,10,11,2,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0646

private theorem node0648 : PZeroAncestorDead [13,15,15,5,6,12,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,5,6,12,8] = [[6,17,17,2,3,6,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0647

private theorem node0649 : PZeroAncestorDead [3,8,18,10,11,2,14] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0650 : PZeroAncestorDead [6,17,17,2,3,6,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,2,3,6,8] = [[3,8,18,10,11,2,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0649

private theorem node0651 : PZeroAncestorDead [13,15,15,5,6,12,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,5,6,12,17] = [[6,17,17,2,3,6,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0650

private theorem node0652 : PZeroAncestorDead [3,8,18,10,13,5,6] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0653 : PZeroAncestorDead [6,17,17,2,7,11,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,2,7,11,13] = [[3,8,18,10,13,5,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0652

private theorem node0654 : PZeroAncestorDead [13,15,15,5,15,3,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,5,15,3,8] = [[6,17,17,2,7,11,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0653

private theorem node0655 : PZeroAncestorDead [3,8,18,10,13,5,9] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0656 : PZeroAncestorDead [6,17,17,2,7,11,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,2,7,11,18] = [[3,8,18,10,13,5,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0655

private theorem node0657 : PZeroAncestorDead [13,15,15,5,15,3,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,5,15,3,17] = [[6,17,17,2,7,11,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0656

private theorem node0658 : PZeroAncestorDead [3,8,18,10,13,7,11] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0659 : PZeroAncestorDead [6,17,17,2,7,16,3] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,2,7,16,3] = [[3,8,18,10,13,7,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0658

private theorem node0660 : PZeroAncestorDead [13,15,15,5,15,12,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,5,15,12,8] = [[6,17,17,2,7,16,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0659

private theorem node0661 : PZeroAncestorDead [3,8,18,10,13,7,14] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0662 : PZeroAncestorDead [6,17,17,2,7,16,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,2,7,16,8] = [[3,8,18,10,13,7,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0661

private theorem node0663 : PZeroAncestorDead [13,15,15,5,15,12,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,5,15,12,17] = [[6,17,17,2,7,16,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0662

private theorem node0664 : PZeroAncestorDead [3,8,18,12,16,0,2] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0665 : PZeroAncestorDead [6,17,17,6,13,1,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,6,13,1,4] = [[3,8,18,12,16,0,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0664

private theorem node0666 : PZeroAncestorDead [13,15,15,14,6,3,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,14,6,3,8] = [[6,17,17,6,13,1,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0665

private theorem node0667 : PZeroAncestorDead [3,8,18,12,16,0,4] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0668 : PZeroAncestorDead [6,17,17,6,13,1,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,6,13,1,8] = [[3,8,18,12,16,0,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0667

private theorem node0669 : PZeroAncestorDead [13,15,15,14,6,3,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,14,6,3,17] = [[6,17,17,6,13,1,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0668

private theorem node0670 : PZeroAncestorDead [3,8,18,12,16,2,7] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0671 : PZeroAncestorDead [6,17,17,6,13,5,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,6,13,5,14] = [[3,8,18,12,16,2,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0670

theorem pzero_chunk20_certificate :
    PZeroAncestorDead [3,8,18,10,11,0,7] ∧
    PZeroAncestorDead [6,17,17,2,3,1,14] ∧
    PZeroAncestorDead [13,15,15,5,6,3,8] ∧
    PZeroAncestorDead [3,8,18,10,11,0,9] ∧
    PZeroAncestorDead [6,17,17,2,3,1,18] ∧
    PZeroAncestorDead [13,15,15,5,6,3,17] ∧
    PZeroAncestorDead [3,8,18,10,11,2,12] ∧
    PZeroAncestorDead [6,17,17,2,3,6,4] ∧
    PZeroAncestorDead [13,15,15,5,6,12,8] ∧
    PZeroAncestorDead [3,8,18,10,11,2,14] ∧
    PZeroAncestorDead [6,17,17,2,3,6,8] ∧
    PZeroAncestorDead [13,15,15,5,6,12,17] ∧
    PZeroAncestorDead [3,8,18,10,13,5,6] ∧
    PZeroAncestorDead [6,17,17,2,7,11,13] ∧
    PZeroAncestorDead [13,15,15,5,15,3,8] ∧
    PZeroAncestorDead [3,8,18,10,13,5,9] ∧
    PZeroAncestorDead [6,17,17,2,7,11,18] ∧
    PZeroAncestorDead [13,15,15,5,15,3,17] ∧
    PZeroAncestorDead [3,8,18,10,13,7,11] ∧
    PZeroAncestorDead [6,17,17,2,7,16,3] ∧
    PZeroAncestorDead [13,15,15,5,15,12,8] ∧
    PZeroAncestorDead [3,8,18,10,13,7,14] ∧
    PZeroAncestorDead [6,17,17,2,7,16,8] ∧
    PZeroAncestorDead [13,15,15,5,15,12,17] ∧
    PZeroAncestorDead [3,8,18,12,16,0,2] ∧
    PZeroAncestorDead [6,17,17,6,13,1,4] ∧
    PZeroAncestorDead [13,15,15,14,6,3,8] ∧
    PZeroAncestorDead [3,8,18,12,16,0,4] ∧
    PZeroAncestorDead [6,17,17,6,13,1,8] ∧
    PZeroAncestorDead [13,15,15,14,6,3,17] ∧
    PZeroAncestorDead [3,8,18,12,16,2,7] ∧
    PZeroAncestorDead [6,17,17,6,13,5,14] := by
  exact ⟨node0640,node0641,node0642,node0643,node0644,node0645,node0646,node0647,node0648,node0649,node0650,node0651,node0652,node0653,node0654,node0655,node0656,node0657,node0658,node0659,node0660,node0661,node0662,node0663,node0664,node0665,node0666,node0667,node0668,node0669,node0670,node0671⟩

#print axioms pzero_chunk20_certificate

end Actual196SourceNineE8ThirdTwelvePZeroCertificate
