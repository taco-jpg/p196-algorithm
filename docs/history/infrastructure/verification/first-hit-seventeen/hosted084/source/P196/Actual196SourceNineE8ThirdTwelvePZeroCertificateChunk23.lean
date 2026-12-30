import P196.Actual196SourceNineE8ThirdTwelvePZeroFramework
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk22

/-!
Bounded exact saved-graph certificate, chunk 23.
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

private theorem node0736 : PZeroAncestorDead [3,6,11,8,4,1,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,11,8,4,1,13] = [[1,13,5,4,2,0,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk22_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem node0737 : PZeroAncestorDead [6,13,2,17,8,3,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,17,8,3,7] = [[3,6,11,8,4,1,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0736

private theorem node0738 : PZeroAncestorDead [13,6,6,14,17,6,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,14,17,6,14] = [[6,13,2,17,8,3,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0737

private theorem node0739 : PZeroAncestorDead [1,13,5,4,2,1,18] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0740 : PZeroAncestorDead [12,3,8,0,13,9,6] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,3,8,0,13,9,6] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0741 : PZeroAncestorDead [6,1,18,9,16,4,3] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,1,18,9,16,4,3] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0742 : PZeroAncestorDead [6,1,18,9,16,9,2] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,1,18,9,16,9,2] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0743 : PZeroAncestorDead [12,3,17,0,13,9,6] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,3,17,0,13,9,6] = [[6,1,18,9,16,4,3],[6,1,18,9,16,9,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0741
    · exact node0742

private theorem node0744 : PZeroAncestorDead [6,1,18,14,6,4,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,1,18,14,6,4,13] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0745 : PZeroAncestorDead [12,3,17,9,13,9,6] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,3,17,9,13,9,6] = [[6,1,18,14,6,4,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0744

private theorem node0746 : PZeroAncestorDead [1,11,10,9,11,1,18] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0747 : PZeroAncestorDead [3,3,2,0,3,4,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,3,2,0,3,4,16] = [[1,11,10,9,11,1,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0746

private theorem node0748 : PZeroAncestorDead [6,6,4,0,6,9,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,6,4,0,6,9,13] = [[3,3,2,0,3,4,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0747

private theorem node0749 : PZeroAncestorDead [1,11,10,9,11,3,3] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0750 : PZeroAncestorDead [3,3,2,0,3,7,6] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,3,2,0,3,7,6] = [[1,11,10,9,11,3,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0749

private theorem node0751 : PZeroAncestorDead [6,6,4,0,6,14,12] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,6,4,0,6,14,12] = [[3,3,2,0,3,7,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0750

private theorem node0752 : PZeroAncestorDead [12,12,8,0,13,9,6] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,12,8,0,13,9,6] = [[6,6,4,0,6,9,13],[6,6,4,0,6,14,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0748
    · exact node0751

private theorem node0753 : PZeroAncestorDead [1,11,11,12,1,1,3] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0754 : PZeroAncestorDead [12,0,4,1,2,0,6] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,4,1,2,0,6] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0755 : PZeroAncestorDead [12,0,4,1,2,0,15] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,4,1,2,0,15] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0756 : PZeroAncestorDead [1,10,0,0,3,9,18] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0757 : PZeroAncestorDead [1,10,0,0,3,14,17] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0758 : PZeroAncestorDead [3,0,1,0,7,9,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,1,0,7,9,16] = [[1,10,0,0,3,9,18],[1,10,0,0,3,14,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0756
    · exact node0757

private theorem node0759 : PZeroAncestorDead [1,10,0,0,3,17,7] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0760 : PZeroAncestorDead [3,0,1,0,7,14,15] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,1,0,7,14,15] = [[1,10,0,0,3,17,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0759

private theorem node0761 : PZeroAncestorDead [6,0,2,0,15,9,12] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,2,0,15,9,12] = [[3,0,1,0,7,9,16],[3,0,1,0,7,14,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0758
    · exact node0760

private theorem node0762 : PZeroAncestorDead [12,0,4,1,11,0,6] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,4,1,11,0,6] = [[6,0,2,0,15,9,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0761

private theorem node0763 : PZeroAncestorDead [1,10,0,0,3,14,18] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0764 : PZeroAncestorDead [3,0,1,0,7,9,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,1,0,7,9,18] = [[1,10,0,0,3,14,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0763

private theorem node0765 : PZeroAncestorDead [1,10,0,0,3,17,8] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0766 : PZeroAncestorDead [3,0,1,0,7,14,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,1,0,7,14,18] = [[1,10,0,0,3,17,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0765

private theorem node0767 : PZeroAncestorDead [6,0,2,0,15,9,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,2,0,15,9,17] = [[3,0,1,0,7,9,18],[3,0,1,0,7,14,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0764
    · exact node0766

theorem pzero_chunk23_certificate :
    PZeroAncestorDead [3,6,11,8,4,1,13] ∧
    PZeroAncestorDead [6,13,2,17,8,3,7] ∧
    PZeroAncestorDead [13,6,6,14,17,6,14] ∧
    PZeroAncestorDead [1,13,5,4,2,1,18] ∧
    PZeroAncestorDead [12,3,8,0,13,9,6] ∧
    PZeroAncestorDead [6,1,18,9,16,4,3] ∧
    PZeroAncestorDead [6,1,18,9,16,9,2] ∧
    PZeroAncestorDead [12,3,17,0,13,9,6] ∧
    PZeroAncestorDead [6,1,18,14,6,4,13] ∧
    PZeroAncestorDead [12,3,17,9,13,9,6] ∧
    PZeroAncestorDead [1,11,10,9,11,1,18] ∧
    PZeroAncestorDead [3,3,2,0,3,4,16] ∧
    PZeroAncestorDead [6,6,4,0,6,9,13] ∧
    PZeroAncestorDead [1,11,10,9,11,3,3] ∧
    PZeroAncestorDead [3,3,2,0,3,7,6] ∧
    PZeroAncestorDead [6,6,4,0,6,14,12] ∧
    PZeroAncestorDead [12,12,8,0,13,9,6] ∧
    PZeroAncestorDead [1,11,11,12,1,1,3] ∧
    PZeroAncestorDead [12,0,4,1,2,0,6] ∧
    PZeroAncestorDead [12,0,4,1,2,0,15] ∧
    PZeroAncestorDead [1,10,0,0,3,9,18] ∧
    PZeroAncestorDead [1,10,0,0,3,14,17] ∧
    PZeroAncestorDead [3,0,1,0,7,9,16] ∧
    PZeroAncestorDead [1,10,0,0,3,17,7] ∧
    PZeroAncestorDead [3,0,1,0,7,14,15] ∧
    PZeroAncestorDead [6,0,2,0,15,9,12] ∧
    PZeroAncestorDead [12,0,4,1,11,0,6] ∧
    PZeroAncestorDead [1,10,0,0,3,14,18] ∧
    PZeroAncestorDead [3,0,1,0,7,9,18] ∧
    PZeroAncestorDead [1,10,0,0,3,17,8] ∧
    PZeroAncestorDead [3,0,1,0,7,14,18] ∧
    PZeroAncestorDead [6,0,2,0,15,9,17] := by
  exact ⟨node0736,node0737,node0738,node0739,node0740,node0741,node0742,node0743,node0744,node0745,node0746,node0747,node0748,node0749,node0750,node0751,node0752,node0753,node0754,node0755,node0756,node0757,node0758,node0759,node0760,node0761,node0762,node0763,node0764,node0765,node0766,node0767⟩

#print axioms pzero_chunk23_certificate

end Actual196SourceNineE8ThirdTwelvePZeroCertificate
