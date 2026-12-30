import P196.Actual196SourceNineE8ThirdTwelvePZeroFramework
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk23

/-!
Bounded exact saved-graph certificate, chunk 24.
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

private theorem node0768 : PZeroAncestorDead [12,0,4,1,11,0,15] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,4,1,11,0,15] = [[6,0,2,0,15,9,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk23_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem node0769 : PZeroAncestorDead [1,10,0,0,3,18,11] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0770 : PZeroAncestorDead [3,0,1,0,7,17,3] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,1,0,7,17,3] = [[1,10,0,0,3,18,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0769

private theorem node0771 : PZeroAncestorDead [6,0,2,0,15,14,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,2,0,15,14,7] = [[3,0,1,0,7,17,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0770

private theorem node0772 : PZeroAncestorDead [12,0,4,1,11,9,15] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,4,1,11,9,15] = [[6,0,2,0,15,14,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0771

private theorem node0773 : PZeroAncestorDead [1,10,0,1,5,4,15] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0774 : PZeroAncestorDead [3,0,1,2,10,9,11] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,1,2,10,9,11] = [[1,10,0,1,5,4,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0773

private theorem node0775 : PZeroAncestorDead [6,0,2,5,1,0,3] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,2,5,1,0,3] = [[3,0,1,2,10,9,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0774

private theorem node0776 : PZeroAncestorDead [12,0,4,10,2,0,6] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,4,10,2,0,6] = [[6,0,2,5,1,0,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0775

private theorem node0777 : PZeroAncestorDead [1,10,0,1,5,4,16] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0778 : PZeroAncestorDead [3,0,1,2,10,9,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,1,2,10,9,13] = [[1,10,0,1,5,4,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0777

private theorem node0779 : PZeroAncestorDead [6,0,2,5,1,0,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,2,5,1,0,7] = [[3,0,1,2,10,9,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0778

private theorem node0780 : PZeroAncestorDead [12,0,4,10,2,0,15] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,4,10,2,0,15] = [[6,0,2,5,1,0,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0779

private theorem node0781 : PZeroAncestorDead [1,10,0,1,6,7,5] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0782 : PZeroAncestorDead [3,0,1,2,12,14,10] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,1,2,12,14,10] = [[1,10,0,1,6,7,5]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0781

private theorem node0783 : PZeroAncestorDead [6,0,2,5,5,10,2] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,2,5,5,10,2] = [[3,0,1,2,12,14,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0782

private theorem node0784 : PZeroAncestorDead [12,0,4,10,11,0,6] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,4,10,11,0,6] = [[6,0,2,5,5,10,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0783

private theorem node0785 : PZeroAncestorDead [1,10,0,1,6,7,6] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0786 : PZeroAncestorDead [3,0,1,2,12,14,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,1,2,12,14,13] = [[1,10,0,1,6,7,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0785

private theorem node0787 : PZeroAncestorDead [6,0,2,5,5,10,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,2,5,5,10,7] = [[3,0,1,2,12,14,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0786

private theorem node0788 : PZeroAncestorDead [12,0,4,10,11,0,15] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,4,10,11,0,15] = [[6,0,2,5,5,10,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0787

private theorem node0789 : PZeroAncestorDead [1,10,0,1,6,7,4] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0790 : PZeroAncestorDead [3,0,1,2,12,14,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,1,2,12,14,8] = [[1,10,0,1,6,7,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0789

private theorem node0791 : PZeroAncestorDead [6,0,2,5,5,9,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,2,5,5,9,17] = [[3,0,1,2,12,14,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0790

private theorem node0792 : PZeroAncestorDead [1,10,0,1,6,8,9] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0793 : PZeroAncestorDead [3,0,1,2,12,16,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,1,2,12,16,18] = [[1,10,0,1,6,8,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0792

private theorem node0794 : PZeroAncestorDead [6,0,2,5,5,14,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,2,5,5,14,17] = [[3,0,1,2,12,16,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0793

private theorem node0795 : PZeroAncestorDead [12,0,4,10,11,9,15] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,4,10,11,9,15] = [[6,0,2,5,5,9,17],[6,0,2,5,5,14,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0791
    · exact node0794

private theorem node0796 : PZeroAncestorDead [1,10,1,2,12,11,17] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0797 : PZeroAncestorDead [3,0,3,5,5,4,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,5,5,4,16] = [[1,10,1,2,12,11,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0796

private theorem node0798 : PZeroAncestorDead [6,0,6,10,10,9,12] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,10,10,9,12] = [[3,0,3,5,5,4,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0797

private theorem node0799 : PZeroAncestorDead [12,0,13,1,2,0,6] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,1,2,0,6] = [[6,0,6,10,10,9,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0798

theorem pzero_chunk24_certificate :
    PZeroAncestorDead [12,0,4,1,11,0,15] ∧
    PZeroAncestorDead [1,10,0,0,3,18,11] ∧
    PZeroAncestorDead [3,0,1,0,7,17,3] ∧
    PZeroAncestorDead [6,0,2,0,15,14,7] ∧
    PZeroAncestorDead [12,0,4,1,11,9,15] ∧
    PZeroAncestorDead [1,10,0,1,5,4,15] ∧
    PZeroAncestorDead [3,0,1,2,10,9,11] ∧
    PZeroAncestorDead [6,0,2,5,1,0,3] ∧
    PZeroAncestorDead [12,0,4,10,2,0,6] ∧
    PZeroAncestorDead [1,10,0,1,5,4,16] ∧
    PZeroAncestorDead [3,0,1,2,10,9,13] ∧
    PZeroAncestorDead [6,0,2,5,1,0,7] ∧
    PZeroAncestorDead [12,0,4,10,2,0,15] ∧
    PZeroAncestorDead [1,10,0,1,6,7,5] ∧
    PZeroAncestorDead [3,0,1,2,12,14,10] ∧
    PZeroAncestorDead [6,0,2,5,5,10,2] ∧
    PZeroAncestorDead [12,0,4,10,11,0,6] ∧
    PZeroAncestorDead [1,10,0,1,6,7,6] ∧
    PZeroAncestorDead [3,0,1,2,12,14,13] ∧
    PZeroAncestorDead [6,0,2,5,5,10,7] ∧
    PZeroAncestorDead [12,0,4,10,11,0,15] ∧
    PZeroAncestorDead [1,10,0,1,6,7,4] ∧
    PZeroAncestorDead [3,0,1,2,12,14,8] ∧
    PZeroAncestorDead [6,0,2,5,5,9,17] ∧
    PZeroAncestorDead [1,10,0,1,6,8,9] ∧
    PZeroAncestorDead [3,0,1,2,12,16,18] ∧
    PZeroAncestorDead [6,0,2,5,5,14,17] ∧
    PZeroAncestorDead [12,0,4,10,11,9,15] ∧
    PZeroAncestorDead [1,10,1,2,12,11,17] ∧
    PZeroAncestorDead [3,0,3,5,5,4,16] ∧
    PZeroAncestorDead [6,0,6,10,10,9,12] ∧
    PZeroAncestorDead [12,0,13,1,2,0,6] := by
  exact ⟨node0768,node0769,node0770,node0771,node0772,node0773,node0774,node0775,node0776,node0777,node0778,node0779,node0780,node0781,node0782,node0783,node0784,node0785,node0786,node0787,node0788,node0789,node0790,node0791,node0792,node0793,node0794,node0795,node0796,node0797,node0798,node0799⟩

#print axioms pzero_chunk24_certificate

end Actual196SourceNineE8ThirdTwelvePZeroCertificate
