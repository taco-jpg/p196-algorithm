import P196.Actual196SourceNineE8ThirdTwelvePZeroFramework
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk25

/-!
Bounded exact saved-graph certificate, chunk 26.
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

private theorem node0832 : PZeroAncestorDead [12,0,13,10,11,0,15] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,10,11,0,15] = [[6,0,6,15,5,0,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk25_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem node0833 : PZeroAncestorDead [1,10,1,3,16,5,9] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0834 : PZeroAncestorDead [3,0,3,7,12,11,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,7,12,11,18] = [[1,10,1,3,16,5,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0833

private theorem node0835 : PZeroAncestorDead [6,0,6,15,5,4,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,15,5,4,17] = [[3,0,3,7,12,11,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0834

private theorem node0836 : PZeroAncestorDead [12,0,13,10,11,9,15] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,10,11,9,15] = [[6,0,6,15,5,4,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0835

private theorem node0837 : PZeroAncestorDead [3,2,8,5,0,5,1] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0838 : PZeroAncestorDead [6,4,16,10,0,10,2] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,10,0,10,2] = [[3,2,8,5,0,5,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0837

private theorem node0839 : PZeroAncestorDead [12,9,13,1,2,0,6] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,1,2,0,6] = [[6,4,16,10,0,10,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0838

private theorem node0840 : PZeroAncestorDead [3,2,8,5,0,5,3] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0841 : PZeroAncestorDead [6,4,16,10,0,10,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,10,0,10,7] = [[3,2,8,5,0,5,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0840

private theorem node0842 : PZeroAncestorDead [12,9,13,1,2,0,15] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,1,2,0,15] = [[6,4,16,10,0,10,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0841

private theorem node0843 : PZeroAncestorDead [3,2,8,5,2,10,1] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0844 : PZeroAncestorDead [6,4,16,10,5,0,3] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,10,5,0,3] = [[3,2,8,5,2,10,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0843

private theorem node0845 : PZeroAncestorDead [12,9,13,1,11,0,6] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,1,11,0,6] = [[6,4,16,10,5,0,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0844

private theorem node0846 : PZeroAncestorDead [3,2,8,5,2,10,3] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0847 : PZeroAncestorDead [6,4,16,10,5,0,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,10,5,0,7] = [[3,2,8,5,2,10,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0846

private theorem node0848 : PZeroAncestorDead [12,9,13,1,11,0,15] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,1,11,0,15] = [[6,4,16,10,5,0,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0847

private theorem node0849 : PZeroAncestorDead [3,2,8,5,2,12,8] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0850 : PZeroAncestorDead [6,4,16,10,5,4,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,10,5,4,17] = [[3,2,8,5,2,12,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0849

private theorem node0851 : PZeroAncestorDead [12,9,13,1,11,9,15] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,1,11,9,15] = [[6,4,16,10,5,4,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0850

private theorem node0852 : PZeroAncestorDead [3,2,8,7,5,4,16] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0853 : PZeroAncestorDead [6,4,16,14,10,9,12] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,14,10,9,12] = [[3,2,8,7,5,4,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0852

private theorem node0854 : PZeroAncestorDead [12,9,13,10,2,0,6] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,10,2,0,6] = [[6,4,16,14,10,9,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0853

private theorem node0855 : PZeroAncestorDead [3,2,8,7,5,4,18] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0856 : PZeroAncestorDead [6,4,16,14,10,9,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,14,10,9,17] = [[3,2,8,7,5,4,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0855

private theorem node0857 : PZeroAncestorDead [12,9,13,10,2,0,15] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,10,2,0,15] = [[6,4,16,14,10,9,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0856

private theorem node0858 : PZeroAncestorDead [12,9,13,10,11,0,6] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,10,11,0,6] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0859 : PZeroAncestorDead [12,9,13,10,11,0,15] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,10,11,0,15] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0860 : PZeroAncestorDead [3,2,8,7,7,12,3] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0861 : PZeroAncestorDead [6,4,16,14,15,4,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,14,15,4,7] = [[3,2,8,7,7,12,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0860

private theorem node0862 : PZeroAncestorDead [3,2,8,7,7,9,13] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0863 : PZeroAncestorDead [3,2,8,7,7,14,13] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

theorem pzero_chunk26_certificate :
    PZeroAncestorDead [12,0,13,10,11,0,15] ∧
    PZeroAncestorDead [1,10,1,3,16,5,9] ∧
    PZeroAncestorDead [3,0,3,7,12,11,18] ∧
    PZeroAncestorDead [6,0,6,15,5,4,17] ∧
    PZeroAncestorDead [12,0,13,10,11,9,15] ∧
    PZeroAncestorDead [3,2,8,5,0,5,1] ∧
    PZeroAncestorDead [6,4,16,10,0,10,2] ∧
    PZeroAncestorDead [12,9,13,1,2,0,6] ∧
    PZeroAncestorDead [3,2,8,5,0,5,3] ∧
    PZeroAncestorDead [6,4,16,10,0,10,7] ∧
    PZeroAncestorDead [12,9,13,1,2,0,15] ∧
    PZeroAncestorDead [3,2,8,5,2,10,1] ∧
    PZeroAncestorDead [6,4,16,10,5,0,3] ∧
    PZeroAncestorDead [12,9,13,1,11,0,6] ∧
    PZeroAncestorDead [3,2,8,5,2,10,3] ∧
    PZeroAncestorDead [6,4,16,10,5,0,7] ∧
    PZeroAncestorDead [12,9,13,1,11,0,15] ∧
    PZeroAncestorDead [3,2,8,5,2,12,8] ∧
    PZeroAncestorDead [6,4,16,10,5,4,17] ∧
    PZeroAncestorDead [12,9,13,1,11,9,15] ∧
    PZeroAncestorDead [3,2,8,7,5,4,16] ∧
    PZeroAncestorDead [6,4,16,14,10,9,12] ∧
    PZeroAncestorDead [12,9,13,10,2,0,6] ∧
    PZeroAncestorDead [3,2,8,7,5,4,18] ∧
    PZeroAncestorDead [6,4,16,14,10,9,17] ∧
    PZeroAncestorDead [12,9,13,10,2,0,15] ∧
    PZeroAncestorDead [12,9,13,10,11,0,6] ∧
    PZeroAncestorDead [12,9,13,10,11,0,15] ∧
    PZeroAncestorDead [3,2,8,7,7,12,3] ∧
    PZeroAncestorDead [6,4,16,14,15,4,7] ∧
    PZeroAncestorDead [3,2,8,7,7,9,13] ∧
    PZeroAncestorDead [3,2,8,7,7,14,13] := by
  exact ⟨node0832,node0833,node0834,node0835,node0836,node0837,node0838,node0839,node0840,node0841,node0842,node0843,node0844,node0845,node0846,node0847,node0848,node0849,node0850,node0851,node0852,node0853,node0854,node0855,node0856,node0857,node0858,node0859,node0860,node0861,node0862,node0863⟩

#print axioms pzero_chunk26_certificate

end Actual196SourceNineE8ThirdTwelvePZeroCertificate
