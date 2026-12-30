import P196.Actual196SourceNineE8ThirdTwelvePZeroFramework

/-!
Bounded exact saved-graph certificate, chunk 25.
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

private theorem node0800 : PZeroAncestorDead [1,10,1,2,12,11,18] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0801 : PZeroAncestorDead [3,0,3,5,5,4,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,5,5,4,18] = [[1,10,1,2,12,11,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0800

private theorem node0802 : PZeroAncestorDead [6,0,6,10,10,9,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,10,10,9,17] = [[3,0,3,5,5,4,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0801

private theorem node0803 : PZeroAncestorDead [12,0,13,1,2,0,15] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,1,2,0,15] = [[6,0,6,10,10,9,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0802

private theorem node0804 : PZeroAncestorDead [12,0,13,1,11,0,6] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,1,11,0,6] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0805 : PZeroAncestorDead [12,0,13,1,11,0,15] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,1,11,0,15] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0806 : PZeroAncestorDead [1,10,1,2,13,15,11] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0807 : PZeroAncestorDead [3,0,3,5,7,12,3] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,5,7,12,3] = [[1,10,1,2,13,15,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0806

private theorem node0808 : PZeroAncestorDead [6,0,6,10,15,4,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,10,15,4,7] = [[3,0,3,5,7,12,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0807

private theorem node0809 : PZeroAncestorDead [1,10,1,2,13,14,6] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0810 : PZeroAncestorDead [3,0,3,5,7,9,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,5,7,9,13] = [[1,10,1,2,13,14,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0809

private theorem node0811 : PZeroAncestorDead [1,10,1,2,13,16,16] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0812 : PZeroAncestorDead [3,0,3,5,7,14,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,5,7,14,13] = [[1,10,1,2,13,16,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0811

private theorem node0813 : PZeroAncestorDead [6,0,6,10,15,9,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,10,15,9,7] = [[3,0,3,5,7,9,13],[3,0,3,5,7,14,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0810
    · exact node0812

private theorem node0814 : PZeroAncestorDead [12,0,13,1,11,9,15] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,1,11,9,15] = [[6,0,6,10,15,4,7],[6,0,6,10,15,9,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0808
    · exact node0813

private theorem node0815 : PZeroAncestorDead [1,10,1,3,15,1,15] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0816 : PZeroAncestorDead [3,0,3,7,10,4,11] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,7,10,4,11] = [[1,10,1,3,15,1,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0815

private theorem node0817 : PZeroAncestorDead [6,0,6,15,0,10,2] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,15,0,10,2] = [[3,0,3,7,10,4,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0816

private theorem node0818 : PZeroAncestorDead [12,0,13,10,2,0,6] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,10,2,0,6] = [[6,0,6,15,0,10,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0817

private theorem node0819 : PZeroAncestorDead [1,10,1,3,15,1,16] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0820 : PZeroAncestorDead [3,0,3,7,10,4,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,7,10,4,13] = [[1,10,1,3,15,1,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0819

private theorem node0821 : PZeroAncestorDead [6,0,6,15,0,10,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,15,0,10,7] = [[3,0,3,7,10,4,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0820

private theorem node0822 : PZeroAncestorDead [12,0,13,10,2,0,15] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,10,2,0,15] = [[6,0,6,15,0,10,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0821

private theorem node0823 : PZeroAncestorDead [1,10,1,3,16,4,5] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0824 : PZeroAncestorDead [1,10,1,3,16,9,5] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0825 : PZeroAncestorDead [3,0,3,7,12,9,11] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,7,12,9,11] = [[1,10,1,3,16,4,5],[1,10,1,3,16,9,5]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0823
    · exact node0824

private theorem node0826 : PZeroAncestorDead [6,0,6,15,5,0,3] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,15,5,0,3] = [[3,0,3,7,12,9,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0825

private theorem node0827 : PZeroAncestorDead [12,0,13,10,11,0,6] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,10,11,0,6] = [[6,0,6,15,5,0,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0826

private theorem node0828 : PZeroAncestorDead [1,10,1,3,16,4,6] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0829 : PZeroAncestorDead [1,10,1,3,16,9,6] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0830 : PZeroAncestorDead [3,0,3,7,12,9,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,7,12,9,13] = [[1,10,1,3,16,4,6],[1,10,1,3,16,9,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0828
    · exact node0829

private theorem node0831 : PZeroAncestorDead [6,0,6,15,5,0,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,15,5,0,7] = [[3,0,3,7,12,9,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0830

theorem pzero_chunk25_certificate :
    PZeroAncestorDead [1,10,1,2,12,11,18] ∧
    PZeroAncestorDead [3,0,3,5,5,4,18] ∧
    PZeroAncestorDead [6,0,6,10,10,9,17] ∧
    PZeroAncestorDead [12,0,13,1,2,0,15] ∧
    PZeroAncestorDead [12,0,13,1,11,0,6] ∧
    PZeroAncestorDead [12,0,13,1,11,0,15] ∧
    PZeroAncestorDead [1,10,1,2,13,15,11] ∧
    PZeroAncestorDead [3,0,3,5,7,12,3] ∧
    PZeroAncestorDead [6,0,6,10,15,4,7] ∧
    PZeroAncestorDead [1,10,1,2,13,14,6] ∧
    PZeroAncestorDead [3,0,3,5,7,9,13] ∧
    PZeroAncestorDead [1,10,1,2,13,16,16] ∧
    PZeroAncestorDead [3,0,3,5,7,14,13] ∧
    PZeroAncestorDead [6,0,6,10,15,9,7] ∧
    PZeroAncestorDead [12,0,13,1,11,9,15] ∧
    PZeroAncestorDead [1,10,1,3,15,1,15] ∧
    PZeroAncestorDead [3,0,3,7,10,4,11] ∧
    PZeroAncestorDead [6,0,6,15,0,10,2] ∧
    PZeroAncestorDead [12,0,13,10,2,0,6] ∧
    PZeroAncestorDead [1,10,1,3,15,1,16] ∧
    PZeroAncestorDead [3,0,3,7,10,4,13] ∧
    PZeroAncestorDead [6,0,6,15,0,10,7] ∧
    PZeroAncestorDead [12,0,13,10,2,0,15] ∧
    PZeroAncestorDead [1,10,1,3,16,4,5] ∧
    PZeroAncestorDead [1,10,1,3,16,9,5] ∧
    PZeroAncestorDead [3,0,3,7,12,9,11] ∧
    PZeroAncestorDead [6,0,6,15,5,0,3] ∧
    PZeroAncestorDead [12,0,13,10,11,0,6] ∧
    PZeroAncestorDead [1,10,1,3,16,4,6] ∧
    PZeroAncestorDead [1,10,1,3,16,9,6] ∧
    PZeroAncestorDead [3,0,3,7,12,9,13] ∧
    PZeroAncestorDead [6,0,6,15,5,0,7] := by
  exact ⟨node0800,node0801,node0802,node0803,node0804,node0805,node0806,node0807,node0808,node0809,node0810,node0811,node0812,node0813,node0814,node0815,node0816,node0817,node0818,node0819,node0820,node0821,node0822,node0823,node0824,node0825,node0826,node0827,node0828,node0829,node0830,node0831⟩

#print axioms pzero_chunk25_certificate

end Actual196SourceNineE8ThirdTwelvePZeroCertificate
