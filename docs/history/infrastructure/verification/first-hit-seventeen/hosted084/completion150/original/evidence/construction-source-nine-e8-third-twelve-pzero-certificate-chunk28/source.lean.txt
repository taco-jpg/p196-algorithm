import P196.Actual196SourceNineE8ThirdTwelvePZeroFramework
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk27

/-!
Bounded exact saved-graph certificate, chunk 28.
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

private theorem node0896 : PZeroAncestorDead [3,2,8,5,13,4,5] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0897 : PZeroAncestorDead [3,2,8,5,13,9,4] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0898 : PZeroAncestorDead [6,4,16,11,6,9,10] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,11,6,9,10] = [[3,2,8,5,13,4,5],[3,2,8,5,13,9,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0896
    · exact node0897

private theorem node0899 : PZeroAncestorDead [3,2,8,5,13,6,15] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0900 : PZeroAncestorDead [6,4,16,11,6,14,10] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,11,6,14,10] = [[3,2,8,5,13,6,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0899

private theorem node0901 : PZeroAncestorDead [12,9,13,3,14,9,1] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,3,14,9,1] = [[6,4,16,11,6,9,10],[6,4,16,11,6,14,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0898
    · exact node0900

private theorem node0902 : PZeroAncestorDead [3,2,8,7,18,6,10] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0903 : PZeroAncestorDead [6,4,16,15,16,14,0] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,15,16,14,0] = [[3,2,8,7,18,6,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0902

private theorem node0904 : PZeroAncestorDead [12,9,13,12,14,9,1] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,12,14,9,1] = [[6,4,16,15,16,14,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0903

private theorem node0905 : PZeroAncestorDead [3,3,4,7,8,4,11] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,3,4,7,8,4,11] = [[1,11,11,13,3,12,5],[12,0,4,3,14,9,1],[12,0,4,12,14,9,1],[12,0,13,3,14,9,1],[12,0,13,12,14,9,1],[12,9,13,3,14,9,1],[12,9,13,12,14,9,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pzero_chunk27_certificate.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk27_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk27_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk27_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk27_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    · exact node0901
    · exact node0904

private theorem node0906 : PZeroAncestorDead [3,15,1,6,12,1,18] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0907 : PZeroAncestorDead [7,10,3,13,4,4,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,3,13,4,4,16] = [[3,15,1,6,12,1,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0906

private theorem node0908 : PZeroAncestorDead [3,15,1,6,9,12,2] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0909 : PZeroAncestorDead [3,15,1,6,14,11,12] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0910 : PZeroAncestorDead [7,10,3,13,9,4,6] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,3,13,9,4,6] = [[3,15,1,6,9,12,2],[3,15,1,6,14,11,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0908
    · exact node0909

private theorem node0911 : PZeroAncestorDead [3,15,1,6,9,9,12] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0912 : PZeroAncestorDead [3,15,1,6,9,14,12] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0913 : PZeroAncestorDead [3,15,1,6,14,14,2] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0914 : PZeroAncestorDead [7,10,3,13,9,9,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,3,13,9,9,5] = [[3,15,1,6,9,9,12],[3,15,1,6,9,14,12],[3,15,1,6,14,14,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact node0911
    · exact node0912
    · exact node0913

private theorem node0915 : PZeroAncestorDead [15,0,8,6,9,9,12] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,8,6,9,9,12] = [[7,10,3,13,4,4,16],[7,10,3,13,9,4,6],[7,10,3,13,9,9,5]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact node0907
    · exact node0910
    · exact node0914

private theorem node0916 : PZeroAncestorDead [3,15,3,11,11,14,7] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0917 : PZeroAncestorDead [7,10,8,3,4,9,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,8,3,4,9,16] = [[3,15,3,11,11,14,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0916

private theorem node0918 : PZeroAncestorDead [3,15,3,11,11,16,17] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0919 : PZeroAncestorDead [7,10,8,3,4,14,15] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,8,3,4,14,15] = [[3,15,3,11,11,16,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0918

private theorem node0920 : PZeroAncestorDead [15,0,17,6,9,9,12] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,17,6,9,9,12] = [[7,10,8,3,4,9,16],[7,10,8,3,4,14,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0917
    · exact node0919

private theorem node0921 : PZeroAncestorDead [3,14,18,15,16,11,12] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0922 : PZeroAncestorDead [7,9,18,12,14,4,6] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,9,18,12,14,4,6] = [[3,14,18,15,16,11,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0921

private theorem node0923 : PZeroAncestorDead [3,14,18,15,16,14,2] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0924 : PZeroAncestorDead [7,9,18,12,14,9,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,9,18,12,14,9,5] = [[3,14,18,15,16,14,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0923

private theorem node0925 : PZeroAncestorDead [3,17,8,11,4,4,18] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0926 : PZeroAncestorDead [3,17,8,11,9,4,8] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0927 : PZeroAncestorDead [3,17,8,11,9,9,7] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

theorem pzero_chunk28_certificate :
    PZeroAncestorDead [3,2,8,5,13,4,5] ∧
    PZeroAncestorDead [3,2,8,5,13,9,4] ∧
    PZeroAncestorDead [6,4,16,11,6,9,10] ∧
    PZeroAncestorDead [3,2,8,5,13,6,15] ∧
    PZeroAncestorDead [6,4,16,11,6,14,10] ∧
    PZeroAncestorDead [12,9,13,3,14,9,1] ∧
    PZeroAncestorDead [3,2,8,7,18,6,10] ∧
    PZeroAncestorDead [6,4,16,15,16,14,0] ∧
    PZeroAncestorDead [12,9,13,12,14,9,1] ∧
    PZeroAncestorDead [3,3,4,7,8,4,11] ∧
    PZeroAncestorDead [3,15,1,6,12,1,18] ∧
    PZeroAncestorDead [7,10,3,13,4,4,16] ∧
    PZeroAncestorDead [3,15,1,6,9,12,2] ∧
    PZeroAncestorDead [3,15,1,6,14,11,12] ∧
    PZeroAncestorDead [7,10,3,13,9,4,6] ∧
    PZeroAncestorDead [3,15,1,6,9,9,12] ∧
    PZeroAncestorDead [3,15,1,6,9,14,12] ∧
    PZeroAncestorDead [3,15,1,6,14,14,2] ∧
    PZeroAncestorDead [7,10,3,13,9,9,5] ∧
    PZeroAncestorDead [15,0,8,6,9,9,12] ∧
    PZeroAncestorDead [3,15,3,11,11,14,7] ∧
    PZeroAncestorDead [7,10,8,3,4,9,16] ∧
    PZeroAncestorDead [3,15,3,11,11,16,17] ∧
    PZeroAncestorDead [7,10,8,3,4,14,15] ∧
    PZeroAncestorDead [15,0,17,6,9,9,12] ∧
    PZeroAncestorDead [3,14,18,15,16,11,12] ∧
    PZeroAncestorDead [7,9,18,12,14,4,6] ∧
    PZeroAncestorDead [3,14,18,15,16,14,2] ∧
    PZeroAncestorDead [7,9,18,12,14,9,5] ∧
    PZeroAncestorDead [3,17,8,11,4,4,18] ∧
    PZeroAncestorDead [3,17,8,11,9,4,8] ∧
    PZeroAncestorDead [3,17,8,11,9,9,7] := by
  exact ⟨node0896,node0897,node0898,node0899,node0900,node0901,node0902,node0903,node0904,node0905,node0906,node0907,node0908,node0909,node0910,node0911,node0912,node0913,node0914,node0915,node0916,node0917,node0918,node0919,node0920,node0921,node0922,node0923,node0924,node0925,node0926,node0927⟩

#print axioms pzero_chunk28_certificate

end Actual196SourceNineE8ThirdTwelvePZeroCertificate
