import P196.Actual196SourceNineE8ThirdTwelvePZeroFramework
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk23
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk24
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk25
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk26

/-!
Bounded exact saved-graph certificate, chunk 27.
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

private theorem node0864 : PZeroAncestorDead [6,4,16,14,15,9,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,14,15,9,7] = [[3,2,8,7,7,9,13],[3,2,8,7,7,14,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact pzero_chunk26_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk26_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem node0865 : PZeroAncestorDead [12,9,13,10,11,9,15] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,10,11,9,15] = [[6,4,16,14,15,4,7],[6,4,16,14,15,9,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact pzero_chunk26_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact node0864

private theorem node0866 : PZeroAncestorDead [3,3,4,5,3,2,6] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,3,4,5,3,2,6] = [[1,11,11,12,1,1,3],[12,0,4,1,2,0,6],[12,0,4,1,2,0,15],[12,0,4,1,11,0,6],[12,0,4,1,11,0,15],[12,0,4,1,11,9,15],[12,0,4,10,2,0,6],[12,0,4,10,2,0,15],[12,0,4,10,11,0,6],[12,0,4,10,11,0,15],[12,0,4,10,11,9,15],[12,0,13,1,2,0,6],[12,0,13,1,2,0,15],[12,0,13,1,11,0,6],[12,0,13,1,11,0,15],[12,0,13,1,11,9,15],[12,0,13,10,2,0,6],[12,0,13,10,2,0,15],[12,0,13,10,11,0,6],[12,0,13,10,11,0,15],[12,0,13,10,11,9,15],[12,9,13,1,2,0,6],[12,9,13,1,2,0,15],[12,9,13,1,11,0,6],[12,9,13,1,11,0,15],[12,9,13,1,11,9,15],[12,9,13,10,2,0,6],[12,9,13,10,2,0,15],[12,9,13,10,11,0,6],[12,9,13,10,11,0,15],[12,9,13,10,11,9,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pzero_chunk23_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk23_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk23_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk23_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk24_certificate.1
    · exact pzero_chunk24_certificate.2.2.2.2.1
    · exact pzero_chunk24_certificate.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk24_certificate.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk24_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk24_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk24_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk24_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    · exact pzero_chunk25_certificate.2.2.2.1
    · exact pzero_chunk25_certificate.2.2.2.2.1
    · exact pzero_chunk25_certificate.2.2.2.2.2.1
    · exact pzero_chunk25_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk25_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk25_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk25_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk26_certificate.1
    · exact pzero_chunk26_certificate.2.2.2.2.1
    · exact pzero_chunk26_certificate.2.2.2.2.2.2.2.1
    · exact pzero_chunk26_certificate.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk26_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk26_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk26_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk26_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk26_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk26_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk26_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact node0865

private theorem node0867 : PZeroAncestorDead [6,6,8,10,6,4,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,6,8,10,6,4,13] = [[3,3,4,5,3,2,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0866

private theorem node0868 : PZeroAncestorDead [12,12,17,0,13,9,6] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,12,17,0,13,9,6] = [[6,6,8,10,6,4,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0867

private theorem node0869 : PZeroAncestorDead [1,11,11,11,18,12,15] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0870 : PZeroAncestorDead [3,3,4,4,18,6,11] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,3,4,4,18,6,11] = [[1,11,11,11,18,12,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0869

private theorem node0871 : PZeroAncestorDead [6,6,8,9,16,14,2] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,6,8,9,16,14,2] = [[3,3,4,4,18,6,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0870

private theorem node0872 : PZeroAncestorDead [1,11,11,13,3,11,0] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0873 : PZeroAncestorDead [3,3,4,7,8,2,1] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,3,4,7,8,2,1] = [[1,11,11,13,3,11,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0872

private theorem node0874 : PZeroAncestorDead [6,6,8,14,16,4,3] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,6,8,14,16,4,3] = [[3,3,4,7,8,2,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0873

private theorem node0875 : PZeroAncestorDead [1,11,11,13,3,12,5] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0876 : PZeroAncestorDead [1,10,0,0,9,5,9] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0877 : PZeroAncestorDead [1,10,0,0,9,5,14] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0878 : PZeroAncestorDead [3,0,1,0,18,11,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,1,0,18,11,9] = [[1,10,0,0,9,5,9],[1,10,0,0,9,5,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0876
    · exact node0877

private theorem node0879 : PZeroAncestorDead [6,0,2,1,17,4,0] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,2,1,17,4,0] = [[3,0,1,0,18,11,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0878

private theorem node0880 : PZeroAncestorDead [6,0,2,1,17,9,0] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,2,1,17,9,0] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0881 : PZeroAncestorDead [12,0,4,3,14,9,1] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,4,3,14,9,1] = [[6,0,2,1,17,4,0],[6,0,2,1,17,9,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0879
    · exact node0880

private theorem node0882 : PZeroAncestorDead [1,10,0,1,11,15,11] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0883 : PZeroAncestorDead [3,0,1,3,3,12,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,1,3,3,12,4] = [[1,10,0,1,11,15,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0882

private theorem node0884 : PZeroAncestorDead [6,0,2,6,7,4,10] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,2,6,7,4,10] = [[3,0,1,3,3,12,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0883

private theorem node0885 : PZeroAncestorDead [12,0,4,12,14,9,1] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,4,12,14,9,1] = [[6,0,2,6,7,4,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0884

private theorem node0886 : PZeroAncestorDead [3,0,3,5,18,6,10] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,5,18,6,10] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0887 : PZeroAncestorDead [6,0,6,11,16,14,0] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,11,16,14,0] = [[3,0,3,5,18,6,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0886

private theorem node0888 : PZeroAncestorDead [12,0,13,3,14,9,1] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,3,14,9,1] = [[6,0,6,11,16,14,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0887

private theorem node0889 : PZeroAncestorDead [1,10,1,4,1,12,7] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0890 : PZeroAncestorDead [3,0,3,8,3,4,15] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,8,3,4,15] = [[1,10,1,4,1,12,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0889

private theorem node0891 : PZeroAncestorDead [6,0,6,16,6,9,10] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,16,6,9,10] = [[3,0,3,8,3,4,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0890

private theorem node0892 : PZeroAncestorDead [1,10,1,4,1,13,12] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0893 : PZeroAncestorDead [3,0,3,8,3,7,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,8,3,7,5] = [[1,10,1,4,1,13,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0892

private theorem node0894 : PZeroAncestorDead [6,0,6,16,6,14,10] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,16,6,14,10] = [[3,0,3,8,3,7,5]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0893

private theorem node0895 : PZeroAncestorDead [12,0,13,12,14,9,1] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,12,14,9,1] = [[6,0,6,16,6,9,10],[6,0,6,16,6,14,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0891
    · exact node0894

theorem pzero_chunk27_certificate :
    PZeroAncestorDead [6,4,16,14,15,9,7] ∧
    PZeroAncestorDead [12,9,13,10,11,9,15] ∧
    PZeroAncestorDead [3,3,4,5,3,2,6] ∧
    PZeroAncestorDead [6,6,8,10,6,4,13] ∧
    PZeroAncestorDead [12,12,17,0,13,9,6] ∧
    PZeroAncestorDead [1,11,11,11,18,12,15] ∧
    PZeroAncestorDead [3,3,4,4,18,6,11] ∧
    PZeroAncestorDead [6,6,8,9,16,14,2] ∧
    PZeroAncestorDead [1,11,11,13,3,11,0] ∧
    PZeroAncestorDead [3,3,4,7,8,2,1] ∧
    PZeroAncestorDead [6,6,8,14,16,4,3] ∧
    PZeroAncestorDead [1,11,11,13,3,12,5] ∧
    PZeroAncestorDead [1,10,0,0,9,5,9] ∧
    PZeroAncestorDead [1,10,0,0,9,5,14] ∧
    PZeroAncestorDead [3,0,1,0,18,11,9] ∧
    PZeroAncestorDead [6,0,2,1,17,4,0] ∧
    PZeroAncestorDead [6,0,2,1,17,9,0] ∧
    PZeroAncestorDead [12,0,4,3,14,9,1] ∧
    PZeroAncestorDead [1,10,0,1,11,15,11] ∧
    PZeroAncestorDead [3,0,1,3,3,12,4] ∧
    PZeroAncestorDead [6,0,2,6,7,4,10] ∧
    PZeroAncestorDead [12,0,4,12,14,9,1] ∧
    PZeroAncestorDead [3,0,3,5,18,6,10] ∧
    PZeroAncestorDead [6,0,6,11,16,14,0] ∧
    PZeroAncestorDead [12,0,13,3,14,9,1] ∧
    PZeroAncestorDead [1,10,1,4,1,12,7] ∧
    PZeroAncestorDead [3,0,3,8,3,4,15] ∧
    PZeroAncestorDead [6,0,6,16,6,9,10] ∧
    PZeroAncestorDead [1,10,1,4,1,13,12] ∧
    PZeroAncestorDead [3,0,3,8,3,7,5] ∧
    PZeroAncestorDead [6,0,6,16,6,14,10] ∧
    PZeroAncestorDead [12,0,13,12,14,9,1] := by
  exact ⟨node0864,node0865,node0866,node0867,node0868,node0869,node0870,node0871,node0872,node0873,node0874,node0875,node0876,node0877,node0878,node0879,node0880,node0881,node0882,node0883,node0884,node0885,node0886,node0887,node0888,node0889,node0890,node0891,node0892,node0893,node0894,node0895⟩

#print axioms pzero_chunk27_certificate

end Actual196SourceNineE8ThirdTwelvePZeroCertificate
