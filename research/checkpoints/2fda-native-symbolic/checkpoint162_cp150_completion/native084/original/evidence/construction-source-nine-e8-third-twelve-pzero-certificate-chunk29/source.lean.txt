import P196.Actual196SourceNineE8ThirdTwelvePZeroFramework
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk23
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk24
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk27
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk28

/-!
Bounded exact saved-graph certificate, chunk 29.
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

private theorem node0928 : PZeroAncestorDead [7,14,18,2,9,9,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,14,18,2,9,9,16] = [[3,17,8,11,4,4,18],[3,17,8,11,9,4,8],[3,17,8,11,9,9,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact pzero_chunk28_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk28_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk28_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem node0929 : PZeroAncestorDead [3,17,8,11,4,7,7] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0930 : PZeroAncestorDead [3,17,8,11,9,6,17] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0931 : PZeroAncestorDead [7,14,18,2,9,14,15] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,14,18,2,9,14,15] = [[3,17,8,11,4,7,7],[3,17,8,11,9,6,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0929
    · exact node0930

private theorem node0932 : PZeroAncestorDead [3,17,8,11,6,17,2] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0933 : PZeroAncestorDead [7,14,18,2,14,14,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,14,18,2,14,14,5] = [[3,17,8,11,6,17,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0932

private theorem node0934 : PZeroAncestorDead [15,9,17,6,9,9,12] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,9,17,6,9,9,12] = [[7,9,18,12,14,4,6],[7,9,18,12,14,9,5],[7,14,18,2,9,9,16],[7,14,18,2,9,14,15],[7,14,18,2,14,14,5]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact pzero_chunk28_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk28_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact node0928
    · exact node0931
    · exact node0933

private theorem node0935 : PZeroAncestorDead [6,6,8,14,16,9,2] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,6,8,14,16,9,2] = [[3,3,4,7,8,4,11],[15,0,8,6,9,9,12],[15,0,17,6,9,9,12],[15,9,17,6,9,9,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact pzero_chunk28_certificate.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk28_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk28_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact node0934

private theorem node0936 : PZeroAncestorDead [12,12,17,9,13,9,6] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,12,17,9,13,9,6] = [[6,6,8,9,16,14,2],[6,6,8,14,16,4,3],[6,6,8,14,16,9,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact pzero_chunk27_certificate.2.2.2.2.2.2.2.1
    · exact pzero_chunk27_certificate.2.2.2.2.2.2.2.2.2.2.1
    · exact node0935

private theorem node0937 : PZeroAncestorDead [3,6,11,8,4,3,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,11,8,4,3,16] = [[1,13,5,4,2,1,18],[12,3,8,0,13,9,6],[12,3,17,0,13,9,6],[12,3,17,9,13,9,6],[12,12,8,0,13,9,6],[12,12,17,0,13,9,6],[12,12,17,9,13,9,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pzero_chunk23_certificate.2.2.2.1
    · exact pzero_chunk23_certificate.2.2.2.2.1
    · exact pzero_chunk23_certificate.2.2.2.2.2.2.2.1
    · exact pzero_chunk23_certificate.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk23_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk27_certificate.2.2.2.2.1
    · exact node0936

private theorem node0938 : PZeroAncestorDead [6,13,2,17,8,7,12] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,17,8,7,12] = [[3,6,11,8,4,3,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0937

private theorem node0939 : PZeroAncestorDead [13,6,6,14,17,15,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,14,17,15,5] = [[6,13,2,17,8,7,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0938

private theorem node0940 : PZeroAncestorDead [12,3,8,0,13,9,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,3,8,0,13,9,8] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0941 : PZeroAncestorDead [6,1,18,9,16,4,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,1,18,9,16,4,4] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0942 : PZeroAncestorDead [6,1,18,9,16,9,3] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,1,18,9,16,9,3] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0943 : PZeroAncestorDead [12,3,17,0,13,9,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,3,17,0,13,9,8] = [[6,1,18,9,16,4,4],[6,1,18,9,16,9,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0941
    · exact node0942

private theorem node0944 : PZeroAncestorDead [6,1,18,14,6,4,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,1,18,14,6,4,14] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0945 : PZeroAncestorDead [12,3,17,9,13,9,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,3,17,9,13,9,8] = [[6,1,18,14,6,4,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0944

private theorem node0946 : PZeroAncestorDead [3,3,2,0,3,4,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,3,2,0,3,4,17] = [[1,11,10,9,11,1,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk23_certificate.2.2.2.2.2.2.2.2.2.2.1

private theorem node0947 : PZeroAncestorDead [6,6,4,0,6,9,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,6,4,0,6,9,14] = [[3,3,2,0,3,4,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0946

private theorem node0948 : PZeroAncestorDead [6,6,4,0,6,14,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,6,4,0,6,14,13] = [[3,3,2,0,3,7,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk23_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node0949 : PZeroAncestorDead [12,12,8,0,13,9,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,12,8,0,13,9,8] = [[6,6,4,0,6,9,14],[6,6,4,0,6,14,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0947
    · exact node0948

private theorem node0950 : PZeroAncestorDead [12,0,4,1,2,0,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,4,1,2,0,7] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0951 : PZeroAncestorDead [12,0,4,1,2,0,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,4,1,2,0,16] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0952 : PZeroAncestorDead [3,0,1,0,7,14,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,1,0,7,14,16] = [[1,10,0,0,3,17,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk23_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node0953 : PZeroAncestorDead [6,0,2,0,15,9,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,2,0,15,9,13] = [[3,0,1,0,7,9,16],[3,0,1,0,7,14,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact pzero_chunk23_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact node0952

private theorem node0954 : PZeroAncestorDead [12,0,4,1,11,0,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,4,1,11,0,7] = [[6,0,2,0,15,9,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0953

private theorem node0955 : PZeroAncestorDead [12,0,4,1,11,0,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,4,1,11,0,16] = [[6,0,2,0,15,9,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk23_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem node0956 : PZeroAncestorDead [12,0,4,1,11,9,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,4,1,11,9,16] = [[6,0,2,0,15,14,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk24_certificate.2.2.2.1

private theorem node0957 : PZeroAncestorDead [12,0,4,10,2,0,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,4,10,2,0,7] = [[6,0,2,5,1,0,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk24_certificate.2.2.2.2.2.2.2.1

private theorem node0958 : PZeroAncestorDead [6,0,2,5,1,0,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,2,5,1,0,8] = [[3,0,1,2,10,9,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk24_certificate.2.2.2.2.2.2.2.2.2.2.1

private theorem node0959 : PZeroAncestorDead [12,0,4,10,2,0,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,4,10,2,0,16] = [[6,0,2,5,1,0,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0958

theorem pzero_chunk29_certificate :
    PZeroAncestorDead [7,14,18,2,9,9,16] ∧
    PZeroAncestorDead [3,17,8,11,4,7,7] ∧
    PZeroAncestorDead [3,17,8,11,9,6,17] ∧
    PZeroAncestorDead [7,14,18,2,9,14,15] ∧
    PZeroAncestorDead [3,17,8,11,6,17,2] ∧
    PZeroAncestorDead [7,14,18,2,14,14,5] ∧
    PZeroAncestorDead [15,9,17,6,9,9,12] ∧
    PZeroAncestorDead [6,6,8,14,16,9,2] ∧
    PZeroAncestorDead [12,12,17,9,13,9,6] ∧
    PZeroAncestorDead [3,6,11,8,4,3,16] ∧
    PZeroAncestorDead [6,13,2,17,8,7,12] ∧
    PZeroAncestorDead [13,6,6,14,17,15,5] ∧
    PZeroAncestorDead [12,3,8,0,13,9,8] ∧
    PZeroAncestorDead [6,1,18,9,16,4,4] ∧
    PZeroAncestorDead [6,1,18,9,16,9,3] ∧
    PZeroAncestorDead [12,3,17,0,13,9,8] ∧
    PZeroAncestorDead [6,1,18,14,6,4,14] ∧
    PZeroAncestorDead [12,3,17,9,13,9,8] ∧
    PZeroAncestorDead [3,3,2,0,3,4,17] ∧
    PZeroAncestorDead [6,6,4,0,6,9,14] ∧
    PZeroAncestorDead [6,6,4,0,6,14,13] ∧
    PZeroAncestorDead [12,12,8,0,13,9,8] ∧
    PZeroAncestorDead [12,0,4,1,2,0,7] ∧
    PZeroAncestorDead [12,0,4,1,2,0,16] ∧
    PZeroAncestorDead [3,0,1,0,7,14,16] ∧
    PZeroAncestorDead [6,0,2,0,15,9,13] ∧
    PZeroAncestorDead [12,0,4,1,11,0,7] ∧
    PZeroAncestorDead [12,0,4,1,11,0,16] ∧
    PZeroAncestorDead [12,0,4,1,11,9,16] ∧
    PZeroAncestorDead [12,0,4,10,2,0,7] ∧
    PZeroAncestorDead [6,0,2,5,1,0,8] ∧
    PZeroAncestorDead [12,0,4,10,2,0,16] := by
  exact ⟨node0928,node0929,node0930,node0931,node0932,node0933,node0934,node0935,node0936,node0937,node0938,node0939,node0940,node0941,node0942,node0943,node0944,node0945,node0946,node0947,node0948,node0949,node0950,node0951,node0952,node0953,node0954,node0955,node0956,node0957,node0958,node0959⟩

#print axioms pzero_chunk29_certificate

end Actual196SourceNineE8ThirdTwelvePZeroCertificate
