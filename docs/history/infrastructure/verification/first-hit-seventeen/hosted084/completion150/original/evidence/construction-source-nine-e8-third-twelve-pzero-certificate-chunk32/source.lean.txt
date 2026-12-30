import P196.Actual196SourceNineE8ThirdTwelvePZeroFramework
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk28
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk29
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk31

/-!
Bounded exact saved-graph certificate, chunk 32.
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

private theorem node1024 : PZeroAncestorDead [3,17,8,11,4,8,9] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1025 : PZeroAncestorDead [3,17,8,11,4,8,14] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1026 : PZeroAncestorDead [3,17,8,11,9,8,4] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1027 : PZeroAncestorDead [7,14,18,2,9,17,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,14,18,2,9,17,9] = [[3,17,8,11,4,8,9],[3,17,8,11,4,8,14],[3,17,8,11,9,8,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact node1024
    · exact node1025
    · exact node1026

private theorem node1028 : PZeroAncestorDead [3,17,8,11,6,18,6] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1029 : PZeroAncestorDead [7,14,18,2,14,16,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,14,18,2,14,16,14] = [[3,17,8,11,6,18,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1028

private theorem node1030 : PZeroAncestorDead [15,9,17,6,9,14,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,9,17,6,9,14,9] = [[7,9,18,12,14,6,9],[7,9,18,12,14,6,14],[7,14,18,2,9,17,4],[7,14,18,2,9,17,9],[7,14,18,2,14,16,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact pzero_chunk31_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk31_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk31_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    · exact node1027
    · exact node1029

private theorem node1031 : PZeroAncestorDead [6,6,8,14,16,4,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,6,8,14,16,4,4] = [[3,3,4,7,8,2,2],[15,0,8,6,9,14,9],[15,0,17,6,9,14,9],[15,9,17,6,9,14,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact pzero_chunk31_certificate.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk31_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk31_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact node1030

private theorem node1032 : PZeroAncestorDead [3,15,1,6,9,9,13] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1033 : PZeroAncestorDead [7,10,3,13,9,9,6] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,3,13,9,9,6] = [[3,15,1,6,9,9,13],[3,15,1,6,9,14,12],[3,15,1,6,14,14,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact node1032
    · exact pzero_chunk28_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk28_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1034 : PZeroAncestorDead [15,0,8,6,9,9,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,8,6,9,9,13] = [[7,10,3,13,4,4,16],[7,10,3,13,9,4,6],[7,10,3,13,9,9,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact pzero_chunk28_certificate.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk28_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact node1033

private theorem node1035 : PZeroAncestorDead [7,10,8,3,4,14,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,8,3,4,14,16] = [[3,15,3,11,11,16,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk28_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1036 : PZeroAncestorDead [15,0,17,6,9,9,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,17,6,9,9,13] = [[7,10,8,3,4,9,16],[7,10,8,3,4,14,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact pzero_chunk28_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact node1035

private theorem node1037 : PZeroAncestorDead [7,9,18,12,14,9,6] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,9,18,12,14,9,6] = [[3,14,18,15,16,14,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk28_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1038 : PZeroAncestorDead [3,17,8,11,4,7,8] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1039 : PZeroAncestorDead [3,17,8,11,9,6,18] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1040 : PZeroAncestorDead [7,14,18,2,9,14,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,14,18,2,9,14,16] = [[3,17,8,11,4,7,8],[3,17,8,11,9,6,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node1038
    · exact node1039

private theorem node1041 : PZeroAncestorDead [7,14,18,2,14,14,6] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,14,18,2,14,14,6] = [[3,17,8,11,6,17,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk29_certificate.2.2.2.2.1

private theorem node1042 : PZeroAncestorDead [15,9,17,6,9,9,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,9,17,6,9,9,13] = [[7,9,18,12,14,4,6],[7,9,18,12,14,9,6],[7,14,18,2,9,9,16],[7,14,18,2,9,14,16],[7,14,18,2,14,14,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact pzero_chunk28_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact node1037
    · exact pzero_chunk29_certificate.1
    · exact node1040
    · exact node1041

private theorem node1043 : PZeroAncestorDead [6,6,8,14,16,9,3] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,6,8,14,16,9,3] = [[3,3,4,7,8,4,11],[15,0,8,6,9,9,13],[15,0,17,6,9,9,13],[15,9,17,6,9,9,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact pzero_chunk28_certificate.2.2.2.2.2.2.2.2.2.1
    · exact node1034
    · exact node1036
    · exact node1042

private theorem node1044 : PZeroAncestorDead [12,12,17,9,13,9,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,12,17,9,13,9,8] = [[6,6,8,9,16,14,3],[6,6,8,14,16,4,4],[6,6,8,14,16,9,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact pzero_chunk31_certificate.2.2.2.2.2.2.2.1
    · exact node1031
    · exact node1043

private theorem node1045 : PZeroAncestorDead [3,6,11,8,4,3,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,11,8,4,3,18] = [[12,3,8,0,13,9,8],[12,3,17,0,13,9,8],[12,3,17,9,13,9,8],[12,12,8,0,13,9,8],[12,12,17,0,13,9,8],[12,12,17,9,13,9,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pzero_chunk29_certificate.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk29_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk29_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk29_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk31_certificate.2.2.2.2.2.2.1
    · exact node1044

private theorem node1046 : PZeroAncestorDead [6,13,2,17,8,7,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,17,8,7,17] = [[3,6,11,8,4,3,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1045

private theorem node1047 : PZeroAncestorDead [13,6,6,14,17,15,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,14,17,15,14] = [[6,13,2,17,8,7,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1046

private theorem node1048 : PZeroAncestorDead [1,13,6,5,8,5,7] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1049 : PZeroAncestorDead [3,6,13,10,16,10,15] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,10,16,10,15] = [[1,13,6,5,8,5,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1048

private theorem node1050 : PZeroAncestorDead [6,13,7,2,14,2,12] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,2,14,2,12] = [[3,6,13,10,16,10,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1049

private theorem node1051 : PZeroAncestorDead [13,6,15,5,8,6,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,5,8,6,5] = [[6,13,7,2,14,2,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1050

private theorem node1052 : PZeroAncestorDead [1,13,6,5,8,5,9] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1053 : PZeroAncestorDead [3,6,13,10,16,10,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,10,16,10,18] = [[1,13,6,5,8,5,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1052

private theorem node1054 : PZeroAncestorDead [6,13,7,2,14,2,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,2,14,2,17] = [[3,6,13,10,16,10,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1053

private theorem node1055 : PZeroAncestorDead [13,6,15,5,8,6,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,5,8,6,14] = [[6,13,7,2,14,2,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1054

theorem pzero_chunk32_certificate :
    PZeroAncestorDead [3,17,8,11,4,8,9] ∧
    PZeroAncestorDead [3,17,8,11,4,8,14] ∧
    PZeroAncestorDead [3,17,8,11,9,8,4] ∧
    PZeroAncestorDead [7,14,18,2,9,17,9] ∧
    PZeroAncestorDead [3,17,8,11,6,18,6] ∧
    PZeroAncestorDead [7,14,18,2,14,16,14] ∧
    PZeroAncestorDead [15,9,17,6,9,14,9] ∧
    PZeroAncestorDead [6,6,8,14,16,4,4] ∧
    PZeroAncestorDead [3,15,1,6,9,9,13] ∧
    PZeroAncestorDead [7,10,3,13,9,9,6] ∧
    PZeroAncestorDead [15,0,8,6,9,9,13] ∧
    PZeroAncestorDead [7,10,8,3,4,14,16] ∧
    PZeroAncestorDead [15,0,17,6,9,9,13] ∧
    PZeroAncestorDead [7,9,18,12,14,9,6] ∧
    PZeroAncestorDead [3,17,8,11,4,7,8] ∧
    PZeroAncestorDead [3,17,8,11,9,6,18] ∧
    PZeroAncestorDead [7,14,18,2,9,14,16] ∧
    PZeroAncestorDead [7,14,18,2,14,14,6] ∧
    PZeroAncestorDead [15,9,17,6,9,9,13] ∧
    PZeroAncestorDead [6,6,8,14,16,9,3] ∧
    PZeroAncestorDead [12,12,17,9,13,9,8] ∧
    PZeroAncestorDead [3,6,11,8,4,3,18] ∧
    PZeroAncestorDead [6,13,2,17,8,7,17] ∧
    PZeroAncestorDead [13,6,6,14,17,15,14] ∧
    PZeroAncestorDead [1,13,6,5,8,5,7] ∧
    PZeroAncestorDead [3,6,13,10,16,10,15] ∧
    PZeroAncestorDead [6,13,7,2,14,2,12] ∧
    PZeroAncestorDead [13,6,15,5,8,6,5] ∧
    PZeroAncestorDead [1,13,6,5,8,5,9] ∧
    PZeroAncestorDead [3,6,13,10,16,10,18] ∧
    PZeroAncestorDead [6,13,7,2,14,2,17] ∧
    PZeroAncestorDead [13,6,15,5,8,6,14] := by
  exact ⟨node1024,node1025,node1026,node1027,node1028,node1029,node1030,node1031,node1032,node1033,node1034,node1035,node1036,node1037,node1038,node1039,node1040,node1041,node1042,node1043,node1044,node1045,node1046,node1047,node1048,node1049,node1050,node1051,node1052,node1053,node1054,node1055⟩

#print axioms pzero_chunk32_certificate

end Actual196SourceNineE8ThirdTwelvePZeroCertificate
