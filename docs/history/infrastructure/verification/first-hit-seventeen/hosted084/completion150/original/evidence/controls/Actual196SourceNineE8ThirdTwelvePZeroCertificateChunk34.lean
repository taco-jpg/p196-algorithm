import P196.Actual196SourceNineE8ThirdTwelvePZeroFramework

/-!
Bounded exact saved-graph certificate, chunk 34.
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

private theorem node1088 : PZeroAncestorDead [1,13,6,6,10,16,7] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1089 : PZeroAncestorDead [3,6,13,13,1,13,15] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,13,1,13,15] = [[1,13,6,6,10,16,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1088

private theorem node1090 : PZeroAncestorDead [6,13,7,7,4,7,12] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,7,4,7,12] = [[3,6,13,13,1,13,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1089

private theorem node1091 : PZeroAncestorDead [13,6,15,14,8,15,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,14,8,15,5] = [[6,13,7,7,4,7,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1090

private theorem node1092 : PZeroAncestorDead [1,13,6,6,10,16,8] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1093 : PZeroAncestorDead [3,6,13,13,1,13,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,13,1,13,18] = [[1,13,6,6,10,16,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1092

private theorem node1094 : PZeroAncestorDead [6,13,7,7,4,7,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,7,4,7,17] = [[3,6,13,13,1,13,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1093

private theorem node1095 : PZeroAncestorDead [13,6,15,14,8,15,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,14,8,15,14] = [[6,13,7,7,4,7,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1094

private theorem node1096 : PZeroAncestorDead [1,13,6,6,11,17,14] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1097 : PZeroAncestorDead [3,6,13,13,3,16,10] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,13,3,16,10] = [[1,13,6,6,11,17,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1096

private theorem node1098 : PZeroAncestorDead [6,13,7,7,8,13,2] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,7,8,13,2] = [[3,6,13,13,3,16,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1097

private theorem node1099 : PZeroAncestorDead [13,6,15,14,17,6,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,14,17,6,5] = [[6,13,7,7,8,13,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1098

private theorem node1100 : PZeroAncestorDead [1,13,6,6,11,17,15] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1101 : PZeroAncestorDead [3,6,13,13,3,16,12] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,13,3,16,12] = [[1,13,6,6,11,17,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1100

private theorem node1102 : PZeroAncestorDead [6,13,7,7,8,13,6] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,7,8,13,6] = [[3,6,13,13,3,16,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1101

private theorem node1103 : PZeroAncestorDead [13,6,15,14,17,6,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,14,17,6,14] = [[6,13,7,7,8,13,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1102

private theorem node1104 : PZeroAncestorDead [1,13,6,6,11,18,17] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1105 : PZeroAncestorDead [3,6,13,13,3,18,15] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,13,3,18,15] = [[1,13,6,6,11,18,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1104

private theorem node1106 : PZeroAncestorDead [6,13,7,7,8,17,12] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,7,8,17,12] = [[3,6,13,13,3,18,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1105

private theorem node1107 : PZeroAncestorDead [13,6,15,14,17,15,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,14,17,15,5] = [[6,13,7,7,8,17,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1106

private theorem node1108 : PZeroAncestorDead [1,13,6,6,11,18,18] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1109 : PZeroAncestorDead [3,6,13,13,3,18,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,13,3,18,17] = [[1,13,6,6,11,18,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1108

private theorem node1110 : PZeroAncestorDead [6,13,7,7,8,17,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,7,8,17,16] = [[3,6,13,13,3,18,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1109

private theorem node1111 : PZeroAncestorDead [13,6,15,14,17,15,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,14,17,15,14] = [[6,13,7,7,8,17,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1110

private theorem node1112 : PZeroAncestorDead [3,8,16,5,11,16,0] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1113 : PZeroAncestorDead [6,17,12,12,3,13,2] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,12,3,13,2] = [[3,8,16,5,11,16,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1112

private theorem node1114 : PZeroAncestorDead [13,15,6,5,8,6,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,5,8,6,5] = [[6,17,12,12,3,13,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1113

private theorem node1115 : PZeroAncestorDead [3,8,16,5,11,16,2] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1116 : PZeroAncestorDead [6,17,12,12,3,13,6] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,12,3,13,6] = [[3,8,16,5,11,16,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1115

private theorem node1117 : PZeroAncestorDead [13,15,6,5,8,6,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,5,8,6,14] = [[6,17,12,12,3,13,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1116

private theorem node1118 : PZeroAncestorDead [3,8,16,5,11,18,5] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1119 : PZeroAncestorDead [6,17,12,12,3,17,12] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,12,3,17,12] = [[3,8,16,5,11,18,5]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1118

theorem pzero_chunk34_certificate :
    PZeroAncestorDead [1,13,6,6,10,16,7] ∧
    PZeroAncestorDead [3,6,13,13,1,13,15] ∧
    PZeroAncestorDead [6,13,7,7,4,7,12] ∧
    PZeroAncestorDead [13,6,15,14,8,15,5] ∧
    PZeroAncestorDead [1,13,6,6,10,16,8] ∧
    PZeroAncestorDead [3,6,13,13,1,13,18] ∧
    PZeroAncestorDead [6,13,7,7,4,7,17] ∧
    PZeroAncestorDead [13,6,15,14,8,15,14] ∧
    PZeroAncestorDead [1,13,6,6,11,17,14] ∧
    PZeroAncestorDead [3,6,13,13,3,16,10] ∧
    PZeroAncestorDead [6,13,7,7,8,13,2] ∧
    PZeroAncestorDead [13,6,15,14,17,6,5] ∧
    PZeroAncestorDead [1,13,6,6,11,17,15] ∧
    PZeroAncestorDead [3,6,13,13,3,16,12] ∧
    PZeroAncestorDead [6,13,7,7,8,13,6] ∧
    PZeroAncestorDead [13,6,15,14,17,6,14] ∧
    PZeroAncestorDead [1,13,6,6,11,18,17] ∧
    PZeroAncestorDead [3,6,13,13,3,18,15] ∧
    PZeroAncestorDead [6,13,7,7,8,17,12] ∧
    PZeroAncestorDead [13,6,15,14,17,15,5] ∧
    PZeroAncestorDead [1,13,6,6,11,18,18] ∧
    PZeroAncestorDead [3,6,13,13,3,18,17] ∧
    PZeroAncestorDead [6,13,7,7,8,17,16] ∧
    PZeroAncestorDead [13,6,15,14,17,15,14] ∧
    PZeroAncestorDead [3,8,16,5,11,16,0] ∧
    PZeroAncestorDead [6,17,12,12,3,13,2] ∧
    PZeroAncestorDead [13,15,6,5,8,6,5] ∧
    PZeroAncestorDead [3,8,16,5,11,16,2] ∧
    PZeroAncestorDead [6,17,12,12,3,13,6] ∧
    PZeroAncestorDead [13,15,6,5,8,6,14] ∧
    PZeroAncestorDead [3,8,16,5,11,18,5] ∧
    PZeroAncestorDead [6,17,12,12,3,17,12] := by
  exact ⟨node1088,node1089,node1090,node1091,node1092,node1093,node1094,node1095,node1096,node1097,node1098,node1099,node1100,node1101,node1102,node1103,node1104,node1105,node1106,node1107,node1108,node1109,node1110,node1111,node1112,node1113,node1114,node1115,node1116,node1117,node1118,node1119⟩

#print axioms pzero_chunk34_certificate

end Actual196SourceNineE8ThirdTwelvePZeroCertificate
