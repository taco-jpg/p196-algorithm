import P196.Actual196SourceNineE8ThirdTwelvePZeroFramework

/-!
Bounded exact saved-graph certificate, chunk 33.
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

private theorem node1056 : PZeroAncestorDead [1,13,6,5,8,6,10] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1057 : PZeroAncestorDead [3,6,13,10,16,13,0] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,10,16,13,0] = [[1,13,6,5,8,6,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1056

private theorem node1058 : PZeroAncestorDead [6,13,7,2,14,7,2] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,2,14,7,2] = [[3,6,13,10,16,13,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1057

private theorem node1059 : PZeroAncestorDead [13,6,15,5,8,15,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,5,8,15,5] = [[6,13,7,2,14,7,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1058

private theorem node1060 : PZeroAncestorDead [1,13,6,5,8,6,11] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1061 : PZeroAncestorDead [3,6,13,10,16,13,3] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,10,16,13,3] = [[1,13,6,5,8,6,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1060

private theorem node1062 : PZeroAncestorDead [6,13,7,2,14,7,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,2,14,7,7] = [[3,6,13,10,16,13,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1061

private theorem node1063 : PZeroAncestorDead [13,6,15,5,8,15,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,5,8,15,14] = [[6,13,7,2,14,7,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1062

private theorem node1064 : PZeroAncestorDead [1,13,6,5,9,7,17] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1065 : PZeroAncestorDead [3,6,13,10,18,15,15] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,10,18,15,15] = [[1,13,6,5,9,7,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1064

private theorem node1066 : PZeroAncestorDead [6,13,7,2,18,12,12] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,2,18,12,12] = [[3,6,13,10,18,15,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1065

private theorem node1067 : PZeroAncestorDead [13,6,15,5,17,6,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,5,17,6,5] = [[6,13,7,2,18,12,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1066

private theorem node1068 : PZeroAncestorDead [1,13,6,5,9,7,18] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1069 : PZeroAncestorDead [3,6,13,10,18,15,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,10,18,15,17] = [[1,13,6,5,9,7,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1068

private theorem node1070 : PZeroAncestorDead [6,13,7,2,18,12,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,2,18,12,16] = [[3,6,13,10,18,15,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1069

private theorem node1071 : PZeroAncestorDead [13,6,15,5,17,6,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,5,17,6,14] = [[6,13,7,2,18,12,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1070

private theorem node1072 : PZeroAncestorDead [1,13,6,5,9,9,0] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1073 : PZeroAncestorDead [3,6,13,10,18,18,0] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,10,18,18,0] = [[1,13,6,5,9,9,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1072

private theorem node1074 : PZeroAncestorDead [6,13,7,2,18,17,2] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,2,18,17,2] = [[3,6,13,10,18,18,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1073

private theorem node1075 : PZeroAncestorDead [13,6,15,5,17,15,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,5,17,15,5] = [[6,13,7,2,18,17,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1074

private theorem node1076 : PZeroAncestorDead [1,13,6,5,9,9,1] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1077 : PZeroAncestorDead [3,6,13,10,18,18,2] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,10,18,18,2] = [[1,13,6,5,9,9,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1076

private theorem node1078 : PZeroAncestorDead [6,13,7,2,18,17,6] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,2,18,17,6] = [[3,6,13,10,18,18,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1077

private theorem node1079 : PZeroAncestorDead [13,6,15,5,17,15,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,5,17,15,14] = [[6,13,7,2,18,17,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1078

private theorem node1080 : PZeroAncestorDead [1,13,6,6,10,15,4] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1081 : PZeroAncestorDead [3,6,13,13,1,11,10] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,13,1,11,10] = [[1,13,6,6,10,15,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1080

private theorem node1082 : PZeroAncestorDead [6,13,7,7,4,3,2] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,7,4,3,2] = [[3,6,13,13,1,11,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1081

private theorem node1083 : PZeroAncestorDead [13,6,15,14,8,6,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,14,8,6,5] = [[6,13,7,7,4,3,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1082

private theorem node1084 : PZeroAncestorDead [1,13,6,6,10,15,6] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1085 : PZeroAncestorDead [3,6,13,13,1,11,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,13,1,11,13] = [[1,13,6,6,10,15,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1084

private theorem node1086 : PZeroAncestorDead [6,13,7,7,4,3,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,7,4,3,7] = [[3,6,13,13,1,11,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1085

private theorem node1087 : PZeroAncestorDead [13,6,15,14,8,6,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,14,8,6,14] = [[6,13,7,7,4,3,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1086

theorem pzero_chunk33_certificate :
    PZeroAncestorDead [1,13,6,5,8,6,10] ∧
    PZeroAncestorDead [3,6,13,10,16,13,0] ∧
    PZeroAncestorDead [6,13,7,2,14,7,2] ∧
    PZeroAncestorDead [13,6,15,5,8,15,5] ∧
    PZeroAncestorDead [1,13,6,5,8,6,11] ∧
    PZeroAncestorDead [3,6,13,10,16,13,3] ∧
    PZeroAncestorDead [6,13,7,2,14,7,7] ∧
    PZeroAncestorDead [13,6,15,5,8,15,14] ∧
    PZeroAncestorDead [1,13,6,5,9,7,17] ∧
    PZeroAncestorDead [3,6,13,10,18,15,15] ∧
    PZeroAncestorDead [6,13,7,2,18,12,12] ∧
    PZeroAncestorDead [13,6,15,5,17,6,5] ∧
    PZeroAncestorDead [1,13,6,5,9,7,18] ∧
    PZeroAncestorDead [3,6,13,10,18,15,17] ∧
    PZeroAncestorDead [6,13,7,2,18,12,16] ∧
    PZeroAncestorDead [13,6,15,5,17,6,14] ∧
    PZeroAncestorDead [1,13,6,5,9,9,0] ∧
    PZeroAncestorDead [3,6,13,10,18,18,0] ∧
    PZeroAncestorDead [6,13,7,2,18,17,2] ∧
    PZeroAncestorDead [13,6,15,5,17,15,5] ∧
    PZeroAncestorDead [1,13,6,5,9,9,1] ∧
    PZeroAncestorDead [3,6,13,10,18,18,2] ∧
    PZeroAncestorDead [6,13,7,2,18,17,6] ∧
    PZeroAncestorDead [13,6,15,5,17,15,14] ∧
    PZeroAncestorDead [1,13,6,6,10,15,4] ∧
    PZeroAncestorDead [3,6,13,13,1,11,10] ∧
    PZeroAncestorDead [6,13,7,7,4,3,2] ∧
    PZeroAncestorDead [13,6,15,14,8,6,5] ∧
    PZeroAncestorDead [1,13,6,6,10,15,6] ∧
    PZeroAncestorDead [3,6,13,13,1,11,13] ∧
    PZeroAncestorDead [6,13,7,7,4,3,7] ∧
    PZeroAncestorDead [13,6,15,14,8,6,14] := by
  exact ⟨node1056,node1057,node1058,node1059,node1060,node1061,node1062,node1063,node1064,node1065,node1066,node1067,node1068,node1069,node1070,node1071,node1072,node1073,node1074,node1075,node1076,node1077,node1078,node1079,node1080,node1081,node1082,node1083,node1084,node1085,node1086,node1087⟩

#print axioms pzero_chunk33_certificate

end Actual196SourceNineE8ThirdTwelvePZeroCertificate
