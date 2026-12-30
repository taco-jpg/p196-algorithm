import P196.Actual196SourceNineE8ThirdTwelvePZeroFramework

/-!
Bounded exact saved-graph certificate, chunk 36.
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

private theorem node1152 : PZeroAncestorDead [6,17,12,16,18,7,2] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,16,18,7,2] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node1153 : PZeroAncestorDead [13,15,6,14,17,15,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,14,17,15,5] = [[6,17,12,16,18,7,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1152

private theorem node1154 : PZeroAncestorDead [6,17,12,16,18,7,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,16,18,7,7] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node1155 : PZeroAncestorDead [13,15,6,14,17,15,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,14,17,15,14] = [[6,17,12,16,18,7,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1154

private theorem node1156 : PZeroAncestorDead [3,8,18,10,11,11,0] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1157 : PZeroAncestorDead [6,17,17,2,4,3,2] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,2,4,3,2] = [[3,8,18,10,11,11,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1156

private theorem node1158 : PZeroAncestorDead [13,15,15,5,8,6,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,5,8,6,5] = [[6,17,17,2,4,3,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1157

private theorem node1159 : PZeroAncestorDead [3,8,18,10,11,11,3] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1160 : PZeroAncestorDead [6,17,17,2,4,3,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,2,4,3,7] = [[3,8,18,10,11,11,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1159

private theorem node1161 : PZeroAncestorDead [13,15,15,5,8,6,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,5,8,6,14] = [[6,17,17,2,4,3,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1160

private theorem node1162 : PZeroAncestorDead [3,8,18,10,11,13,5] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1163 : PZeroAncestorDead [6,17,17,2,4,7,12] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,2,4,7,12] = [[3,8,18,10,11,13,5]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1162

private theorem node1164 : PZeroAncestorDead [13,15,15,5,8,15,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,5,8,15,5] = [[6,17,17,2,4,7,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1163

private theorem node1165 : PZeroAncestorDead [3,8,18,10,11,13,8] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1166 : PZeroAncestorDead [6,17,17,2,4,7,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,2,4,7,17] = [[3,8,18,10,11,13,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1165

private theorem node1167 : PZeroAncestorDead [13,15,15,5,8,15,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,5,8,15,14] = [[6,17,17,2,4,7,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1166

private theorem node1168 : PZeroAncestorDead [3,8,18,10,13,16,0] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1169 : PZeroAncestorDead [6,17,17,2,8,13,2] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,2,8,13,2] = [[3,8,18,10,13,16,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1168

private theorem node1170 : PZeroAncestorDead [13,15,15,5,17,6,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,5,17,6,5] = [[6,17,17,2,8,13,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1169

private theorem node1171 : PZeroAncestorDead [3,8,18,10,13,16,2] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1172 : PZeroAncestorDead [6,17,17,2,8,13,6] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,2,8,13,6] = [[3,8,18,10,13,16,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1171

private theorem node1173 : PZeroAncestorDead [13,15,15,5,17,6,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,5,17,6,14] = [[6,17,17,2,8,13,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1172

private theorem node1174 : PZeroAncestorDead [3,8,18,10,13,18,5] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1175 : PZeroAncestorDead [6,17,17,2,8,17,12] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,2,8,17,12] = [[3,8,18,10,13,18,5]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1174

private theorem node1176 : PZeroAncestorDead [13,15,15,5,17,15,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,5,17,15,5] = [[6,17,17,2,8,17,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1175

private theorem node1177 : PZeroAncestorDead [3,8,18,10,13,18,7] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1178 : PZeroAncestorDead [6,17,17,2,8,17,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,2,8,17,16] = [[3,8,18,10,13,18,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1177

private theorem node1179 : PZeroAncestorDead [13,15,15,5,17,15,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,5,17,15,14] = [[6,17,17,2,8,17,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1178

private theorem node1180 : PZeroAncestorDead [3,8,18,12,16,10,15] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1181 : PZeroAncestorDead [6,17,17,6,14,2,12] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,6,14,2,12] = [[3,8,18,12,16,10,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1180

private theorem node1182 : PZeroAncestorDead [13,15,15,14,8,6,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,14,8,6,5] = [[6,17,17,6,14,2,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1181

private theorem node1183 : PZeroAncestorDead [3,8,18,12,16,10,18] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

theorem pzero_chunk36_certificate :
    PZeroAncestorDead [6,17,12,16,18,7,2] ∧
    PZeroAncestorDead [13,15,6,14,17,15,5] ∧
    PZeroAncestorDead [6,17,12,16,18,7,7] ∧
    PZeroAncestorDead [13,15,6,14,17,15,14] ∧
    PZeroAncestorDead [3,8,18,10,11,11,0] ∧
    PZeroAncestorDead [6,17,17,2,4,3,2] ∧
    PZeroAncestorDead [13,15,15,5,8,6,5] ∧
    PZeroAncestorDead [3,8,18,10,11,11,3] ∧
    PZeroAncestorDead [6,17,17,2,4,3,7] ∧
    PZeroAncestorDead [13,15,15,5,8,6,14] ∧
    PZeroAncestorDead [3,8,18,10,11,13,5] ∧
    PZeroAncestorDead [6,17,17,2,4,7,12] ∧
    PZeroAncestorDead [13,15,15,5,8,15,5] ∧
    PZeroAncestorDead [3,8,18,10,11,13,8] ∧
    PZeroAncestorDead [6,17,17,2,4,7,17] ∧
    PZeroAncestorDead [13,15,15,5,8,15,14] ∧
    PZeroAncestorDead [3,8,18,10,13,16,0] ∧
    PZeroAncestorDead [6,17,17,2,8,13,2] ∧
    PZeroAncestorDead [13,15,15,5,17,6,5] ∧
    PZeroAncestorDead [3,8,18,10,13,16,2] ∧
    PZeroAncestorDead [6,17,17,2,8,13,6] ∧
    PZeroAncestorDead [13,15,15,5,17,6,14] ∧
    PZeroAncestorDead [3,8,18,10,13,18,5] ∧
    PZeroAncestorDead [6,17,17,2,8,17,12] ∧
    PZeroAncestorDead [13,15,15,5,17,15,5] ∧
    PZeroAncestorDead [3,8,18,10,13,18,7] ∧
    PZeroAncestorDead [6,17,17,2,8,17,16] ∧
    PZeroAncestorDead [13,15,15,5,17,15,14] ∧
    PZeroAncestorDead [3,8,18,12,16,10,15] ∧
    PZeroAncestorDead [6,17,17,6,14,2,12] ∧
    PZeroAncestorDead [13,15,15,14,8,6,5] ∧
    PZeroAncestorDead [3,8,18,12,16,10,18] := by
  exact ⟨node1152,node1153,node1154,node1155,node1156,node1157,node1158,node1159,node1160,node1161,node1162,node1163,node1164,node1165,node1166,node1167,node1168,node1169,node1170,node1171,node1172,node1173,node1174,node1175,node1176,node1177,node1178,node1179,node1180,node1181,node1182,node1183⟩

#print axioms pzero_chunk36_certificate

end Actual196SourceNineE8ThirdTwelvePZeroCertificate
