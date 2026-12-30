import P196.Actual196SourceNineE8ThirdTwelvePZeroFramework
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk34

/-!
Bounded exact saved-graph certificate, chunk 35.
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

private theorem node1120 : PZeroAncestorDead [13,15,6,5,8,15,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,5,8,15,5] = [[6,17,12,12,3,17,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk34_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem node1121 : PZeroAncestorDead [3,8,16,5,11,18,7] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1122 : PZeroAncestorDead [6,17,12,12,3,17,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,12,3,17,16] = [[3,8,16,5,11,18,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1121

private theorem node1123 : PZeroAncestorDead [13,15,6,5,8,15,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,5,8,15,14] = [[6,17,12,12,3,17,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1122

private theorem node1124 : PZeroAncestorDead [3,8,16,5,14,1,1] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1125 : PZeroAncestorDead [6,17,12,12,8,3,2] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,12,8,3,2] = [[3,8,16,5,14,1,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1124

private theorem node1126 : PZeroAncestorDead [13,15,6,5,17,6,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,5,17,6,5] = [[6,17,12,12,8,3,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1125

private theorem node1127 : PZeroAncestorDead [3,8,16,5,14,1,3] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1128 : PZeroAncestorDead [6,17,12,12,8,3,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,12,8,3,7] = [[3,8,16,5,14,1,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1127

private theorem node1129 : PZeroAncestorDead [13,15,6,5,17,6,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,5,17,6,14] = [[6,17,12,12,8,3,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1128

private theorem node1130 : PZeroAncestorDead [3,8,16,5,14,3,6] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1131 : PZeroAncestorDead [6,17,12,12,8,7,12] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,12,8,7,12] = [[3,8,16,5,14,3,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1130

private theorem node1132 : PZeroAncestorDead [13,15,6,5,17,15,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,5,17,15,5] = [[6,17,12,12,8,7,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1131

private theorem node1133 : PZeroAncestorDead [3,8,16,5,14,3,8] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1134 : PZeroAncestorDead [6,17,12,12,8,7,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,12,8,7,17] = [[3,8,16,5,14,3,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1133

private theorem node1135 : PZeroAncestorDead [13,15,6,5,17,15,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,5,17,15,14] = [[6,17,12,12,8,7,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1134

private theorem node1136 : PZeroAncestorDead [3,8,16,7,16,15,15] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1137 : PZeroAncestorDead [6,17,12,16,13,12,12] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,16,13,12,12] = [[3,8,16,7,16,15,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1136

private theorem node1138 : PZeroAncestorDead [13,15,6,14,8,6,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,14,8,6,5] = [[6,17,12,16,13,12,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1137

private theorem node1139 : PZeroAncestorDead [3,8,16,7,16,15,17] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1140 : PZeroAncestorDead [6,17,12,16,13,12,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,16,13,12,16] = [[3,8,16,7,16,15,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1139

private theorem node1141 : PZeroAncestorDead [13,15,6,14,8,6,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,14,8,6,14] = [[6,17,12,16,13,12,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1140

private theorem node1142 : PZeroAncestorDead [3,8,16,7,16,18,0] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1143 : PZeroAncestorDead [6,17,12,16,13,17,2] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,16,13,17,2] = [[3,8,16,7,16,18,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1142

private theorem node1144 : PZeroAncestorDead [13,15,6,14,8,15,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,14,8,15,5] = [[6,17,12,16,13,17,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1143

private theorem node1145 : PZeroAncestorDead [3,8,16,7,16,18,2] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1146 : PZeroAncestorDead [6,17,12,16,13,17,6] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,16,13,17,6] = [[3,8,16,7,16,18,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1145

private theorem node1147 : PZeroAncestorDead [13,15,6,14,8,15,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,14,8,15,14] = [[6,17,12,16,13,17,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1146

private theorem node1148 : PZeroAncestorDead [6,17,12,16,18,2,12] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,16,18,2,12] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node1149 : PZeroAncestorDead [13,15,6,14,17,6,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,14,17,6,5] = [[6,17,12,16,18,2,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1148

private theorem node1150 : PZeroAncestorDead [6,17,12,16,18,2,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,16,18,2,17] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node1151 : PZeroAncestorDead [13,15,6,14,17,6,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,14,17,6,14] = [[6,17,12,16,18,2,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1150

theorem pzero_chunk35_certificate :
    PZeroAncestorDead [13,15,6,5,8,15,5] ∧
    PZeroAncestorDead [3,8,16,5,11,18,7] ∧
    PZeroAncestorDead [6,17,12,12,3,17,16] ∧
    PZeroAncestorDead [13,15,6,5,8,15,14] ∧
    PZeroAncestorDead [3,8,16,5,14,1,1] ∧
    PZeroAncestorDead [6,17,12,12,8,3,2] ∧
    PZeroAncestorDead [13,15,6,5,17,6,5] ∧
    PZeroAncestorDead [3,8,16,5,14,1,3] ∧
    PZeroAncestorDead [6,17,12,12,8,3,7] ∧
    PZeroAncestorDead [13,15,6,5,17,6,14] ∧
    PZeroAncestorDead [3,8,16,5,14,3,6] ∧
    PZeroAncestorDead [6,17,12,12,8,7,12] ∧
    PZeroAncestorDead [13,15,6,5,17,15,5] ∧
    PZeroAncestorDead [3,8,16,5,14,3,8] ∧
    PZeroAncestorDead [6,17,12,12,8,7,17] ∧
    PZeroAncestorDead [13,15,6,5,17,15,14] ∧
    PZeroAncestorDead [3,8,16,7,16,15,15] ∧
    PZeroAncestorDead [6,17,12,16,13,12,12] ∧
    PZeroAncestorDead [13,15,6,14,8,6,5] ∧
    PZeroAncestorDead [3,8,16,7,16,15,17] ∧
    PZeroAncestorDead [6,17,12,16,13,12,16] ∧
    PZeroAncestorDead [13,15,6,14,8,6,14] ∧
    PZeroAncestorDead [3,8,16,7,16,18,0] ∧
    PZeroAncestorDead [6,17,12,16,13,17,2] ∧
    PZeroAncestorDead [13,15,6,14,8,15,5] ∧
    PZeroAncestorDead [3,8,16,7,16,18,2] ∧
    PZeroAncestorDead [6,17,12,16,13,17,6] ∧
    PZeroAncestorDead [13,15,6,14,8,15,14] ∧
    PZeroAncestorDead [6,17,12,16,18,2,12] ∧
    PZeroAncestorDead [13,15,6,14,17,6,5] ∧
    PZeroAncestorDead [6,17,12,16,18,2,17] ∧
    PZeroAncestorDead [13,15,6,14,17,6,14] := by
  exact ⟨node1120,node1121,node1122,node1123,node1124,node1125,node1126,node1127,node1128,node1129,node1130,node1131,node1132,node1133,node1134,node1135,node1136,node1137,node1138,node1139,node1140,node1141,node1142,node1143,node1144,node1145,node1146,node1147,node1148,node1149,node1150,node1151⟩

#print axioms pzero_chunk35_certificate

end Actual196SourceNineE8ThirdTwelvePZeroCertificate
