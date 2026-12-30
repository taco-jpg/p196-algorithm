import P196.Actual196SourceNineE8ThirdTwelvePZeroFramework
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk22
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk37

/-!
Bounded exact saved-graph certificate, chunk 38.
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

private theorem node1216 : PZeroAncestorDead [6,13,2,12,13,17,3] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,12,13,17,3] = [[3,6,11,5,16,18,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk37_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem node1217 : PZeroAncestorDead [13,6,6,5,8,15,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,5,8,15,8] = [[6,13,2,12,13,17,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1216

private theorem node1218 : PZeroAncestorDead [3,6,11,5,16,18,3] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,11,5,16,18,3] = [[1,13,5,2,18,8,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk22_certificate.2.1

private theorem node1219 : PZeroAncestorDead [6,13,2,12,13,17,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,12,13,17,8] = [[3,6,11,5,16,18,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1218

private theorem node1220 : PZeroAncestorDead [13,6,6,5,8,15,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,5,8,15,17] = [[6,13,2,12,13,17,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1219

private theorem node1221 : PZeroAncestorDead [6,13,2,12,18,2,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,12,18,2,14] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node1222 : PZeroAncestorDead [13,6,6,5,17,6,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,5,17,6,8] = [[6,13,2,12,18,2,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1221

private theorem node1223 : PZeroAncestorDead [6,13,2,12,18,2,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,12,18,2,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node1224 : PZeroAncestorDead [13,6,6,5,17,6,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,5,17,6,17] = [[6,13,2,12,18,2,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1223

private theorem node1225 : PZeroAncestorDead [6,13,2,12,18,7,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,12,18,7,4] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node1226 : PZeroAncestorDead [13,6,6,5,17,15,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,5,17,15,8] = [[6,13,2,12,18,7,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1225

private theorem node1227 : PZeroAncestorDead [6,13,2,12,18,7,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,12,18,7,8] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node1228 : PZeroAncestorDead [13,6,6,5,17,15,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,5,17,15,17] = [[6,13,2,12,18,7,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1227

private theorem node1229 : PZeroAncestorDead [3,6,11,8,1,16,11] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,11,8,1,16,11] = [[1,13,5,4,0,18,5]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk22_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1230 : PZeroAncestorDead [6,13,2,17,3,13,3] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,17,3,13,3] = [[3,6,11,8,1,16,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1229

private theorem node1231 : PZeroAncestorDead [13,6,6,14,8,6,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,14,8,6,8] = [[6,13,2,17,3,13,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1230

private theorem node1232 : PZeroAncestorDead [1,13,5,4,0,18,6] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1233 : PZeroAncestorDead [3,6,11,8,1,16,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,11,8,1,16,13] = [[1,13,5,4,0,18,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1232

private theorem node1234 : PZeroAncestorDead [6,13,2,17,3,13,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,17,3,13,8] = [[3,6,11,8,1,16,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1233

private theorem node1235 : PZeroAncestorDead [13,6,6,14,8,6,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,14,8,6,17] = [[6,13,2,17,3,13,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1234

private theorem node1236 : PZeroAncestorDead [3,6,11,8,1,18,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,11,8,1,18,16] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node1237 : PZeroAncestorDead [6,13,2,17,3,17,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,17,3,17,13] = [[3,6,11,8,1,18,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1236

private theorem node1238 : PZeroAncestorDead [13,6,6,14,8,15,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,14,8,15,8] = [[6,13,2,17,3,17,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1237

private theorem node1239 : PZeroAncestorDead [3,6,11,8,1,18,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,11,8,1,18,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node1240 : PZeroAncestorDead [6,13,2,17,3,17,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,17,3,17,18] = [[3,6,11,8,1,18,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1239

private theorem node1241 : PZeroAncestorDead [13,6,6,14,8,15,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,14,8,15,17] = [[6,13,2,17,3,17,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1240

private theorem node1242 : PZeroAncestorDead [3,6,11,8,4,1,12] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,11,8,4,1,12] = [[1,13,5,4,2,0,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk22_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem node1243 : PZeroAncestorDead [6,13,2,17,8,3,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,17,8,3,4] = [[3,6,11,8,4,1,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1242

private theorem node1244 : PZeroAncestorDead [13,6,6,14,17,6,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,14,17,6,8] = [[6,13,2,17,8,3,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1243

private theorem node1245 : PZeroAncestorDead [1,13,5,4,2,0,17] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1246 : PZeroAncestorDead [3,6,11,8,4,1,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,11,8,4,1,14] = [[1,13,5,4,2,0,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1245

private theorem node1247 : PZeroAncestorDead [6,13,2,17,8,3,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,17,8,3,8] = [[3,6,11,8,4,1,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1246

theorem pzero_chunk38_certificate :
    PZeroAncestorDead [6,13,2,12,13,17,3] ∧
    PZeroAncestorDead [13,6,6,5,8,15,8] ∧
    PZeroAncestorDead [3,6,11,5,16,18,3] ∧
    PZeroAncestorDead [6,13,2,12,13,17,8] ∧
    PZeroAncestorDead [13,6,6,5,8,15,17] ∧
    PZeroAncestorDead [6,13,2,12,18,2,14] ∧
    PZeroAncestorDead [13,6,6,5,17,6,8] ∧
    PZeroAncestorDead [6,13,2,12,18,2,18] ∧
    PZeroAncestorDead [13,6,6,5,17,6,17] ∧
    PZeroAncestorDead [6,13,2,12,18,7,4] ∧
    PZeroAncestorDead [13,6,6,5,17,15,8] ∧
    PZeroAncestorDead [6,13,2,12,18,7,8] ∧
    PZeroAncestorDead [13,6,6,5,17,15,17] ∧
    PZeroAncestorDead [3,6,11,8,1,16,11] ∧
    PZeroAncestorDead [6,13,2,17,3,13,3] ∧
    PZeroAncestorDead [13,6,6,14,8,6,8] ∧
    PZeroAncestorDead [1,13,5,4,0,18,6] ∧
    PZeroAncestorDead [3,6,11,8,1,16,13] ∧
    PZeroAncestorDead [6,13,2,17,3,13,8] ∧
    PZeroAncestorDead [13,6,6,14,8,6,17] ∧
    PZeroAncestorDead [3,6,11,8,1,18,16] ∧
    PZeroAncestorDead [6,13,2,17,3,17,13] ∧
    PZeroAncestorDead [13,6,6,14,8,15,8] ∧
    PZeroAncestorDead [3,6,11,8,1,18,18] ∧
    PZeroAncestorDead [6,13,2,17,3,17,18] ∧
    PZeroAncestorDead [13,6,6,14,8,15,17] ∧
    PZeroAncestorDead [3,6,11,8,4,1,12] ∧
    PZeroAncestorDead [6,13,2,17,8,3,4] ∧
    PZeroAncestorDead [13,6,6,14,17,6,8] ∧
    PZeroAncestorDead [1,13,5,4,2,0,17] ∧
    PZeroAncestorDead [3,6,11,8,4,1,14] ∧
    PZeroAncestorDead [6,13,2,17,8,3,8] := by
  exact ⟨node1216,node1217,node1218,node1219,node1220,node1221,node1222,node1223,node1224,node1225,node1226,node1227,node1228,node1229,node1230,node1231,node1232,node1233,node1234,node1235,node1236,node1237,node1238,node1239,node1240,node1241,node1242,node1243,node1244,node1245,node1246,node1247⟩

#print axioms pzero_chunk38_certificate

end Actual196SourceNineE8ThirdTwelvePZeroCertificate
