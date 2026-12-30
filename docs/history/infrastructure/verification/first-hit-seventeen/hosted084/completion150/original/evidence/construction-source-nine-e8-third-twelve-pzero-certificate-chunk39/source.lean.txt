import P196.Actual196SourceNineE8ThirdTwelvePZeroFramework
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk23
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk27
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk29
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk31
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk32
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk33
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk38

/-!
Bounded exact saved-graph certificate, chunk 39.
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

private theorem node1248 : PZeroAncestorDead [13,6,6,14,17,6,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,14,17,6,17] = [[6,13,2,17,8,3,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk38_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem node1249 : PZeroAncestorDead [12,3,8,0,13,9,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,3,8,0,13,9,7] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node1250 : PZeroAncestorDead [12,3,17,0,13,9,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,3,17,0,13,9,7] = [[6,1,18,9,16,4,3],[6,1,18,9,16,9,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact pzero_chunk23_certificate.2.2.2.2.2.1
    · exact pzero_chunk29_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1251 : PZeroAncestorDead [12,3,17,9,13,9,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,3,17,9,13,9,7] = [[6,1,18,14,6,4,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk23_certificate.2.2.2.2.2.2.2.2.1

private theorem node1252 : PZeroAncestorDead [12,12,8,0,13,9,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,12,8,0,13,9,7] = [[6,6,4,0,6,9,13],[6,6,4,0,6,14,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact pzero_chunk23_certificate.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk29_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1253 : PZeroAncestorDead [12,12,17,0,13,9,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,12,17,0,13,9,7] = [[6,6,8,10,6,4,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk27_certificate.2.2.2.1

private theorem node1254 : PZeroAncestorDead [12,12,17,9,13,9,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,12,17,9,13,9,7] = [[6,6,8,9,16,14,3],[6,6,8,14,16,4,3],[6,6,8,14,16,9,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact pzero_chunk31_certificate.2.2.2.2.2.2.2.1
    · exact pzero_chunk27_certificate.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk32_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1255 : PZeroAncestorDead [3,6,11,8,4,3,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,11,8,4,3,17] = [[1,13,5,4,2,1,18],[12,3,8,0,13,9,7],[12,3,17,0,13,9,7],[12,3,17,9,13,9,7],[12,12,8,0,13,9,7],[12,12,17,0,13,9,7],[12,12,17,9,13,9,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pzero_chunk23_certificate.2.2.2.1
    · exact node1249
    · exact node1250
    · exact node1251
    · exact node1252
    · exact node1253
    · exact node1254

private theorem node1256 : PZeroAncestorDead [6,13,2,17,8,7,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,17,8,7,14] = [[3,6,11,8,4,3,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1255

private theorem node1257 : PZeroAncestorDead [13,6,6,14,17,15,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,14,17,15,8] = [[6,13,2,17,8,7,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1256

private theorem node1258 : PZeroAncestorDead [6,13,2,17,8,7,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,17,8,7,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node1259 : PZeroAncestorDead [13,6,6,14,17,15,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,14,17,15,17] = [[6,13,2,17,8,7,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1258

private theorem node1260 : PZeroAncestorDead [1,13,6,5,8,5,8] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1261 : PZeroAncestorDead [3,6,13,10,16,10,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,10,16,10,16] = [[1,13,6,5,8,5,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1260

private theorem node1262 : PZeroAncestorDead [6,13,7,2,14,2,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,2,14,2,14] = [[3,6,13,10,16,10,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1261

private theorem node1263 : PZeroAncestorDead [13,6,15,5,8,6,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,5,8,6,8] = [[6,13,7,2,14,2,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1262

private theorem node1264 : PZeroAncestorDead [6,13,7,2,14,2,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,2,14,2,18] = [[3,6,13,10,16,10,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk32_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1265 : PZeroAncestorDead [13,6,15,5,8,6,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,5,8,6,17] = [[6,13,7,2,14,2,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1264

private theorem node1266 : PZeroAncestorDead [3,6,13,10,16,13,1] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,10,16,13,1] = [[1,13,6,5,8,6,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk33_certificate.1

private theorem node1267 : PZeroAncestorDead [6,13,7,2,14,7,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,2,14,7,4] = [[3,6,13,10,16,13,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1266

private theorem node1268 : PZeroAncestorDead [13,6,15,5,8,15,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,5,8,15,8] = [[6,13,7,2,14,7,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1267

private theorem node1269 : PZeroAncestorDead [6,13,7,2,14,7,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,2,14,7,8] = [[3,6,13,10,16,13,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk33_certificate.2.2.2.2.2.1

private theorem node1270 : PZeroAncestorDead [13,6,15,5,8,15,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,5,8,15,17] = [[6,13,7,2,14,7,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1269

private theorem node1271 : PZeroAncestorDead [3,6,13,10,18,15,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,10,18,15,16] = [[1,13,6,5,9,7,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk33_certificate.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1272 : PZeroAncestorDead [6,13,7,2,18,12,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,2,18,12,13] = [[3,6,13,10,18,15,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1271

private theorem node1273 : PZeroAncestorDead [13,6,15,5,17,6,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,5,17,6,8] = [[6,13,7,2,18,12,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1272

private theorem node1274 : PZeroAncestorDead [3,6,13,10,18,15,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,10,18,15,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node1275 : PZeroAncestorDead [6,13,7,2,18,12,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,2,18,12,18] = [[3,6,13,10,18,15,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1274

private theorem node1276 : PZeroAncestorDead [13,6,15,5,17,6,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,5,17,6,17] = [[6,13,7,2,18,12,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1275

private theorem node1277 : PZeroAncestorDead [3,6,13,10,18,18,1] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,10,18,18,1] = [[1,13,6,5,9,9,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk33_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1278 : PZeroAncestorDead [6,13,7,2,18,17,3] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,2,18,17,3] = [[3,6,13,10,18,18,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1277

private theorem node1279 : PZeroAncestorDead [13,6,15,5,17,15,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,5,17,15,8] = [[6,13,7,2,18,17,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1278

theorem pzero_chunk39_certificate :
    PZeroAncestorDead [13,6,6,14,17,6,17] ∧
    PZeroAncestorDead [12,3,8,0,13,9,7] ∧
    PZeroAncestorDead [12,3,17,0,13,9,7] ∧
    PZeroAncestorDead [12,3,17,9,13,9,7] ∧
    PZeroAncestorDead [12,12,8,0,13,9,7] ∧
    PZeroAncestorDead [12,12,17,0,13,9,7] ∧
    PZeroAncestorDead [12,12,17,9,13,9,7] ∧
    PZeroAncestorDead [3,6,11,8,4,3,17] ∧
    PZeroAncestorDead [6,13,2,17,8,7,14] ∧
    PZeroAncestorDead [13,6,6,14,17,15,8] ∧
    PZeroAncestorDead [6,13,2,17,8,7,18] ∧
    PZeroAncestorDead [13,6,6,14,17,15,17] ∧
    PZeroAncestorDead [1,13,6,5,8,5,8] ∧
    PZeroAncestorDead [3,6,13,10,16,10,16] ∧
    PZeroAncestorDead [6,13,7,2,14,2,14] ∧
    PZeroAncestorDead [13,6,15,5,8,6,8] ∧
    PZeroAncestorDead [6,13,7,2,14,2,18] ∧
    PZeroAncestorDead [13,6,15,5,8,6,17] ∧
    PZeroAncestorDead [3,6,13,10,16,13,1] ∧
    PZeroAncestorDead [6,13,7,2,14,7,4] ∧
    PZeroAncestorDead [13,6,15,5,8,15,8] ∧
    PZeroAncestorDead [6,13,7,2,14,7,8] ∧
    PZeroAncestorDead [13,6,15,5,8,15,17] ∧
    PZeroAncestorDead [3,6,13,10,18,15,16] ∧
    PZeroAncestorDead [6,13,7,2,18,12,13] ∧
    PZeroAncestorDead [13,6,15,5,17,6,8] ∧
    PZeroAncestorDead [3,6,13,10,18,15,18] ∧
    PZeroAncestorDead [6,13,7,2,18,12,18] ∧
    PZeroAncestorDead [13,6,15,5,17,6,17] ∧
    PZeroAncestorDead [3,6,13,10,18,18,1] ∧
    PZeroAncestorDead [6,13,7,2,18,17,3] ∧
    PZeroAncestorDead [13,6,15,5,17,15,8] := by
  exact ⟨node1248,node1249,node1250,node1251,node1252,node1253,node1254,node1255,node1256,node1257,node1258,node1259,node1260,node1261,node1262,node1263,node1264,node1265,node1266,node1267,node1268,node1269,node1270,node1271,node1272,node1273,node1274,node1275,node1276,node1277,node1278,node1279⟩

#print axioms pzero_chunk39_certificate

end Actual196SourceNineE8ThirdTwelvePZeroCertificate
