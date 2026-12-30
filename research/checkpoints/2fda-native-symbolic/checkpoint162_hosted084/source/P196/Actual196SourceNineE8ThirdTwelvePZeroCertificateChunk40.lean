import P196.Actual196SourceNineE8ThirdTwelvePZeroFramework
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk33
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk34

/-!
Bounded exact saved-graph certificate, chunk 40.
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

private theorem node1280 : PZeroAncestorDead [3,6,13,10,18,18,3] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,10,18,18,3] = [[1,13,6,5,9,9,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk33_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1281 : PZeroAncestorDead [6,13,7,2,18,17,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,2,18,17,8] = [[3,6,13,10,18,18,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1280

private theorem node1282 : PZeroAncestorDead [13,6,15,5,17,15,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,5,17,15,17] = [[6,13,7,2,18,17,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1281

private theorem node1283 : PZeroAncestorDead [1,13,6,6,10,15,5] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1284 : PZeroAncestorDead [3,6,13,13,1,11,11] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,13,1,11,11] = [[1,13,6,6,10,15,5]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1283

private theorem node1285 : PZeroAncestorDead [6,13,7,7,4,3,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,7,4,3,4] = [[3,6,13,13,1,11,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1284

private theorem node1286 : PZeroAncestorDead [13,6,15,14,8,6,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,14,8,6,8] = [[6,13,7,7,4,3,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1285

private theorem node1287 : PZeroAncestorDead [6,13,7,7,4,3,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,7,4,3,8] = [[3,6,13,13,1,11,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk33_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1288 : PZeroAncestorDead [13,6,15,14,8,6,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,14,8,6,17] = [[6,13,7,7,4,3,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1287

private theorem node1289 : PZeroAncestorDead [3,6,13,13,1,13,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,13,1,13,16] = [[1,13,6,6,10,16,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk34_certificate.1

private theorem node1290 : PZeroAncestorDead [6,13,7,7,4,7,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,7,4,7,14] = [[3,6,13,13,1,13,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1289

private theorem node1291 : PZeroAncestorDead [13,6,15,14,8,15,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,14,8,15,8] = [[6,13,7,7,4,7,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1290

private theorem node1292 : PZeroAncestorDead [6,13,7,7,4,7,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,7,4,7,18] = [[3,6,13,13,1,13,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk34_certificate.2.2.2.2.2.1

private theorem node1293 : PZeroAncestorDead [13,6,15,14,8,15,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,14,8,15,17] = [[6,13,7,7,4,7,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1292

private theorem node1294 : PZeroAncestorDead [3,6,13,13,3,16,11] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,13,3,16,11] = [[1,13,6,6,11,17,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk34_certificate.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1295 : PZeroAncestorDead [6,13,7,7,8,13,3] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,7,8,13,3] = [[3,6,13,13,3,16,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1294

private theorem node1296 : PZeroAncestorDead [13,6,15,14,17,6,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,14,17,6,8] = [[6,13,7,7,8,13,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1295

private theorem node1297 : PZeroAncestorDead [1,13,6,6,11,17,16] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1298 : PZeroAncestorDead [3,6,13,13,3,16,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,13,3,16,13] = [[1,13,6,6,11,17,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1297

private theorem node1299 : PZeroAncestorDead [6,13,7,7,8,13,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,7,8,13,8] = [[3,6,13,13,3,16,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1298

private theorem node1300 : PZeroAncestorDead [13,6,15,14,17,6,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,14,17,6,17] = [[6,13,7,7,8,13,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1299

private theorem node1301 : PZeroAncestorDead [3,6,13,13,3,18,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,13,3,18,16] = [[1,13,6,6,11,18,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk34_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1302 : PZeroAncestorDead [6,13,7,7,8,17,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,7,8,17,13] = [[3,6,13,13,3,18,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1301

private theorem node1303 : PZeroAncestorDead [13,6,15,14,17,15,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,14,17,15,8] = [[6,13,7,7,8,17,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1302

private theorem node1304 : PZeroAncestorDead [3,6,13,13,3,18,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,13,3,18,18] = [[1,13,6,6,11,18,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk34_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1305 : PZeroAncestorDead [6,13,7,7,8,17,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,7,8,17,18] = [[3,6,13,13,3,18,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1304

private theorem node1306 : PZeroAncestorDead [13,6,15,14,17,15,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,14,17,15,17] = [[6,13,7,7,8,17,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1305

private theorem node1307 : PZeroAncestorDead [3,8,16,5,11,16,1] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1308 : PZeroAncestorDead [6,17,12,12,3,13,3] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,12,3,13,3] = [[3,8,16,5,11,16,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1307

private theorem node1309 : PZeroAncestorDead [13,15,6,5,8,6,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,5,8,6,8] = [[6,17,12,12,3,13,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1308

private theorem node1310 : PZeroAncestorDead [3,8,16,5,11,16,3] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1311 : PZeroAncestorDead [6,17,12,12,3,13,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,12,3,13,8] = [[3,8,16,5,11,16,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1310

theorem pzero_chunk40_certificate :
    PZeroAncestorDead [3,6,13,10,18,18,3] ∧
    PZeroAncestorDead [6,13,7,2,18,17,8] ∧
    PZeroAncestorDead [13,6,15,5,17,15,17] ∧
    PZeroAncestorDead [1,13,6,6,10,15,5] ∧
    PZeroAncestorDead [3,6,13,13,1,11,11] ∧
    PZeroAncestorDead [6,13,7,7,4,3,4] ∧
    PZeroAncestorDead [13,6,15,14,8,6,8] ∧
    PZeroAncestorDead [6,13,7,7,4,3,8] ∧
    PZeroAncestorDead [13,6,15,14,8,6,17] ∧
    PZeroAncestorDead [3,6,13,13,1,13,16] ∧
    PZeroAncestorDead [6,13,7,7,4,7,14] ∧
    PZeroAncestorDead [13,6,15,14,8,15,8] ∧
    PZeroAncestorDead [6,13,7,7,4,7,18] ∧
    PZeroAncestorDead [13,6,15,14,8,15,17] ∧
    PZeroAncestorDead [3,6,13,13,3,16,11] ∧
    PZeroAncestorDead [6,13,7,7,8,13,3] ∧
    PZeroAncestorDead [13,6,15,14,17,6,8] ∧
    PZeroAncestorDead [1,13,6,6,11,17,16] ∧
    PZeroAncestorDead [3,6,13,13,3,16,13] ∧
    PZeroAncestorDead [6,13,7,7,8,13,8] ∧
    PZeroAncestorDead [13,6,15,14,17,6,17] ∧
    PZeroAncestorDead [3,6,13,13,3,18,16] ∧
    PZeroAncestorDead [6,13,7,7,8,17,13] ∧
    PZeroAncestorDead [13,6,15,14,17,15,8] ∧
    PZeroAncestorDead [3,6,13,13,3,18,18] ∧
    PZeroAncestorDead [6,13,7,7,8,17,18] ∧
    PZeroAncestorDead [13,6,15,14,17,15,17] ∧
    PZeroAncestorDead [3,8,16,5,11,16,1] ∧
    PZeroAncestorDead [6,17,12,12,3,13,3] ∧
    PZeroAncestorDead [13,15,6,5,8,6,8] ∧
    PZeroAncestorDead [3,8,16,5,11,16,3] ∧
    PZeroAncestorDead [6,17,12,12,3,13,8] := by
  exact ⟨node1280,node1281,node1282,node1283,node1284,node1285,node1286,node1287,node1288,node1289,node1290,node1291,node1292,node1293,node1294,node1295,node1296,node1297,node1298,node1299,node1300,node1301,node1302,node1303,node1304,node1305,node1306,node1307,node1308,node1309,node1310,node1311⟩

#print axioms pzero_chunk40_certificate

end Actual196SourceNineE8ThirdTwelvePZeroCertificate
