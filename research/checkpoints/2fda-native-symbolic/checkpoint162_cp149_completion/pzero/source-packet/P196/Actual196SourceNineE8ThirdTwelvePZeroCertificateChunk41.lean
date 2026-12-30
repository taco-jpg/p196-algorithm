import P196.Actual196SourceNineE8ThirdTwelvePZeroFramework
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk40

/-!
Bounded exact saved-graph certificate, chunk 41.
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

private theorem node1312 : PZeroAncestorDead [13,15,6,5,8,6,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,5,8,6,17] = [[6,17,12,12,3,13,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk40_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem node1313 : PZeroAncestorDead [3,8,16,5,11,18,6] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1314 : PZeroAncestorDead [6,17,12,12,3,17,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,12,3,17,13] = [[3,8,16,5,11,18,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1313

private theorem node1315 : PZeroAncestorDead [13,15,6,5,8,15,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,5,8,15,8] = [[6,17,12,12,3,17,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1314

private theorem node1316 : PZeroAncestorDead [3,8,16,5,11,18,8] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1317 : PZeroAncestorDead [6,17,12,12,3,17,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,12,3,17,18] = [[3,8,16,5,11,18,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1316

private theorem node1318 : PZeroAncestorDead [13,15,6,5,8,15,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,5,8,15,17] = [[6,17,12,12,3,17,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1317

private theorem node1319 : PZeroAncestorDead [3,8,16,5,14,1,2] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1320 : PZeroAncestorDead [6,17,12,12,8,3,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,12,8,3,4] = [[3,8,16,5,14,1,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1319

private theorem node1321 : PZeroAncestorDead [13,15,6,5,17,6,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,5,17,6,8] = [[6,17,12,12,8,3,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1320

private theorem node1322 : PZeroAncestorDead [3,8,16,5,14,1,4] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1323 : PZeroAncestorDead [6,17,12,12,8,3,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,12,8,3,8] = [[3,8,16,5,14,1,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1322

private theorem node1324 : PZeroAncestorDead [13,15,6,5,17,6,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,5,17,6,17] = [[6,17,12,12,8,3,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1323

private theorem node1325 : PZeroAncestorDead [3,8,16,5,14,3,7] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1326 : PZeroAncestorDead [6,17,12,12,8,7,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,12,8,7,14] = [[3,8,16,5,14,3,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1325

private theorem node1327 : PZeroAncestorDead [13,15,6,5,17,15,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,5,17,15,8] = [[6,17,12,12,8,7,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1326

private theorem node1328 : PZeroAncestorDead [3,8,16,5,14,3,9] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1329 : PZeroAncestorDead [6,17,12,12,8,7,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,12,8,7,18] = [[3,8,16,5,14,3,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1328

private theorem node1330 : PZeroAncestorDead [13,15,6,5,17,15,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,5,17,15,17] = [[6,17,12,12,8,7,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1329

private theorem node1331 : PZeroAncestorDead [3,8,16,7,16,15,16] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1332 : PZeroAncestorDead [6,17,12,16,13,12,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,16,13,12,13] = [[3,8,16,7,16,15,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1331

private theorem node1333 : PZeroAncestorDead [13,15,6,14,8,6,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,14,8,6,8] = [[6,17,12,16,13,12,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1332

private theorem node1334 : PZeroAncestorDead [3,8,16,7,16,15,18] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1335 : PZeroAncestorDead [6,17,12,16,13,12,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,16,13,12,18] = [[3,8,16,7,16,15,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1334

private theorem node1336 : PZeroAncestorDead [13,15,6,14,8,6,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,14,8,6,17] = [[6,17,12,16,13,12,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1335

private theorem node1337 : PZeroAncestorDead [3,8,16,7,16,18,1] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1338 : PZeroAncestorDead [6,17,12,16,13,17,3] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,16,13,17,3] = [[3,8,16,7,16,18,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1337

private theorem node1339 : PZeroAncestorDead [13,15,6,14,8,15,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,14,8,15,8] = [[6,17,12,16,13,17,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1338

private theorem node1340 : PZeroAncestorDead [3,8,16,7,16,18,3] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1341 : PZeroAncestorDead [6,17,12,16,13,17,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,16,13,17,8] = [[3,8,16,7,16,18,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1340

private theorem node1342 : PZeroAncestorDead [13,15,6,14,8,15,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,14,8,15,17] = [[6,17,12,16,13,17,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1341

private theorem node1343 : PZeroAncestorDead [6,17,12,16,18,2,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,16,18,2,14] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem pzero_chunk41_certificate :
    PZeroAncestorDead [13,15,6,5,8,6,17] ∧
    PZeroAncestorDead [3,8,16,5,11,18,6] ∧
    PZeroAncestorDead [6,17,12,12,3,17,13] ∧
    PZeroAncestorDead [13,15,6,5,8,15,8] ∧
    PZeroAncestorDead [3,8,16,5,11,18,8] ∧
    PZeroAncestorDead [6,17,12,12,3,17,18] ∧
    PZeroAncestorDead [13,15,6,5,8,15,17] ∧
    PZeroAncestorDead [3,8,16,5,14,1,2] ∧
    PZeroAncestorDead [6,17,12,12,8,3,4] ∧
    PZeroAncestorDead [13,15,6,5,17,6,8] ∧
    PZeroAncestorDead [3,8,16,5,14,1,4] ∧
    PZeroAncestorDead [6,17,12,12,8,3,8] ∧
    PZeroAncestorDead [13,15,6,5,17,6,17] ∧
    PZeroAncestorDead [3,8,16,5,14,3,7] ∧
    PZeroAncestorDead [6,17,12,12,8,7,14] ∧
    PZeroAncestorDead [13,15,6,5,17,15,8] ∧
    PZeroAncestorDead [3,8,16,5,14,3,9] ∧
    PZeroAncestorDead [6,17,12,12,8,7,18] ∧
    PZeroAncestorDead [13,15,6,5,17,15,17] ∧
    PZeroAncestorDead [3,8,16,7,16,15,16] ∧
    PZeroAncestorDead [6,17,12,16,13,12,13] ∧
    PZeroAncestorDead [13,15,6,14,8,6,8] ∧
    PZeroAncestorDead [3,8,16,7,16,15,18] ∧
    PZeroAncestorDead [6,17,12,16,13,12,18] ∧
    PZeroAncestorDead [13,15,6,14,8,6,17] ∧
    PZeroAncestorDead [3,8,16,7,16,18,1] ∧
    PZeroAncestorDead [6,17,12,16,13,17,3] ∧
    PZeroAncestorDead [13,15,6,14,8,15,8] ∧
    PZeroAncestorDead [3,8,16,7,16,18,3] ∧
    PZeroAncestorDead [6,17,12,16,13,17,8] ∧
    PZeroAncestorDead [13,15,6,14,8,15,17] ∧
    PZeroAncestorDead [6,17,12,16,18,2,14] := by
  exact ⟨node1312,node1313,node1314,node1315,node1316,node1317,node1318,node1319,node1320,node1321,node1322,node1323,node1324,node1325,node1326,node1327,node1328,node1329,node1330,node1331,node1332,node1333,node1334,node1335,node1336,node1337,node1338,node1339,node1340,node1341,node1342,node1343⟩

#print axioms pzero_chunk41_certificate

end Actual196SourceNineE8ThirdTwelvePZeroCertificate
