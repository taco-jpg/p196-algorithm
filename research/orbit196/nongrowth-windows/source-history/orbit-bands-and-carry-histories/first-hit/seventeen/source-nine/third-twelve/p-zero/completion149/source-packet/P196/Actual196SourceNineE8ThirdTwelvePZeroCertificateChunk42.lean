import P196.Actual196SourceNineE8ThirdTwelvePZeroFramework
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk36
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk41

/-!
Bounded exact saved-graph certificate, chunk 42.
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

private theorem node1344 : PZeroAncestorDead [13,15,6,14,17,6,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,14,17,6,8] = [[6,17,12,16,18,2,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk41_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem node1345 : PZeroAncestorDead [6,17,12,16,18,2,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,16,18,2,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node1346 : PZeroAncestorDead [13,15,6,14,17,6,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,14,17,6,17] = [[6,17,12,16,18,2,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1345

private theorem node1347 : PZeroAncestorDead [6,17,12,16,18,7,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,16,18,7,4] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node1348 : PZeroAncestorDead [13,15,6,14,17,15,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,14,17,15,8] = [[6,17,12,16,18,7,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1347

private theorem node1349 : PZeroAncestorDead [6,17,12,16,18,7,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,16,18,7,8] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node1350 : PZeroAncestorDead [13,15,6,14,17,15,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,14,17,15,17] = [[6,17,12,16,18,7,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1349

private theorem node1351 : PZeroAncestorDead [3,8,18,10,11,11,1] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1352 : PZeroAncestorDead [6,17,17,2,4,3,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,2,4,3,4] = [[3,8,18,10,11,11,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1351

private theorem node1353 : PZeroAncestorDead [13,15,15,5,8,6,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,5,8,6,8] = [[6,17,17,2,4,3,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1352

private theorem node1354 : PZeroAncestorDead [6,17,17,2,4,3,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,2,4,3,8] = [[3,8,18,10,11,11,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk36_certificate.2.2.2.2.2.2.2.1

private theorem node1355 : PZeroAncestorDead [13,15,15,5,8,6,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,5,8,6,17] = [[6,17,17,2,4,3,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1354

private theorem node1356 : PZeroAncestorDead [3,8,18,10,11,13,6] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1357 : PZeroAncestorDead [6,17,17,2,4,7,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,2,4,7,14] = [[3,8,18,10,11,13,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1356

private theorem node1358 : PZeroAncestorDead [13,15,15,5,8,15,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,5,8,15,8] = [[6,17,17,2,4,7,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1357

private theorem node1359 : PZeroAncestorDead [6,17,17,2,4,7,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,2,4,7,18] = [[3,8,18,10,11,13,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk36_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1360 : PZeroAncestorDead [13,15,15,5,8,15,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,5,8,15,17] = [[6,17,17,2,4,7,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1359

private theorem node1361 : PZeroAncestorDead [3,8,18,10,13,16,1] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1362 : PZeroAncestorDead [6,17,17,2,8,13,3] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,2,8,13,3] = [[3,8,18,10,13,16,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1361

private theorem node1363 : PZeroAncestorDead [13,15,15,5,17,6,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,5,17,6,8] = [[6,17,17,2,8,13,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1362

private theorem node1364 : PZeroAncestorDead [3,8,18,10,13,16,3] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1365 : PZeroAncestorDead [6,17,17,2,8,13,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,2,8,13,8] = [[3,8,18,10,13,16,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1364

private theorem node1366 : PZeroAncestorDead [13,15,15,5,17,6,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,5,17,6,17] = [[6,17,17,2,8,13,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1365

private theorem node1367 : PZeroAncestorDead [3,8,18,10,13,18,6] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1368 : PZeroAncestorDead [6,17,17,2,8,17,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,2,8,17,13] = [[3,8,18,10,13,18,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1367

private theorem node1369 : PZeroAncestorDead [13,15,15,5,17,15,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,5,17,15,8] = [[6,17,17,2,8,17,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1368

private theorem node1370 : PZeroAncestorDead [3,8,18,10,13,18,8] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1371 : PZeroAncestorDead [6,17,17,2,8,17,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,2,8,17,18] = [[3,8,18,10,13,18,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1370

private theorem node1372 : PZeroAncestorDead [13,15,15,5,17,15,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,5,17,15,17] = [[6,17,17,2,8,17,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1371

private theorem node1373 : PZeroAncestorDead [3,8,18,12,16,10,16] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1374 : PZeroAncestorDead [6,17,17,6,14,2,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,6,14,2,14] = [[3,8,18,12,16,10,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1373

private theorem node1375 : PZeroAncestorDead [13,15,15,14,8,6,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,14,8,6,8] = [[6,17,17,6,14,2,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1374

theorem pzero_chunk42_certificate :
    PZeroAncestorDead [13,15,6,14,17,6,8] ∧
    PZeroAncestorDead [6,17,12,16,18,2,18] ∧
    PZeroAncestorDead [13,15,6,14,17,6,17] ∧
    PZeroAncestorDead [6,17,12,16,18,7,4] ∧
    PZeroAncestorDead [13,15,6,14,17,15,8] ∧
    PZeroAncestorDead [6,17,12,16,18,7,8] ∧
    PZeroAncestorDead [13,15,6,14,17,15,17] ∧
    PZeroAncestorDead [3,8,18,10,11,11,1] ∧
    PZeroAncestorDead [6,17,17,2,4,3,4] ∧
    PZeroAncestorDead [13,15,15,5,8,6,8] ∧
    PZeroAncestorDead [6,17,17,2,4,3,8] ∧
    PZeroAncestorDead [13,15,15,5,8,6,17] ∧
    PZeroAncestorDead [3,8,18,10,11,13,6] ∧
    PZeroAncestorDead [6,17,17,2,4,7,14] ∧
    PZeroAncestorDead [13,15,15,5,8,15,8] ∧
    PZeroAncestorDead [6,17,17,2,4,7,18] ∧
    PZeroAncestorDead [13,15,15,5,8,15,17] ∧
    PZeroAncestorDead [3,8,18,10,13,16,1] ∧
    PZeroAncestorDead [6,17,17,2,8,13,3] ∧
    PZeroAncestorDead [13,15,15,5,17,6,8] ∧
    PZeroAncestorDead [3,8,18,10,13,16,3] ∧
    PZeroAncestorDead [6,17,17,2,8,13,8] ∧
    PZeroAncestorDead [13,15,15,5,17,6,17] ∧
    PZeroAncestorDead [3,8,18,10,13,18,6] ∧
    PZeroAncestorDead [6,17,17,2,8,17,13] ∧
    PZeroAncestorDead [13,15,15,5,17,15,8] ∧
    PZeroAncestorDead [3,8,18,10,13,18,8] ∧
    PZeroAncestorDead [6,17,17,2,8,17,18] ∧
    PZeroAncestorDead [13,15,15,5,17,15,17] ∧
    PZeroAncestorDead [3,8,18,12,16,10,16] ∧
    PZeroAncestorDead [6,17,17,6,14,2,14] ∧
    PZeroAncestorDead [13,15,15,14,8,6,8] := by
  exact ⟨node1344,node1345,node1346,node1347,node1348,node1349,node1350,node1351,node1352,node1353,node1354,node1355,node1356,node1357,node1358,node1359,node1360,node1361,node1362,node1363,node1364,node1365,node1366,node1367,node1368,node1369,node1370,node1371,node1372,node1373,node1374,node1375⟩

#print axioms pzero_chunk42_certificate

end Actual196SourceNineE8ThirdTwelvePZeroCertificate
