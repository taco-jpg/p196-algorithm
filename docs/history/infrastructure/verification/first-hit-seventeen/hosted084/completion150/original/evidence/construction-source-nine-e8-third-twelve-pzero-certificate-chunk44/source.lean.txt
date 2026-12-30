import P196.Actual196SourceNineE8ThirdTwelvePZeroFramework
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk22
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk29
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk38
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk39
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk40
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk43

/-!
Bounded exact saved-graph certificate, chunk 44.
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

private theorem node1408 : PZeroAncestorDead [13,6,6,5,17,15,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,5,17,15,7] = [[6,13,2,12,18,7,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk43_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem node1409 : PZeroAncestorDead [13,6,6,5,17,15,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,5,17,15,16] = [[6,13,2,12,18,7,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk38_certificate.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1410 : PZeroAncestorDead [13,6,6,14,8,6,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,14,8,6,7] = [[6,13,2,17,3,13,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk38_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1411 : PZeroAncestorDead [6,13,2,17,3,13,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,17,3,13,7] = [[3,6,11,8,1,16,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk38_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1412 : PZeroAncestorDead [13,6,6,14,8,6,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,14,8,6,16] = [[6,13,2,17,3,13,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1411

private theorem node1413 : PZeroAncestorDead [13,6,6,14,8,15,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,14,8,15,7] = [[6,13,2,17,3,17,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk38_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1414 : PZeroAncestorDead [6,13,2,17,3,17,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,17,3,17,17] = [[3,6,11,8,1,18,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk38_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1415 : PZeroAncestorDead [13,6,6,14,8,15,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,14,8,15,16] = [[6,13,2,17,3,17,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1414

private theorem node1416 : PZeroAncestorDead [6,13,2,17,8,3,3] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,17,8,3,3] = [[3,6,11,8,4,1,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk22_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1417 : PZeroAncestorDead [13,6,6,14,17,6,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,14,17,6,7] = [[6,13,2,17,8,3,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1416

private theorem node1418 : PZeroAncestorDead [13,6,6,14,17,6,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,14,17,6,16] = [[6,13,2,17,8,3,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk38_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem node1419 : PZeroAncestorDead [6,13,2,17,8,7,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,17,8,7,13] = [[3,6,11,8,4,3,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk29_certificate.2.2.2.2.2.2.2.2.2.1

private theorem node1420 : PZeroAncestorDead [13,6,6,14,17,15,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,14,17,15,7] = [[6,13,2,17,8,7,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1419

private theorem node1421 : PZeroAncestorDead [13,6,6,14,17,15,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,14,17,15,16] = [[6,13,2,17,8,7,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk39_certificate.2.2.2.2.2.2.2.2.2.2.1

private theorem node1422 : PZeroAncestorDead [6,13,7,2,14,2,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,2,14,2,13] = [[3,6,13,10,16,10,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk39_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1423 : PZeroAncestorDead [13,6,15,5,8,6,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,5,8,6,7] = [[6,13,7,2,14,2,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1422

private theorem node1424 : PZeroAncestorDead [13,6,15,5,8,6,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,5,8,6,16] = [[6,13,7,2,14,2,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk39_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1425 : PZeroAncestorDead [6,13,7,2,14,7,3] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,2,14,7,3] = [[3,6,13,10,16,13,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk39_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1426 : PZeroAncestorDead [13,6,15,5,8,15,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,5,8,15,7] = [[6,13,7,2,14,7,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1425

private theorem node1427 : PZeroAncestorDead [13,6,15,5,8,15,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,5,8,15,16] = [[6,13,7,2,14,7,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk39_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1428 : PZeroAncestorDead [13,6,15,5,17,6,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,5,17,6,7] = [[6,13,7,2,18,12,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk39_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1429 : PZeroAncestorDead [6,13,7,2,18,12,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,2,18,12,17] = [[3,6,13,10,18,15,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk39_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1430 : PZeroAncestorDead [13,6,15,5,17,6,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,5,17,6,16] = [[6,13,7,2,18,12,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1429

private theorem node1431 : PZeroAncestorDead [13,6,15,5,17,15,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,5,17,15,7] = [[6,13,7,2,18,17,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk39_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1432 : PZeroAncestorDead [6,13,7,2,18,17,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,2,18,17,7] = [[3,6,13,10,18,18,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk40_certificate.1

private theorem node1433 : PZeroAncestorDead [13,6,15,5,17,15,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,5,17,15,16] = [[6,13,7,2,18,17,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1432

private theorem node1434 : PZeroAncestorDead [6,13,7,7,4,3,3] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,7,4,3,3] = [[3,6,13,13,1,11,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk40_certificate.2.2.2.2.1

private theorem node1435 : PZeroAncestorDead [13,6,15,14,8,6,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,14,8,6,7] = [[6,13,7,7,4,3,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1434

private theorem node1436 : PZeroAncestorDead [13,6,15,14,8,6,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,14,8,6,16] = [[6,13,7,7,4,3,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk40_certificate.2.2.2.2.2.2.2.1

private theorem node1437 : PZeroAncestorDead [6,13,7,7,4,7,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,7,4,7,13] = [[3,6,13,13,1,13,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk40_certificate.2.2.2.2.2.2.2.2.2.1

private theorem node1438 : PZeroAncestorDead [13,6,15,14,8,15,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,14,8,15,7] = [[6,13,7,7,4,7,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1437

private theorem node1439 : PZeroAncestorDead [13,6,15,14,8,15,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,14,8,15,16] = [[6,13,7,7,4,7,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk40_certificate.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem pzero_chunk44_certificate :
    PZeroAncestorDead [13,6,6,5,17,15,7] ∧
    PZeroAncestorDead [13,6,6,5,17,15,16] ∧
    PZeroAncestorDead [13,6,6,14,8,6,7] ∧
    PZeroAncestorDead [6,13,2,17,3,13,7] ∧
    PZeroAncestorDead [13,6,6,14,8,6,16] ∧
    PZeroAncestorDead [13,6,6,14,8,15,7] ∧
    PZeroAncestorDead [6,13,2,17,3,17,17] ∧
    PZeroAncestorDead [13,6,6,14,8,15,16] ∧
    PZeroAncestorDead [6,13,2,17,8,3,3] ∧
    PZeroAncestorDead [13,6,6,14,17,6,7] ∧
    PZeroAncestorDead [13,6,6,14,17,6,16] ∧
    PZeroAncestorDead [6,13,2,17,8,7,13] ∧
    PZeroAncestorDead [13,6,6,14,17,15,7] ∧
    PZeroAncestorDead [13,6,6,14,17,15,16] ∧
    PZeroAncestorDead [6,13,7,2,14,2,13] ∧
    PZeroAncestorDead [13,6,15,5,8,6,7] ∧
    PZeroAncestorDead [13,6,15,5,8,6,16] ∧
    PZeroAncestorDead [6,13,7,2,14,7,3] ∧
    PZeroAncestorDead [13,6,15,5,8,15,7] ∧
    PZeroAncestorDead [13,6,15,5,8,15,16] ∧
    PZeroAncestorDead [13,6,15,5,17,6,7] ∧
    PZeroAncestorDead [6,13,7,2,18,12,17] ∧
    PZeroAncestorDead [13,6,15,5,17,6,16] ∧
    PZeroAncestorDead [13,6,15,5,17,15,7] ∧
    PZeroAncestorDead [6,13,7,2,18,17,7] ∧
    PZeroAncestorDead [13,6,15,5,17,15,16] ∧
    PZeroAncestorDead [6,13,7,7,4,3,3] ∧
    PZeroAncestorDead [13,6,15,14,8,6,7] ∧
    PZeroAncestorDead [13,6,15,14,8,6,16] ∧
    PZeroAncestorDead [6,13,7,7,4,7,13] ∧
    PZeroAncestorDead [13,6,15,14,8,15,7] ∧
    PZeroAncestorDead [13,6,15,14,8,15,16] := by
  exact ⟨node1408,node1409,node1410,node1411,node1412,node1413,node1414,node1415,node1416,node1417,node1418,node1419,node1420,node1421,node1422,node1423,node1424,node1425,node1426,node1427,node1428,node1429,node1430,node1431,node1432,node1433,node1434,node1435,node1436,node1437,node1438,node1439⟩

#print axioms pzero_chunk44_certificate

end Actual196SourceNineE8ThirdTwelvePZeroCertificate
