import P196.Actual196SourceNineE8ThirdTwelvePZeroFramework
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk35
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk40
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk41
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk42

/-!
Bounded exact saved-graph certificate, chunk 45.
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

private theorem node1440 : PZeroAncestorDead [13,6,15,14,17,6,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,14,17,6,7] = [[6,13,7,7,8,13,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk40_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1441 : PZeroAncestorDead [6,13,7,7,8,13,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,7,8,13,7] = [[3,6,13,13,3,16,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk40_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1442 : PZeroAncestorDead [13,6,15,14,17,6,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,14,17,6,16] = [[6,13,7,7,8,13,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1441

private theorem node1443 : PZeroAncestorDead [13,6,15,14,17,15,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,14,17,15,7] = [[6,13,7,7,8,17,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk40_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1444 : PZeroAncestorDead [6,13,7,7,8,17,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,7,8,17,17] = [[3,6,13,13,3,18,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk40_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1445 : PZeroAncestorDead [13,6,15,14,17,15,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,14,17,15,16] = [[6,13,7,7,8,17,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1444

private theorem node1446 : PZeroAncestorDead [13,15,6,5,8,6,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,5,8,6,7] = [[6,17,12,12,3,13,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk40_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1447 : PZeroAncestorDead [6,17,12,12,3,13,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,12,3,13,7] = [[3,8,16,5,11,16,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk40_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1448 : PZeroAncestorDead [13,15,6,5,8,6,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,5,8,6,16] = [[6,17,12,12,3,13,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1447

private theorem node1449 : PZeroAncestorDead [13,15,6,5,8,15,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,5,8,15,7] = [[6,17,12,12,3,17,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk41_certificate.2.2.1

private theorem node1450 : PZeroAncestorDead [6,17,12,12,3,17,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,12,3,17,17] = [[3,8,16,5,11,18,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk41_certificate.2.2.2.2.1

private theorem node1451 : PZeroAncestorDead [13,15,6,5,8,15,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,5,8,15,16] = [[6,17,12,12,3,17,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1450

private theorem node1452 : PZeroAncestorDead [6,17,12,12,8,3,3] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,12,8,3,3] = [[3,8,16,5,14,1,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk35_certificate.2.2.2.2.1

private theorem node1453 : PZeroAncestorDead [13,15,6,5,17,6,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,5,17,6,7] = [[6,17,12,12,8,3,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1452

private theorem node1454 : PZeroAncestorDead [13,15,6,5,17,6,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,5,17,6,16] = [[6,17,12,12,8,3,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk41_certificate.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1455 : PZeroAncestorDead [6,17,12,12,8,7,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,12,8,7,13] = [[3,8,16,5,14,3,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk35_certificate.2.2.2.2.2.2.2.2.2.2.1

private theorem node1456 : PZeroAncestorDead [13,15,6,5,17,15,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,5,17,15,7] = [[6,17,12,12,8,7,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1455

private theorem node1457 : PZeroAncestorDead [13,15,6,5,17,15,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,5,17,15,16] = [[6,17,12,12,8,7,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk41_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1458 : PZeroAncestorDead [13,15,6,14,8,6,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,14,8,6,7] = [[6,17,12,16,13,12,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk41_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1459 : PZeroAncestorDead [6,17,12,16,13,12,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,16,13,12,17] = [[3,8,16,7,16,15,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk41_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1460 : PZeroAncestorDead [13,15,6,14,8,6,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,14,8,6,16] = [[6,17,12,16,13,12,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1459

private theorem node1461 : PZeroAncestorDead [13,15,6,14,8,15,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,14,8,15,7] = [[6,17,12,16,13,17,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk41_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1462 : PZeroAncestorDead [6,17,12,16,13,17,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,16,13,17,7] = [[3,8,16,7,16,18,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk41_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1463 : PZeroAncestorDead [13,15,6,14,8,15,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,14,8,15,16] = [[6,17,12,16,13,17,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1462

private theorem node1464 : PZeroAncestorDead [6,17,12,16,18,2,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,16,18,2,13] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node1465 : PZeroAncestorDead [13,15,6,14,17,6,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,14,17,6,7] = [[6,17,12,16,18,2,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1464

private theorem node1466 : PZeroAncestorDead [13,15,6,14,17,6,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,14,17,6,16] = [[6,17,12,16,18,2,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk42_certificate.2.1

private theorem node1467 : PZeroAncestorDead [6,17,12,16,18,7,3] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,16,18,7,3] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node1468 : PZeroAncestorDead [13,15,6,14,17,15,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,14,17,15,7] = [[6,17,12,16,18,7,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1467

private theorem node1469 : PZeroAncestorDead [13,15,6,14,17,15,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,14,17,15,16] = [[6,17,12,16,18,7,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk42_certificate.2.2.2.2.2.1

private theorem node1470 : PZeroAncestorDead [6,17,17,2,4,3,3] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,2,4,3,3] = [[3,8,18,10,11,11,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk42_certificate.2.2.2.2.2.2.2.1

private theorem node1471 : PZeroAncestorDead [13,15,15,5,8,6,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,5,8,6,7] = [[6,17,17,2,4,3,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1470

theorem pzero_chunk45_certificate :
    PZeroAncestorDead [13,6,15,14,17,6,7] ∧
    PZeroAncestorDead [6,13,7,7,8,13,7] ∧
    PZeroAncestorDead [13,6,15,14,17,6,16] ∧
    PZeroAncestorDead [13,6,15,14,17,15,7] ∧
    PZeroAncestorDead [6,13,7,7,8,17,17] ∧
    PZeroAncestorDead [13,6,15,14,17,15,16] ∧
    PZeroAncestorDead [13,15,6,5,8,6,7] ∧
    PZeroAncestorDead [6,17,12,12,3,13,7] ∧
    PZeroAncestorDead [13,15,6,5,8,6,16] ∧
    PZeroAncestorDead [13,15,6,5,8,15,7] ∧
    PZeroAncestorDead [6,17,12,12,3,17,17] ∧
    PZeroAncestorDead [13,15,6,5,8,15,16] ∧
    PZeroAncestorDead [6,17,12,12,8,3,3] ∧
    PZeroAncestorDead [13,15,6,5,17,6,7] ∧
    PZeroAncestorDead [13,15,6,5,17,6,16] ∧
    PZeroAncestorDead [6,17,12,12,8,7,13] ∧
    PZeroAncestorDead [13,15,6,5,17,15,7] ∧
    PZeroAncestorDead [13,15,6,5,17,15,16] ∧
    PZeroAncestorDead [13,15,6,14,8,6,7] ∧
    PZeroAncestorDead [6,17,12,16,13,12,17] ∧
    PZeroAncestorDead [13,15,6,14,8,6,16] ∧
    PZeroAncestorDead [13,15,6,14,8,15,7] ∧
    PZeroAncestorDead [6,17,12,16,13,17,7] ∧
    PZeroAncestorDead [13,15,6,14,8,15,16] ∧
    PZeroAncestorDead [6,17,12,16,18,2,13] ∧
    PZeroAncestorDead [13,15,6,14,17,6,7] ∧
    PZeroAncestorDead [13,15,6,14,17,6,16] ∧
    PZeroAncestorDead [6,17,12,16,18,7,3] ∧
    PZeroAncestorDead [13,15,6,14,17,15,7] ∧
    PZeroAncestorDead [13,15,6,14,17,15,16] ∧
    PZeroAncestorDead [6,17,17,2,4,3,3] ∧
    PZeroAncestorDead [13,15,15,5,8,6,7] := by
  exact ⟨node1440,node1441,node1442,node1443,node1444,node1445,node1446,node1447,node1448,node1449,node1450,node1451,node1452,node1453,node1454,node1455,node1456,node1457,node1458,node1459,node1460,node1461,node1462,node1463,node1464,node1465,node1466,node1467,node1468,node1469,node1470,node1471⟩

#print axioms pzero_chunk45_certificate

end Actual196SourceNineE8ThirdTwelvePZeroCertificate
