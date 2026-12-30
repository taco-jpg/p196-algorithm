import P196.Actual196SourceNineE8ThirdTwelvePZeroFramework
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk37
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk42
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk43
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk44
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk45

/-!
Bounded exact saved-graph certificate, chunk 46.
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

private theorem node1472 : PZeroAncestorDead [13,15,15,5,8,6,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,5,8,6,16] = [[6,17,17,2,4,3,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk42_certificate.2.2.2.2.2.2.2.2.2.2.1

private theorem node1473 : PZeroAncestorDead [6,17,17,2,4,7,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,2,4,7,13] = [[3,8,18,10,11,13,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk42_certificate.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1474 : PZeroAncestorDead [13,15,15,5,8,15,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,5,8,15,7] = [[6,17,17,2,4,7,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1473

private theorem node1475 : PZeroAncestorDead [13,15,15,5,8,15,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,5,8,15,16] = [[6,17,17,2,4,7,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk42_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1476 : PZeroAncestorDead [13,15,15,5,17,6,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,5,17,6,7] = [[6,17,17,2,8,13,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk42_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1477 : PZeroAncestorDead [6,17,17,2,8,13,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,2,8,13,7] = [[3,8,18,10,13,16,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk42_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1478 : PZeroAncestorDead [13,15,15,5,17,6,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,5,17,6,16] = [[6,17,17,2,8,13,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1477

private theorem node1479 : PZeroAncestorDead [13,15,15,5,17,15,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,5,17,15,7] = [[6,17,17,2,8,17,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk42_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1480 : PZeroAncestorDead [6,17,17,2,8,17,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,2,8,17,17] = [[3,8,18,10,13,18,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk42_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1481 : PZeroAncestorDead [13,15,15,5,17,15,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,5,17,15,16] = [[6,17,17,2,8,17,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1480

private theorem node1482 : PZeroAncestorDead [6,17,17,6,14,2,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,6,14,2,13] = [[3,8,18,12,16,10,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk42_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1483 : PZeroAncestorDead [13,15,15,14,8,6,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,14,8,6,7] = [[6,17,17,6,14,2,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1482

private theorem node1484 : PZeroAncestorDead [13,15,15,14,8,6,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,14,8,6,16] = [[6,17,17,6,14,2,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk43_certificate.1

private theorem node1485 : PZeroAncestorDead [6,17,17,6,14,7,3] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,6,14,7,3] = [[3,8,18,12,16,13,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk43_certificate.2.2.1

private theorem node1486 : PZeroAncestorDead [13,15,15,14,8,15,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,14,8,15,7] = [[6,17,17,6,14,7,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1485

private theorem node1487 : PZeroAncestorDead [13,15,15,14,8,15,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,14,8,15,16] = [[6,17,17,6,14,7,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk43_certificate.2.2.2.2.2.1

private theorem node1488 : PZeroAncestorDead [13,15,15,14,17,6,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,14,17,6,7] = [[6,17,17,6,18,12,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk43_certificate.2.2.2.2.2.2.2.2.1

private theorem node1489 : PZeroAncestorDead [6,17,17,6,18,12,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,6,18,12,17] = [[3,8,18,12,18,15,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk43_certificate.2.2.2.2.2.2.2.2.2.2.1

private theorem node1490 : PZeroAncestorDead [13,15,15,14,17,6,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,14,17,6,16] = [[6,17,17,6,18,12,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1489

private theorem node1491 : PZeroAncestorDead [13,15,15,14,17,15,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,14,17,15,7] = [[6,17,17,6,18,17,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk43_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1492 : PZeroAncestorDead [6,17,17,6,18,17,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,6,18,17,7] = [[3,8,18,12,18,18,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk43_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1493 : PZeroAncestorDead [13,15,15,14,17,15,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,14,17,15,16] = [[6,17,17,6,18,17,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1492

private theorem node1494 : PZeroAncestorDead [4,10,12,11,13,14,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [4,10,12,11,13,14,13] = [[2,5,6,5,16,16,16],[13,6,6,5,8,6,7],[13,6,6,5,8,6,16],[13,6,6,5,8,15,7],[13,6,6,5,8,15,16],[13,6,6,5,17,6,7],[13,6,6,5,17,6,16],[13,6,6,5,17,15,7],[13,6,6,5,17,15,16],[13,6,6,14,8,6,7],[13,6,6,14,8,6,16],[13,6,6,14,8,15,7],[13,6,6,14,8,15,16],[13,6,6,14,17,6,7],[13,6,6,14,17,6,16],[13,6,6,14,17,15,7],[13,6,6,14,17,15,16],[13,6,15,5,8,6,7],[13,6,15,5,8,6,16],[13,6,15,5,8,15,7],[13,6,15,5,8,15,16],[13,6,15,5,17,6,7],[13,6,15,5,17,6,16],[13,6,15,5,17,15,7],[13,6,15,5,17,15,16],[13,6,15,14,8,6,7],[13,6,15,14,8,6,16],[13,6,15,14,8,15,7],[13,6,15,14,8,15,16],[13,6,15,14,17,6,7],[13,6,15,14,17,6,16],[13,6,15,14,17,15,7],[13,6,15,14,17,15,16],[13,15,6,5,8,6,7],[13,15,6,5,8,6,16],[13,15,6,5,8,15,7],[13,15,6,5,8,15,16],[13,15,6,5,17,6,7],[13,15,6,5,17,6,16],[13,15,6,5,17,15,7],[13,15,6,5,17,15,16],[13,15,6,14,8,6,7],[13,15,6,14,8,6,16],[13,15,6,14,8,15,7],[13,15,6,14,8,15,16],[13,15,6,14,17,6,7],[13,15,6,14,17,6,16],[13,15,6,14,17,15,7],[13,15,6,14,17,15,16],[13,15,15,5,8,6,7],[13,15,15,5,8,6,16],[13,15,15,5,8,15,7],[13,15,15,5,8,15,16],[13,15,15,5,17,6,7],[13,15,15,5,17,6,16],[13,15,15,5,17,15,7],[13,15,15,5,17,15,16],[13,15,15,14,8,6,7],[13,15,15,14,8,6,16],[13,15,15,14,8,15,7],[13,15,15,14,8,15,16],[13,15,15,14,17,6,7],[13,15,15,14,17,6,16],[13,15,15,14,17,15,7],[13,15,15,14,17,15,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pzero_chunk37_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk43_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk43_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk43_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk43_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk43_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk43_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk44_certificate.1
    · exact pzero_chunk44_certificate.2.1
    · exact pzero_chunk44_certificate.2.2.1
    · exact pzero_chunk44_certificate.2.2.2.2.1
    · exact pzero_chunk44_certificate.2.2.2.2.2.1
    · exact pzero_chunk44_certificate.2.2.2.2.2.2.2.1
    · exact pzero_chunk44_certificate.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk44_certificate.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk44_certificate.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk44_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk44_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk44_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk44_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk44_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk44_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk44_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk44_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk44_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk44_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk44_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk44_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk44_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    · exact pzero_chunk45_certificate.1
    · exact pzero_chunk45_certificate.2.2.1
    · exact pzero_chunk45_certificate.2.2.2.1
    · exact pzero_chunk45_certificate.2.2.2.2.2.1
    · exact pzero_chunk45_certificate.2.2.2.2.2.2.1
    · exact pzero_chunk45_certificate.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk45_certificate.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk45_certificate.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk45_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk45_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk45_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk45_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk45_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk45_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk45_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk45_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk45_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk45_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk45_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk45_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk45_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    · exact node1472
    · exact node1474
    · exact node1475
    · exact node1476
    · exact node1478
    · exact node1479
    · exact node1481
    · exact node1483
    · exact node1484
    · exact node1486
    · exact node1487
    · exact node1488
    · exact node1490
    · exact node1491
    · exact node1493

private theorem node1495 : PZeroAncestorDead [9,1,6,4,8,10,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [9,1,6,4,8,10,8] = [[4,10,12,11,13,14,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1494

private theorem node1496 : PZeroAncestorDead [18,2,12,8,17,0,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [18,2,12,8,17,0,18] = [[9,1,6,4,8,10,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1495

theorem pzero_chunk46_certificate :
    PZeroAncestorDead [13,15,15,5,8,6,16] ∧
    PZeroAncestorDead [6,17,17,2,4,7,13] ∧
    PZeroAncestorDead [13,15,15,5,8,15,7] ∧
    PZeroAncestorDead [13,15,15,5,8,15,16] ∧
    PZeroAncestorDead [13,15,15,5,17,6,7] ∧
    PZeroAncestorDead [6,17,17,2,8,13,7] ∧
    PZeroAncestorDead [13,15,15,5,17,6,16] ∧
    PZeroAncestorDead [13,15,15,5,17,15,7] ∧
    PZeroAncestorDead [6,17,17,2,8,17,17] ∧
    PZeroAncestorDead [13,15,15,5,17,15,16] ∧
    PZeroAncestorDead [6,17,17,6,14,2,13] ∧
    PZeroAncestorDead [13,15,15,14,8,6,7] ∧
    PZeroAncestorDead [13,15,15,14,8,6,16] ∧
    PZeroAncestorDead [6,17,17,6,14,7,3] ∧
    PZeroAncestorDead [13,15,15,14,8,15,7] ∧
    PZeroAncestorDead [13,15,15,14,8,15,16] ∧
    PZeroAncestorDead [13,15,15,14,17,6,7] ∧
    PZeroAncestorDead [6,17,17,6,18,12,17] ∧
    PZeroAncestorDead [13,15,15,14,17,6,16] ∧
    PZeroAncestorDead [13,15,15,14,17,15,7] ∧
    PZeroAncestorDead [6,17,17,6,18,17,7] ∧
    PZeroAncestorDead [13,15,15,14,17,15,16] ∧
    PZeroAncestorDead [4,10,12,11,13,14,13] ∧
    PZeroAncestorDead [9,1,6,4,8,10,8] ∧
    PZeroAncestorDead [18,2,12,8,17,0,18] := by
  exact ⟨node1472,node1473,node1474,node1475,node1476,node1477,node1478,node1479,node1480,node1481,node1482,node1483,node1484,node1485,node1486,node1487,node1488,node1489,node1490,node1491,node1492,node1493,node1494,node1495,node1496⟩

#print axioms pzero_chunk46_certificate

end Actual196SourceNineE8ThirdTwelvePZeroCertificate
