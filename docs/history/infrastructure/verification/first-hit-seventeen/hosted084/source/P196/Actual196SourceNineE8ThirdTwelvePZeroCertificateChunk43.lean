import P196.Actual196SourceNineE8ThirdTwelvePZeroFramework
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk36
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk37
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk38
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk39
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk40
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk41
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk42

/-!
Bounded exact saved-graph certificate, chunk 43.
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

private theorem node1376 : PZeroAncestorDead [6,17,17,6,14,2,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,6,14,2,18] = [[3,8,18,12,16,10,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk36_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem node1377 : PZeroAncestorDead [13,15,15,14,8,6,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,14,8,6,17] = [[6,17,17,6,14,2,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1376

private theorem node1378 : PZeroAncestorDead [3,8,18,12,16,13,1] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1379 : PZeroAncestorDead [6,17,17,6,14,7,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,6,14,7,4] = [[3,8,18,12,16,13,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1378

private theorem node1380 : PZeroAncestorDead [13,15,15,14,8,15,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,14,8,15,8] = [[6,17,17,6,14,7,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1379

private theorem node1381 : PZeroAncestorDead [6,17,17,6,14,7,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,6,14,7,8] = [[3,8,18,12,16,13,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk37_certificate.2.2.2.2.2.1

private theorem node1382 : PZeroAncestorDead [13,15,15,14,8,15,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,14,8,15,17] = [[6,17,17,6,14,7,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1381

private theorem node1383 : PZeroAncestorDead [3,8,18,12,18,15,16] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1384 : PZeroAncestorDead [6,17,17,6,18,12,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,6,18,12,13] = [[3,8,18,12,18,15,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1383

private theorem node1385 : PZeroAncestorDead [13,15,15,14,17,6,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,14,17,6,8] = [[6,17,17,6,18,12,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1384

private theorem node1386 : PZeroAncestorDead [3,8,18,12,18,15,18] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1387 : PZeroAncestorDead [6,17,17,6,18,12,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,6,18,12,18] = [[3,8,18,12,18,15,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1386

private theorem node1388 : PZeroAncestorDead [13,15,15,14,17,6,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,14,17,6,17] = [[6,17,17,6,18,12,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1387

private theorem node1389 : PZeroAncestorDead [3,8,18,12,18,18,1] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1390 : PZeroAncestorDead [6,17,17,6,18,17,3] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,6,18,17,3] = [[3,8,18,12,18,18,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1389

private theorem node1391 : PZeroAncestorDead [13,15,15,14,17,15,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,14,17,15,8] = [[6,17,17,6,18,17,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1390

private theorem node1392 : PZeroAncestorDead [3,8,18,12,18,18,3] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1393 : PZeroAncestorDead [6,17,17,6,18,17,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,6,18,17,8] = [[3,8,18,12,18,18,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1392

private theorem node1394 : PZeroAncestorDead [13,15,15,14,17,15,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,14,17,15,17] = [[6,17,17,6,18,17,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1393

private theorem node1395 : PZeroAncestorDead [4,10,12,11,13,14,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [4,10,12,11,13,14,14] = [[2,5,6,5,16,16,16],[13,6,6,5,8,6,8],[13,6,6,5,8,6,17],[13,6,6,5,8,15,8],[13,6,6,5,8,15,17],[13,6,6,5,17,6,8],[13,6,6,5,17,6,17],[13,6,6,5,17,15,8],[13,6,6,5,17,15,17],[13,6,6,14,8,6,8],[13,6,6,14,8,6,17],[13,6,6,14,8,15,8],[13,6,6,14,8,15,17],[13,6,6,14,17,6,8],[13,6,6,14,17,6,17],[13,6,6,14,17,15,8],[13,6,6,14,17,15,17],[13,6,15,5,8,6,8],[13,6,15,5,8,6,17],[13,6,15,5,8,15,8],[13,6,15,5,8,15,17],[13,6,15,5,17,6,8],[13,6,15,5,17,6,17],[13,6,15,5,17,15,8],[13,6,15,5,17,15,17],[13,6,15,14,8,6,8],[13,6,15,14,8,6,17],[13,6,15,14,8,15,8],[13,6,15,14,8,15,17],[13,6,15,14,17,6,8],[13,6,15,14,17,6,17],[13,6,15,14,17,15,8],[13,6,15,14,17,15,17],[13,15,6,5,8,6,8],[13,15,6,5,8,6,17],[13,15,6,5,8,15,8],[13,15,6,5,8,15,17],[13,15,6,5,17,6,8],[13,15,6,5,17,6,17],[13,15,6,5,17,15,8],[13,15,6,5,17,15,17],[13,15,6,14,8,6,8],[13,15,6,14,8,6,17],[13,15,6,14,8,15,8],[13,15,6,14,8,15,17],[13,15,6,14,17,6,8],[13,15,6,14,17,6,17],[13,15,6,14,17,15,8],[13,15,6,14,17,15,17],[13,15,15,5,8,6,8],[13,15,15,5,8,6,17],[13,15,15,5,8,15,8],[13,15,15,5,8,15,17],[13,15,15,5,17,6,8],[13,15,15,5,17,6,17],[13,15,15,5,17,15,8],[13,15,15,5,17,15,17],[13,15,15,14,8,6,8],[13,15,15,14,8,6,17],[13,15,15,14,8,15,8],[13,15,15,14,8,15,17],[13,15,15,14,17,6,8],[13,15,15,14,17,6,17],[13,15,15,14,17,15,8],[13,15,15,14,17,15,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pzero_chunk37_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk37_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk37_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk38_certificate.2.1
    · exact pzero_chunk38_certificate.2.2.2.2.1
    · exact pzero_chunk38_certificate.2.2.2.2.2.2.1
    · exact pzero_chunk38_certificate.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk38_certificate.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk38_certificate.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk38_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk38_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk38_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk38_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk38_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk39_certificate.1
    · exact pzero_chunk39_certificate.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk39_certificate.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk39_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk39_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk39_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk39_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk39_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk39_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk39_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    · exact pzero_chunk40_certificate.2.2.1
    · exact pzero_chunk40_certificate.2.2.2.2.2.2.1
    · exact pzero_chunk40_certificate.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk40_certificate.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk40_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk40_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk40_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk40_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk40_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk40_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk41_certificate.1
    · exact pzero_chunk41_certificate.2.2.2.1
    · exact pzero_chunk41_certificate.2.2.2.2.2.2.1
    · exact pzero_chunk41_certificate.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk41_certificate.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk41_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk41_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk41_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk41_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk41_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk41_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk42_certificate.1
    · exact pzero_chunk42_certificate.2.2.1
    · exact pzero_chunk42_certificate.2.2.2.2.1
    · exact pzero_chunk42_certificate.2.2.2.2.2.2.1
    · exact pzero_chunk42_certificate.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk42_certificate.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk42_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk42_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk42_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk42_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk42_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk42_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk42_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    · exact node1377
    · exact node1380
    · exact node1382
    · exact node1385
    · exact node1388
    · exact node1391
    · exact node1394

private theorem node1396 : PZeroAncestorDead [9,1,6,4,8,10,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [9,1,6,4,8,10,9] = [[4,10,12,11,13,14,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1395

private theorem node1397 : PZeroAncestorDead [18,2,12,8,17,0,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [18,2,12,8,17,0,9] = [[9,1,6,4,8,10,4],[9,1,6,4,8,10,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact pzero_chunk37_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact node1396

private theorem node1398 : PZeroAncestorDead [13,6,6,5,8,6,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,5,8,6,7] = [[6,13,2,12,13,12,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk37_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1399 : PZeroAncestorDead [6,13,2,12,13,12,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,12,13,12,17] = [[3,6,11,5,16,15,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk37_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1400 : PZeroAncestorDead [13,6,6,5,8,6,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,5,8,6,16] = [[6,13,2,12,13,12,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1399

private theorem node1401 : PZeroAncestorDead [13,6,6,5,8,15,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,5,8,15,7] = [[6,13,2,12,13,17,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk38_certificate.1

private theorem node1402 : PZeroAncestorDead [6,13,2,12,13,17,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,12,13,17,7] = [[3,6,11,5,16,18,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk38_certificate.2.2.1

private theorem node1403 : PZeroAncestorDead [13,6,6,5,8,15,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,5,8,15,16] = [[6,13,2,12,13,17,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1402

private theorem node1404 : PZeroAncestorDead [6,13,2,12,18,2,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,12,18,2,13] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node1405 : PZeroAncestorDead [13,6,6,5,17,6,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,5,17,6,7] = [[6,13,2,12,18,2,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1404

private theorem node1406 : PZeroAncestorDead [13,6,6,5,17,6,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,5,17,6,16] = [[6,13,2,12,18,2,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk38_certificate.2.2.2.2.2.2.2.1

private theorem node1407 : PZeroAncestorDead [6,13,2,12,18,7,3] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,12,18,7,3] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem pzero_chunk43_certificate :
    PZeroAncestorDead [6,17,17,6,14,2,18] ∧
    PZeroAncestorDead [13,15,15,14,8,6,17] ∧
    PZeroAncestorDead [3,8,18,12,16,13,1] ∧
    PZeroAncestorDead [6,17,17,6,14,7,4] ∧
    PZeroAncestorDead [13,15,15,14,8,15,8] ∧
    PZeroAncestorDead [6,17,17,6,14,7,8] ∧
    PZeroAncestorDead [13,15,15,14,8,15,17] ∧
    PZeroAncestorDead [3,8,18,12,18,15,16] ∧
    PZeroAncestorDead [6,17,17,6,18,12,13] ∧
    PZeroAncestorDead [13,15,15,14,17,6,8] ∧
    PZeroAncestorDead [3,8,18,12,18,15,18] ∧
    PZeroAncestorDead [6,17,17,6,18,12,18] ∧
    PZeroAncestorDead [13,15,15,14,17,6,17] ∧
    PZeroAncestorDead [3,8,18,12,18,18,1] ∧
    PZeroAncestorDead [6,17,17,6,18,17,3] ∧
    PZeroAncestorDead [13,15,15,14,17,15,8] ∧
    PZeroAncestorDead [3,8,18,12,18,18,3] ∧
    PZeroAncestorDead [6,17,17,6,18,17,8] ∧
    PZeroAncestorDead [13,15,15,14,17,15,17] ∧
    PZeroAncestorDead [4,10,12,11,13,14,14] ∧
    PZeroAncestorDead [9,1,6,4,8,10,9] ∧
    PZeroAncestorDead [18,2,12,8,17,0,9] ∧
    PZeroAncestorDead [13,6,6,5,8,6,7] ∧
    PZeroAncestorDead [6,13,2,12,13,12,17] ∧
    PZeroAncestorDead [13,6,6,5,8,6,16] ∧
    PZeroAncestorDead [13,6,6,5,8,15,7] ∧
    PZeroAncestorDead [6,13,2,12,13,17,7] ∧
    PZeroAncestorDead [13,6,6,5,8,15,16] ∧
    PZeroAncestorDead [6,13,2,12,18,2,13] ∧
    PZeroAncestorDead [13,6,6,5,17,6,7] ∧
    PZeroAncestorDead [13,6,6,5,17,6,16] ∧
    PZeroAncestorDead [6,13,2,12,18,7,3] := by
  exact ⟨node1376,node1377,node1378,node1379,node1380,node1381,node1382,node1383,node1384,node1385,node1386,node1387,node1388,node1389,node1390,node1391,node1392,node1393,node1394,node1395,node1396,node1397,node1398,node1399,node1400,node1401,node1402,node1403,node1404,node1405,node1406,node1407⟩

#print axioms pzero_chunk43_certificate

end Actual196SourceNineE8ThirdTwelvePZeroCertificate
