import P196.Actual196SourceNineE8ThirdTwelvePZeroFramework
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk09
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk10
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk11

/-!
Bounded exact saved-graph certificate, chunk 12.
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

private theorem node0384 : PZeroAncestorDead [15,9,17,6,18,4,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,9,17,6,18,4,4] = [[7,9,18,12,18,11,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk11_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem node0385 : PZeroAncestorDead [15,9,17,6,18,4,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,9,17,6,18,4,13] = [[7,9,18,12,18,11,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk09_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node0386 : PZeroAncestorDead [7,9,18,12,18,16,1] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,9,18,12,18,16,1] = [[3,14,18,15,18,17,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk09_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node0387 : PZeroAncestorDead [15,9,17,6,18,13,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,9,17,6,18,13,4] = [[7,9,18,12,18,16,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0386

private theorem node0388 : PZeroAncestorDead [15,9,17,6,18,13,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,9,17,6,18,13,13] = [[7,9,18,12,18,16,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk09_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node0389 : PZeroAncestorDead [7,9,18,17,8,12,1] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,9,18,17,8,12,1] = [[3,14,18,18,3,16,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk09_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node0390 : PZeroAncestorDead [15,9,17,15,18,4,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,9,17,15,18,4,4] = [[7,9,18,17,8,12,1],[7,14,18,7,9,2,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0389
    · exact pzero_chunk09_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node0391 : PZeroAncestorDead [7,14,18,7,9,2,6] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,14,18,7,9,2,6] = [[3,17,8,13,14,0,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk10_certificate.2.2.1

private theorem node0392 : PZeroAncestorDead [15,9,17,15,18,4,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,9,17,15,18,4,13] = [[7,9,18,17,8,12,6],[7,14,18,7,9,2,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact pzero_chunk10_certificate.2.1
    · exact node0391

private theorem node0393 : PZeroAncestorDead [7,9,18,17,8,16,11] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,9,18,17,8,16,11] = [[3,14,18,18,3,18,5]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk10_certificate.2.2.2.2.2.1

private theorem node0394 : PZeroAncestorDead [15,9,17,15,18,13,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,9,17,15,18,13,4] = [[7,9,18,17,8,16,11],[7,14,18,7,9,6,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0393
    · exact pzero_chunk10_certificate.2.2.2.2.2.2.2.2.1

private theorem node0395 : PZeroAncestorDead [7,14,18,7,9,6,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,14,18,7,9,6,16] = [[3,17,8,13,14,2,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk10_certificate.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node0396 : PZeroAncestorDead [15,9,17,15,18,13,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,9,17,15,18,13,13] = [[7,9,18,17,8,16,16],[7,14,18,7,9,6,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact pzero_chunk10_certificate.2.2.2.2.2.2.2.2.2.2.2.1
    · exact node0395

private theorem node0397 : PZeroAncestorDead [6,6,8,14,15,13,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,6,8,14,15,13,8] = [[3,3,4,7,7,16,13],[15,0,8,6,9,4,4],[15,0,8,6,9,4,13],[15,0,8,6,18,4,4],[15,0,8,6,18,4,13],[15,0,8,6,18,13,4],[15,0,8,6,18,13,13],[15,0,8,15,18,4,4],[15,0,8,15,18,4,13],[15,0,8,15,18,13,4],[15,0,8,15,18,13,13],[15,0,17,6,9,4,4],[15,0,17,6,9,4,13],[15,0,17,6,18,4,4],[15,0,17,6,18,4,13],[15,0,17,6,18,13,4],[15,0,17,6,18,13,13],[15,0,17,15,18,4,4],[15,0,17,15,18,4,13],[15,0,17,15,18,13,4],[15,0,17,15,18,13,13],[15,9,17,6,9,4,4],[15,9,17,6,9,4,13],[15,9,17,6,18,4,4],[15,9,17,6,18,4,13],[15,9,17,6,18,13,4],[15,9,17,6,18,13,13],[15,9,17,15,18,4,4],[15,9,17,15,18,4,13],[15,9,17,15,18,13,4],[15,9,17,15,18,13,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pzero_chunk10_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk10_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk10_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk10_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk10_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    · exact pzero_chunk11_certificate.2.2.1
    · exact pzero_chunk11_certificate.2.2.2.1
    · exact pzero_chunk11_certificate.2.2.2.2.2.1
    · exact pzero_chunk11_certificate.2.2.2.2.2.2.1
    · exact pzero_chunk11_certificate.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk11_certificate.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk11_certificate.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk11_certificate.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk11_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk11_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk11_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk11_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk11_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk11_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk11_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk11_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk11_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk11_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact node0384
    · exact node0385
    · exact node0387
    · exact node0388
    · exact node0390
    · exact node0392
    · exact node0394
    · exact node0396

private theorem node0398 : PZeroAncestorDead [12,12,17,9,12,7,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,12,17,9,12,7,18] = [[6,6,8,9,16,3,9],[6,6,8,14,15,13,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact pzero_chunk10_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact node0397

private theorem node0399 : PZeroAncestorDead [1,11,11,13,3,9,9] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0400 : PZeroAncestorDead [3,3,4,7,7,18,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,3,4,7,7,18,18] = [[1,11,11,13,3,9,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0399

private theorem node0401 : PZeroAncestorDead [3,15,1,6,12,1,12] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0402 : PZeroAncestorDead [7,10,3,13,4,4,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,3,13,4,4,4] = [[3,15,1,6,12,1,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0401

private theorem node0403 : PZeroAncestorDead [3,15,1,6,9,11,14] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0404 : PZeroAncestorDead [3,15,1,6,14,11,4] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0405 : PZeroAncestorDead [3,15,1,6,14,11,9] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0406 : PZeroAncestorDead [7,10,3,13,9,3,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,3,13,9,3,9] = [[3,15,1,6,9,11,14],[3,15,1,6,14,11,4],[3,15,1,6,14,11,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact node0403
    · exact node0404
    · exact node0405

private theorem node0407 : PZeroAncestorDead [3,15,1,6,9,11,16] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0408 : PZeroAncestorDead [3,15,1,6,14,11,6] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0409 : PZeroAncestorDead [7,10,3,13,9,3,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,3,13,9,3,14] = [[3,15,1,6,9,11,16],[3,15,1,6,14,11,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0407
    · exact node0408

private theorem node0410 : PZeroAncestorDead [15,0,8,6,9,8,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,8,6,9,8,9] = [[7,10,3,13,4,4,4],[7,10,3,13,9,3,9],[7,10,3,13,9,3,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact node0402
    · exact node0406
    · exact node0409

private theorem node0411 : PZeroAncestorDead [3,15,1,6,14,6,12] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0412 : PZeroAncestorDead [7,10,3,13,8,14,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,3,13,8,14,4] = [[3,15,1,6,14,6,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0411

private theorem node0413 : PZeroAncestorDead [3,15,1,6,14,6,9] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0414 : PZeroAncestorDead [3,15,1,6,14,6,14] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0415 : PZeroAncestorDead [7,10,3,13,8,14,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,3,13,8,14,9] = [[3,15,1,6,14,6,9],[3,15,1,6,14,6,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0413
    · exact node0414

theorem pzero_chunk12_certificate :
    PZeroAncestorDead [15,9,17,6,18,4,4] ∧
    PZeroAncestorDead [15,9,17,6,18,4,13] ∧
    PZeroAncestorDead [7,9,18,12,18,16,1] ∧
    PZeroAncestorDead [15,9,17,6,18,13,4] ∧
    PZeroAncestorDead [15,9,17,6,18,13,13] ∧
    PZeroAncestorDead [7,9,18,17,8,12,1] ∧
    PZeroAncestorDead [15,9,17,15,18,4,4] ∧
    PZeroAncestorDead [7,14,18,7,9,2,6] ∧
    PZeroAncestorDead [15,9,17,15,18,4,13] ∧
    PZeroAncestorDead [7,9,18,17,8,16,11] ∧
    PZeroAncestorDead [15,9,17,15,18,13,4] ∧
    PZeroAncestorDead [7,14,18,7,9,6,16] ∧
    PZeroAncestorDead [15,9,17,15,18,13,13] ∧
    PZeroAncestorDead [6,6,8,14,15,13,8] ∧
    PZeroAncestorDead [12,12,17,9,12,7,18] ∧
    PZeroAncestorDead [1,11,11,13,3,9,9] ∧
    PZeroAncestorDead [3,3,4,7,7,18,18] ∧
    PZeroAncestorDead [3,15,1,6,12,1,12] ∧
    PZeroAncestorDead [7,10,3,13,4,4,4] ∧
    PZeroAncestorDead [3,15,1,6,9,11,14] ∧
    PZeroAncestorDead [3,15,1,6,14,11,4] ∧
    PZeroAncestorDead [3,15,1,6,14,11,9] ∧
    PZeroAncestorDead [7,10,3,13,9,3,9] ∧
    PZeroAncestorDead [3,15,1,6,9,11,16] ∧
    PZeroAncestorDead [3,15,1,6,14,11,6] ∧
    PZeroAncestorDead [7,10,3,13,9,3,14] ∧
    PZeroAncestorDead [15,0,8,6,9,8,9] ∧
    PZeroAncestorDead [3,15,1,6,14,6,12] ∧
    PZeroAncestorDead [7,10,3,13,8,14,4] ∧
    PZeroAncestorDead [3,15,1,6,14,6,9] ∧
    PZeroAncestorDead [3,15,1,6,14,6,14] ∧
    PZeroAncestorDead [7,10,3,13,8,14,9] := by
  exact ⟨node0384,node0385,node0386,node0387,node0388,node0389,node0390,node0391,node0392,node0393,node0394,node0395,node0396,node0397,node0398,node0399,node0400,node0401,node0402,node0403,node0404,node0405,node0406,node0407,node0408,node0409,node0410,node0411,node0412,node0413,node0414,node0415⟩

#print axioms pzero_chunk12_certificate

end Actual196SourceNineE8ThirdTwelvePZeroCertificate
