import P196.Actual196SourceNineE8ThirdTwelvePZeroFramework
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk01
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk02
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk03
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk04
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk10
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk12
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk13

/-!
Bounded exact saved-graph certificate, chunk 14.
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

private theorem node0448 : PZeroAncestorDead [3,14,18,18,3,17,4] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0449 : PZeroAncestorDead [3,14,18,18,3,17,9] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0450 : PZeroAncestorDead [7,9,18,17,8,14,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,9,18,17,8,14,9] = [[3,14,18,18,3,17,4],[3,14,18,18,3,17,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0448
    · exact node0449

private theorem node0451 : PZeroAncestorDead [3,17,8,13,14,1,12] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0452 : PZeroAncestorDead [7,14,18,7,9,4,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,14,18,7,9,4,4] = [[3,17,8,13,14,1,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0451

private theorem node0453 : PZeroAncestorDead [15,9,17,15,18,8,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,9,17,15,18,8,9] = [[7,9,18,17,8,14,4],[7,9,18,17,8,14,9],[7,14,18,7,9,4,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact pzero_chunk13_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    · exact node0450
    · exact node0452

private theorem node0454 : PZeroAncestorDead [6,6,8,14,15,17,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,6,8,14,15,17,18] = [[3,3,4,7,7,18,18],[15,0,8,6,9,8,9],[15,0,8,6,18,8,9],[15,0,8,15,18,8,9],[15,0,17,6,9,8,9],[15,0,17,6,18,8,9],[15,0,17,15,18,8,9],[15,9,17,6,9,8,9],[15,9,17,6,18,8,9],[15,9,17,15,18,8,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pzero_chunk12_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk12_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk13_certificate.1
    · exact pzero_chunk13_certificate.2.2.1
    · exact pzero_chunk13_certificate.2.2.2.2.2.2.2.1
    · exact pzero_chunk13_certificate.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk13_certificate.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk13_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk13_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact node0453

private theorem node0455 : PZeroAncestorDead [12,12,17,9,12,16,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,12,17,9,12,16,18] = [[6,6,8,14,15,17,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0454

private theorem node0456 : PZeroAncestorDead [3,6,11,8,3,10,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,11,8,3,10,16] = [[1,13,5,4,1,15,7],[12,3,8,0,3,7,9],[12,3,8,0,3,7,18],[12,3,8,0,3,16,18],[12,3,8,0,12,7,9],[12,3,8,0,12,7,18],[12,3,8,0,12,16,18],[12,3,17,0,3,7,9],[12,3,17,0,3,7,18],[12,3,17,0,3,16,18],[12,3,17,0,12,7,9],[12,3,17,0,12,7,18],[12,3,17,0,12,16,18],[12,3,17,9,12,7,9],[12,3,17,9,12,7,18],[12,3,17,9,12,16,18],[12,12,8,0,3,7,9],[12,12,8,0,3,7,18],[12,12,8,0,3,16,18],[12,12,8,0,12,7,9],[12,12,8,0,12,7,18],[12,12,8,0,12,16,18],[12,12,17,0,3,7,9],[12,12,17,0,3,7,18],[12,12,17,0,3,16,18],[12,12,17,0,12,7,9],[12,12,17,0,12,7,18],[12,12,17,0,12,16,18],[12,12,17,9,12,7,9],[12,12,17,9,12,7,18],[12,12,17,9,12,16,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pzero_chunk01_certificate.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk01_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk01_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk01_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk01_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk01_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk01_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk01_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk01_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk01_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk01_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk01_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk01_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk02_certificate.1
    · exact pzero_chunk02_certificate.2.2.1
    · exact pzero_chunk02_certificate.2.2.2.2.1
    · exact pzero_chunk02_certificate.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk02_certificate.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk02_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk02_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk02_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk02_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk03_certificate.2.1
    · exact pzero_chunk03_certificate.2.2.1
    · exact pzero_chunk04_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk04_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk04_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk04_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk10_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk12_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact node0455

private theorem node0457 : PZeroAncestorDead [6,13,2,17,7,1,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,17,7,1,14] = [[3,6,11,8,3,10,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0456

private theorem node0458 : PZeroAncestorDead [13,6,6,14,15,3,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,14,15,3,8] = [[6,13,2,17,7,1,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0457

private theorem node0459 : PZeroAncestorDead [1,13,5,4,1,15,8] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0460 : PZeroAncestorDead [3,6,11,8,3,10,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,11,8,3,10,18] = [[1,13,5,4,1,15,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0459

private theorem node0461 : PZeroAncestorDead [6,13,2,17,7,1,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,17,7,1,18] = [[3,6,11,8,3,10,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0460

private theorem node0462 : PZeroAncestorDead [13,6,6,14,15,3,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,14,15,3,17] = [[6,13,2,17,7,1,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0461

private theorem node0463 : PZeroAncestorDead [1,13,5,4,1,16,10] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0464 : PZeroAncestorDead [12,3,8,0,3,9,11] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,3,8,0,3,9,11] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0465 : PZeroAncestorDead [6,1,18,9,11,4,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,1,18,9,11,4,5] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0466 : PZeroAncestorDead [6,1,18,9,11,9,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,1,18,9,11,9,5] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0467 : PZeroAncestorDead [12,3,17,0,3,9,11] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,3,17,0,3,9,11] = [[6,1,18,9,11,4,5],[6,1,18,9,11,9,5]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0465
    · exact node0466

private theorem node0468 : PZeroAncestorDead [1,11,10,9,9,14,8] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0469 : PZeroAncestorDead [3,3,2,0,0,9,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,3,2,0,0,9,17] = [[1,11,10,9,9,14,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0468

private theorem node0470 : PZeroAncestorDead [1,11,10,9,9,16,18] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0471 : PZeroAncestorDead [3,3,2,0,0,14,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,3,2,0,0,14,17] = [[1,11,10,9,9,16,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0470

private theorem node0472 : PZeroAncestorDead [6,6,4,0,1,9,15] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,6,4,0,1,9,15] = [[3,3,2,0,0,9,17],[3,3,2,0,0,14,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0469
    · exact node0471

private theorem node0473 : PZeroAncestorDead [1,11,10,9,9,18,3] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0474 : PZeroAncestorDead [3,3,2,0,0,17,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,3,2,0,0,17,7] = [[1,11,10,9,9,18,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0473

private theorem node0475 : PZeroAncestorDead [6,6,4,0,1,14,15] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,6,4,0,1,14,15] = [[3,3,2,0,0,17,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0474

private theorem node0476 : PZeroAncestorDead [12,12,8,0,3,9,11] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,12,8,0,3,9,11] = [[6,6,4,0,1,9,15],[6,6,4,0,1,14,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0472
    · exact node0475

private theorem node0477 : PZeroAncestorDead [1,10,0,1,6,2,10] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0478 : PZeroAncestorDead [3,0,1,2,12,5,1] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,1,2,12,5,1] = [[1,10,0,1,6,2,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0477

private theorem node0479 : PZeroAncestorDead [6,0,2,5,4,11,2] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,2,5,4,11,2] = [[3,0,1,2,12,5,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0478

theorem pzero_chunk14_certificate :
    PZeroAncestorDead [3,14,18,18,3,17,4] ∧
    PZeroAncestorDead [3,14,18,18,3,17,9] ∧
    PZeroAncestorDead [7,9,18,17,8,14,9] ∧
    PZeroAncestorDead [3,17,8,13,14,1,12] ∧
    PZeroAncestorDead [7,14,18,7,9,4,4] ∧
    PZeroAncestorDead [15,9,17,15,18,8,9] ∧
    PZeroAncestorDead [6,6,8,14,15,17,18] ∧
    PZeroAncestorDead [12,12,17,9,12,16,18] ∧
    PZeroAncestorDead [3,6,11,8,3,10,16] ∧
    PZeroAncestorDead [6,13,2,17,7,1,14] ∧
    PZeroAncestorDead [13,6,6,14,15,3,8] ∧
    PZeroAncestorDead [1,13,5,4,1,15,8] ∧
    PZeroAncestorDead [3,6,11,8,3,10,18] ∧
    PZeroAncestorDead [6,13,2,17,7,1,18] ∧
    PZeroAncestorDead [13,6,6,14,15,3,17] ∧
    PZeroAncestorDead [1,13,5,4,1,16,10] ∧
    PZeroAncestorDead [12,3,8,0,3,9,11] ∧
    PZeroAncestorDead [6,1,18,9,11,4,5] ∧
    PZeroAncestorDead [6,1,18,9,11,9,5] ∧
    PZeroAncestorDead [12,3,17,0,3,9,11] ∧
    PZeroAncestorDead [1,11,10,9,9,14,8] ∧
    PZeroAncestorDead [3,3,2,0,0,9,17] ∧
    PZeroAncestorDead [1,11,10,9,9,16,18] ∧
    PZeroAncestorDead [3,3,2,0,0,14,17] ∧
    PZeroAncestorDead [6,6,4,0,1,9,15] ∧
    PZeroAncestorDead [1,11,10,9,9,18,3] ∧
    PZeroAncestorDead [3,3,2,0,0,17,7] ∧
    PZeroAncestorDead [6,6,4,0,1,14,15] ∧
    PZeroAncestorDead [12,12,8,0,3,9,11] ∧
    PZeroAncestorDead [1,10,0,1,6,2,10] ∧
    PZeroAncestorDead [3,0,1,2,12,5,1] ∧
    PZeroAncestorDead [6,0,2,5,4,11,2] := by
  exact ⟨node0448,node0449,node0450,node0451,node0452,node0453,node0454,node0455,node0456,node0457,node0458,node0459,node0460,node0461,node0462,node0463,node0464,node0465,node0466,node0467,node0468,node0469,node0470,node0471,node0472,node0473,node0474,node0475,node0476,node0477,node0478,node0479⟩

#print axioms pzero_chunk14_certificate

end Actual196SourceNineE8ThirdTwelvePZeroCertificate
