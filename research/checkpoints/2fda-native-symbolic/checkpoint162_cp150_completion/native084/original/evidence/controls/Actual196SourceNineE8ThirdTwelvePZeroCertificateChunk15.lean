import P196.Actual196SourceNineE8ThirdTwelvePZeroFramework
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk14

/-!
Bounded exact saved-graph certificate, chunk 15.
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

private theorem node0480 : PZeroAncestorDead [12,0,4,10,9,2,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,4,10,9,2,5] = [[6,0,2,5,4,11,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk14_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem node0481 : PZeroAncestorDead [1,10,0,1,6,2,11] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0482 : PZeroAncestorDead [3,0,1,2,12,5,3] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,1,2,12,5,3] = [[1,10,0,1,6,2,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0481

private theorem node0483 : PZeroAncestorDead [6,0,2,5,4,11,6] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,2,5,4,11,6] = [[3,0,1,2,12,5,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0482

private theorem node0484 : PZeroAncestorDead [12,0,4,10,9,2,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,4,10,9,2,14] = [[6,0,2,5,4,11,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0483

private theorem node0485 : PZeroAncestorDead [3,0,3,7,12,0,1] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,7,12,0,1] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0486 : PZeroAncestorDead [6,0,6,15,4,1,2] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,15,4,1,2] = [[3,0,3,7,12,0,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0485

private theorem node0487 : PZeroAncestorDead [1,10,1,3,9,15,2] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0488 : PZeroAncestorDead [1,10,1,3,14,14,12] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0489 : PZeroAncestorDead [3,0,3,7,9,10,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,7,9,10,5] = [[1,10,1,3,9,15,2],[1,10,1,3,14,14,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0487
    · exact node0488

private theorem node0490 : PZeroAncestorDead [1,10,1,3,17,4,7] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0491 : PZeroAncestorDead [1,10,1,3,17,9,7] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0492 : PZeroAncestorDead [3,0,3,7,14,9,15] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,7,14,9,15] = [[1,10,1,3,17,4,7],[1,10,1,3,17,9,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0490
    · exact node0491

private theorem node0493 : PZeroAncestorDead [6,0,6,15,9,0,12] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,15,9,0,12] = [[3,0,3,7,9,10,5],[3,0,3,7,14,9,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0489
    · exact node0492

private theorem node0494 : PZeroAncestorDead [12,0,13,10,9,2,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,10,9,2,5] = [[6,0,6,15,4,1,2],[6,0,6,15,9,0,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0486
    · exact node0493

private theorem node0495 : PZeroAncestorDead [3,0,3,7,12,0,3] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,7,12,0,3] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0496 : PZeroAncestorDead [6,0,6,15,4,1,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,15,4,1,7] = [[3,0,3,7,12,0,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0495

private theorem node0497 : PZeroAncestorDead [1,10,1,3,9,15,3] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0498 : PZeroAncestorDead [1,10,1,3,14,14,13] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0499 : PZeroAncestorDead [3,0,3,7,9,10,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,7,9,10,8] = [[1,10,1,3,9,15,3],[1,10,1,3,14,14,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0497
    · exact node0498

private theorem node0500 : PZeroAncestorDead [1,10,1,3,17,4,9] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0501 : PZeroAncestorDead [1,10,1,3,17,9,8] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0502 : PZeroAncestorDead [3,0,3,7,14,9,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,7,14,9,18] = [[1,10,1,3,17,4,9],[1,10,1,3,17,9,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0500
    · exact node0501

private theorem node0503 : PZeroAncestorDead [6,0,6,15,9,0,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,15,9,0,17] = [[3,0,3,7,9,10,8],[3,0,3,7,14,9,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0499
    · exact node0502

private theorem node0504 : PZeroAncestorDead [12,0,13,10,9,2,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,10,9,2,14] = [[6,0,6,15,4,1,7],[6,0,6,15,9,0,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0496
    · exact node0503

private theorem node0505 : PZeroAncestorDead [3,2,8,7,7,0,6] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0506 : PZeroAncestorDead [6,4,16,14,14,0,12] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,14,14,0,12] = [[3,2,8,7,7,0,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0505

private theorem node0507 : PZeroAncestorDead [12,9,13,10,9,2,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,10,9,2,5] = [[6,4,16,14,14,0,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0506

private theorem node0508 : PZeroAncestorDead [3,2,8,7,7,0,8] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0509 : PZeroAncestorDead [6,4,16,14,14,0,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,14,14,0,17] = [[3,2,8,7,7,0,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0508

private theorem node0510 : PZeroAncestorDead [12,9,13,10,9,2,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,10,9,2,14] = [[6,4,16,14,14,0,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0509

private theorem node0511 : PZeroAncestorDead [3,3,4,5,0,12,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,3,4,5,0,12,7] = [[12,0,4,10,9,2,5],[12,0,4,10,9,2,14],[12,0,13,10,9,2,5],[12,0,13,10,9,2,14],[12,9,13,10,9,2,5],[12,9,13,10,9,2,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact node0480
    · exact node0484
    · exact node0494
    · exact node0504
    · exact node0507
    · exact node0510

theorem pzero_chunk15_certificate :
    PZeroAncestorDead [12,0,4,10,9,2,5] ∧
    PZeroAncestorDead [1,10,0,1,6,2,11] ∧
    PZeroAncestorDead [3,0,1,2,12,5,3] ∧
    PZeroAncestorDead [6,0,2,5,4,11,6] ∧
    PZeroAncestorDead [12,0,4,10,9,2,14] ∧
    PZeroAncestorDead [3,0,3,7,12,0,1] ∧
    PZeroAncestorDead [6,0,6,15,4,1,2] ∧
    PZeroAncestorDead [1,10,1,3,9,15,2] ∧
    PZeroAncestorDead [1,10,1,3,14,14,12] ∧
    PZeroAncestorDead [3,0,3,7,9,10,5] ∧
    PZeroAncestorDead [1,10,1,3,17,4,7] ∧
    PZeroAncestorDead [1,10,1,3,17,9,7] ∧
    PZeroAncestorDead [3,0,3,7,14,9,15] ∧
    PZeroAncestorDead [6,0,6,15,9,0,12] ∧
    PZeroAncestorDead [12,0,13,10,9,2,5] ∧
    PZeroAncestorDead [3,0,3,7,12,0,3] ∧
    PZeroAncestorDead [6,0,6,15,4,1,7] ∧
    PZeroAncestorDead [1,10,1,3,9,15,3] ∧
    PZeroAncestorDead [1,10,1,3,14,14,13] ∧
    PZeroAncestorDead [3,0,3,7,9,10,8] ∧
    PZeroAncestorDead [1,10,1,3,17,4,9] ∧
    PZeroAncestorDead [1,10,1,3,17,9,8] ∧
    PZeroAncestorDead [3,0,3,7,14,9,18] ∧
    PZeroAncestorDead [6,0,6,15,9,0,17] ∧
    PZeroAncestorDead [12,0,13,10,9,2,14] ∧
    PZeroAncestorDead [3,2,8,7,7,0,6] ∧
    PZeroAncestorDead [6,4,16,14,14,0,12] ∧
    PZeroAncestorDead [12,9,13,10,9,2,5] ∧
    PZeroAncestorDead [3,2,8,7,7,0,8] ∧
    PZeroAncestorDead [6,4,16,14,14,0,17] ∧
    PZeroAncestorDead [12,9,13,10,9,2,14] ∧
    PZeroAncestorDead [3,3,4,5,0,12,7] := by
  exact ⟨node0480,node0481,node0482,node0483,node0484,node0485,node0486,node0487,node0488,node0489,node0490,node0491,node0492,node0493,node0494,node0495,node0496,node0497,node0498,node0499,node0500,node0501,node0502,node0503,node0504,node0505,node0506,node0507,node0508,node0509,node0510,node0511⟩

#print axioms pzero_chunk15_certificate

end Actual196SourceNineE8ThirdTwelvePZeroCertificate
