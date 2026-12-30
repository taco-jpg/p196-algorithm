import P196.Actual196SourceNineE8ThirdTwelvePZeroFramework
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk14
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk15

/-!
Bounded exact saved-graph certificate, chunk 16.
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

private theorem node0512 : PZeroAncestorDead [6,6,8,10,1,4,15] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,6,8,10,1,4,15] = [[3,3,4,5,0,12,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk15_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem node0513 : PZeroAncestorDead [12,12,17,0,3,9,11] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,12,17,0,3,9,11] = [[6,6,8,10,1,4,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0512

private theorem node0514 : PZeroAncestorDead [3,6,11,8,3,13,1] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,11,8,3,13,1] = [[1,13,5,4,1,16,10],[12,3,8,0,3,9,11],[12,3,17,0,3,9,11],[12,12,8,0,3,9,11],[12,12,17,0,3,9,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact pzero_chunk14_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk14_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk14_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk14_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact node0513

private theorem node0515 : PZeroAncestorDead [6,13,2,17,7,6,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,17,7,6,4] = [[3,6,11,8,3,13,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0514

private theorem node0516 : PZeroAncestorDead [13,6,6,14,15,12,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,14,15,12,8] = [[6,13,2,17,7,6,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0515

private theorem node0517 : PZeroAncestorDead [1,13,5,4,1,16,11] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0518 : PZeroAncestorDead [12,3,8,0,3,9,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,3,8,0,3,9,13] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0519 : PZeroAncestorDead [6,1,18,9,11,4,6] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,1,18,9,11,4,6] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0520 : PZeroAncestorDead [6,1,18,9,11,9,6] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,1,18,9,11,9,6] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0521 : PZeroAncestorDead [12,3,17,0,3,9,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,3,17,0,3,9,13] = [[6,1,18,9,11,4,6],[6,1,18,9,11,9,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0519
    · exact node0520

private theorem node0522 : PZeroAncestorDead [3,3,2,0,0,9,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,3,2,0,0,9,18] = [[1,11,10,9,9,14,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk14_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node0523 : PZeroAncestorDead [6,6,4,0,1,9,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,6,4,0,1,9,16] = [[3,3,2,0,0,9,18],[3,3,2,0,0,14,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0522
    · exact pzero_chunk14_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node0524 : PZeroAncestorDead [6,6,4,0,1,14,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,6,4,0,1,14,16] = [[3,3,2,0,0,17,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk14_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node0525 : PZeroAncestorDead [12,12,8,0,3,9,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,12,8,0,3,9,13] = [[6,6,4,0,1,9,16],[6,6,4,0,1,14,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0523
    · exact node0524

private theorem node0526 : PZeroAncestorDead [6,6,8,10,1,4,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,6,8,10,1,4,16] = [[3,3,4,5,0,12,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk15_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem node0527 : PZeroAncestorDead [12,12,17,0,3,9,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,12,17,0,3,9,13] = [[6,6,8,10,1,4,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0526

private theorem node0528 : PZeroAncestorDead [3,6,11,8,3,13,3] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,11,8,3,13,3] = [[1,13,5,4,1,16,11],[12,3,8,0,3,9,13],[12,3,17,0,3,9,13],[12,12,8,0,3,9,13],[12,12,17,0,3,9,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact node0517
    · exact node0518
    · exact node0521
    · exact node0525
    · exact node0527

private theorem node0529 : PZeroAncestorDead [6,13,2,17,7,6,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,17,7,6,8] = [[3,6,11,8,3,13,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0528

private theorem node0530 : PZeroAncestorDead [13,6,6,14,15,12,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,14,15,12,17] = [[6,13,2,17,7,6,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0529

private theorem node0531 : PZeroAncestorDead [1,13,6,5,8,0,1] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0532 : PZeroAncestorDead [3,6,13,10,16,0,2] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,10,16,0,2] = [[1,13,6,5,8,0,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0531

private theorem node0533 : PZeroAncestorDead [6,13,7,2,13,1,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,2,13,1,4] = [[3,6,13,10,16,0,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0532

private theorem node0534 : PZeroAncestorDead [13,6,15,5,6,3,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,5,6,3,8] = [[6,13,7,2,13,1,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0533

private theorem node0535 : PZeroAncestorDead [1,13,6,5,8,0,2] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0536 : PZeroAncestorDead [3,6,13,10,16,0,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,10,16,0,4] = [[1,13,6,5,8,0,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0535

private theorem node0537 : PZeroAncestorDead [6,13,7,2,13,1,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,2,13,1,8] = [[3,6,13,10,16,0,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0536

private theorem node0538 : PZeroAncestorDead [13,6,15,5,6,3,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,5,6,3,17] = [[6,13,7,2,13,1,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0537

private theorem node0539 : PZeroAncestorDead [1,13,6,5,8,1,3] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0540 : PZeroAncestorDead [3,6,13,10,16,2,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,10,16,2,7] = [[1,13,6,5,8,1,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0539

private theorem node0541 : PZeroAncestorDead [6,13,7,2,13,5,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,2,13,5,14] = [[3,6,13,10,16,2,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0540

private theorem node0542 : PZeroAncestorDead [13,6,15,5,6,12,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,5,6,12,8] = [[6,13,7,2,13,5,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0541

private theorem node0543 : PZeroAncestorDead [1,13,6,5,8,1,4] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

theorem pzero_chunk16_certificate :
    PZeroAncestorDead [6,6,8,10,1,4,15] ∧
    PZeroAncestorDead [12,12,17,0,3,9,11] ∧
    PZeroAncestorDead [3,6,11,8,3,13,1] ∧
    PZeroAncestorDead [6,13,2,17,7,6,4] ∧
    PZeroAncestorDead [13,6,6,14,15,12,8] ∧
    PZeroAncestorDead [1,13,5,4,1,16,11] ∧
    PZeroAncestorDead [12,3,8,0,3,9,13] ∧
    PZeroAncestorDead [6,1,18,9,11,4,6] ∧
    PZeroAncestorDead [6,1,18,9,11,9,6] ∧
    PZeroAncestorDead [12,3,17,0,3,9,13] ∧
    PZeroAncestorDead [3,3,2,0,0,9,18] ∧
    PZeroAncestorDead [6,6,4,0,1,9,16] ∧
    PZeroAncestorDead [6,6,4,0,1,14,16] ∧
    PZeroAncestorDead [12,12,8,0,3,9,13] ∧
    PZeroAncestorDead [6,6,8,10,1,4,16] ∧
    PZeroAncestorDead [12,12,17,0,3,9,13] ∧
    PZeroAncestorDead [3,6,11,8,3,13,3] ∧
    PZeroAncestorDead [6,13,2,17,7,6,8] ∧
    PZeroAncestorDead [13,6,6,14,15,12,17] ∧
    PZeroAncestorDead [1,13,6,5,8,0,1] ∧
    PZeroAncestorDead [3,6,13,10,16,0,2] ∧
    PZeroAncestorDead [6,13,7,2,13,1,4] ∧
    PZeroAncestorDead [13,6,15,5,6,3,8] ∧
    PZeroAncestorDead [1,13,6,5,8,0,2] ∧
    PZeroAncestorDead [3,6,13,10,16,0,4] ∧
    PZeroAncestorDead [6,13,7,2,13,1,8] ∧
    PZeroAncestorDead [13,6,15,5,6,3,17] ∧
    PZeroAncestorDead [1,13,6,5,8,1,3] ∧
    PZeroAncestorDead [3,6,13,10,16,2,7] ∧
    PZeroAncestorDead [6,13,7,2,13,5,14] ∧
    PZeroAncestorDead [13,6,15,5,6,12,8] ∧
    PZeroAncestorDead [1,13,6,5,8,1,4] := by
  exact ⟨node0512,node0513,node0514,node0515,node0516,node0517,node0518,node0519,node0520,node0521,node0522,node0523,node0524,node0525,node0526,node0527,node0528,node0529,node0530,node0531,node0532,node0533,node0534,node0535,node0536,node0537,node0538,node0539,node0540,node0541,node0542,node0543⟩

#print axioms pzero_chunk16_certificate

end Actual196SourceNineE8ThirdTwelvePZeroCertificate
