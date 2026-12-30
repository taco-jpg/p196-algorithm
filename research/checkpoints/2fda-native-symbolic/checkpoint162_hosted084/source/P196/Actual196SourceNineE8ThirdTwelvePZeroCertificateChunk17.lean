import P196.Actual196SourceNineE8ThirdTwelvePZeroFramework
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk16

/-!
Bounded exact saved-graph certificate, chunk 17.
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

private theorem node0544 : PZeroAncestorDead [3,6,13,10,16,2,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,10,16,2,9] = [[1,13,6,5,8,1,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk16_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem node0545 : PZeroAncestorDead [6,13,7,2,13,5,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,2,13,5,18] = [[3,6,13,10,16,2,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0544

private theorem node0546 : PZeroAncestorDead [13,6,15,5,6,12,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,5,6,12,17] = [[6,13,7,2,13,5,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0545

private theorem node0547 : PZeroAncestorDead [1,13,6,5,9,2,10] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0548 : PZeroAncestorDead [3,6,13,10,18,5,1] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,10,18,5,1] = [[1,13,6,5,9,2,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0547

private theorem node0549 : PZeroAncestorDead [6,13,7,2,17,11,3] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,2,17,11,3] = [[3,6,13,10,18,5,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0548

private theorem node0550 : PZeroAncestorDead [13,6,15,5,15,3,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,5,15,3,8] = [[6,13,7,2,17,11,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0549

private theorem node0551 : PZeroAncestorDead [1,13,6,5,9,2,12] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0552 : PZeroAncestorDead [3,6,13,10,18,5,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,10,18,5,4] = [[1,13,6,5,9,2,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0551

private theorem node0553 : PZeroAncestorDead [6,13,7,2,17,11,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,2,17,11,8] = [[3,6,13,10,18,5,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0552

private theorem node0554 : PZeroAncestorDead [13,6,15,5,15,3,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,5,15,3,17] = [[6,13,7,2,17,11,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0553

private theorem node0555 : PZeroAncestorDead [1,13,6,5,9,3,13] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0556 : PZeroAncestorDead [3,6,13,10,18,7,6] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,10,18,7,6] = [[1,13,6,5,9,3,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0555

private theorem node0557 : PZeroAncestorDead [6,13,7,2,17,15,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,2,17,15,13] = [[3,6,13,10,18,7,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0556

private theorem node0558 : PZeroAncestorDead [13,6,15,5,15,12,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,5,15,12,8] = [[6,13,7,2,17,15,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0557

private theorem node0559 : PZeroAncestorDead [1,13,6,5,9,3,9] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0560 : PZeroAncestorDead [1,13,6,5,9,3,14] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0561 : PZeroAncestorDead [3,6,13,10,18,7,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,10,18,7,9] = [[1,13,6,5,9,3,9],[1,13,6,5,9,3,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0559
    · exact node0560

private theorem node0562 : PZeroAncestorDead [6,13,7,2,17,15,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,2,17,15,18] = [[3,6,13,10,18,7,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0561

private theorem node0563 : PZeroAncestorDead [13,6,15,5,15,12,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,5,15,12,17] = [[6,13,7,2,17,15,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0562

private theorem node0564 : PZeroAncestorDead [1,13,6,6,10,9,18] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0565 : PZeroAncestorDead [3,6,13,13,1,0,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,13,1,0,17] = [[1,13,6,6,10,9,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0564

private theorem node0566 : PZeroAncestorDead [6,13,7,7,3,1,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,7,3,1,14] = [[3,6,13,13,1,0,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0565

private theorem node0567 : PZeroAncestorDead [13,6,15,14,6,3,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,14,6,3,8] = [[6,13,7,7,3,1,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0566

private theorem node0568 : PZeroAncestorDead [6,13,7,7,3,1,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,7,3,1,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0569 : PZeroAncestorDead [13,6,15,14,6,3,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,14,6,3,17] = [[6,13,7,7,3,1,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0568

private theorem node0570 : PZeroAncestorDead [1,13,6,6,10,11,0] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0571 : PZeroAncestorDead [3,6,13,13,1,3,2] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,13,1,3,2] = [[1,13,6,6,10,11,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0570

private theorem node0572 : PZeroAncestorDead [6,13,7,7,3,6,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,7,3,6,4] = [[3,6,13,13,1,3,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0571

private theorem node0573 : PZeroAncestorDead [13,6,15,14,6,12,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,14,6,12,8] = [[6,13,7,7,3,6,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0572

private theorem node0574 : PZeroAncestorDead [1,13,6,6,10,11,1] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0575 : PZeroAncestorDead [3,6,13,13,1,3,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,13,1,3,4] = [[1,13,6,6,10,11,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0574

theorem pzero_chunk17_certificate :
    PZeroAncestorDead [3,6,13,10,16,2,9] ∧
    PZeroAncestorDead [6,13,7,2,13,5,18] ∧
    PZeroAncestorDead [13,6,15,5,6,12,17] ∧
    PZeroAncestorDead [1,13,6,5,9,2,10] ∧
    PZeroAncestorDead [3,6,13,10,18,5,1] ∧
    PZeroAncestorDead [6,13,7,2,17,11,3] ∧
    PZeroAncestorDead [13,6,15,5,15,3,8] ∧
    PZeroAncestorDead [1,13,6,5,9,2,12] ∧
    PZeroAncestorDead [3,6,13,10,18,5,4] ∧
    PZeroAncestorDead [6,13,7,2,17,11,8] ∧
    PZeroAncestorDead [13,6,15,5,15,3,17] ∧
    PZeroAncestorDead [1,13,6,5,9,3,13] ∧
    PZeroAncestorDead [3,6,13,10,18,7,6] ∧
    PZeroAncestorDead [6,13,7,2,17,15,13] ∧
    PZeroAncestorDead [13,6,15,5,15,12,8] ∧
    PZeroAncestorDead [1,13,6,5,9,3,9] ∧
    PZeroAncestorDead [1,13,6,5,9,3,14] ∧
    PZeroAncestorDead [3,6,13,10,18,7,9] ∧
    PZeroAncestorDead [6,13,7,2,17,15,18] ∧
    PZeroAncestorDead [13,6,15,5,15,12,17] ∧
    PZeroAncestorDead [1,13,6,6,10,9,18] ∧
    PZeroAncestorDead [3,6,13,13,1,0,17] ∧
    PZeroAncestorDead [6,13,7,7,3,1,14] ∧
    PZeroAncestorDead [13,6,15,14,6,3,8] ∧
    PZeroAncestorDead [6,13,7,7,3,1,18] ∧
    PZeroAncestorDead [13,6,15,14,6,3,17] ∧
    PZeroAncestorDead [1,13,6,6,10,11,0] ∧
    PZeroAncestorDead [3,6,13,13,1,3,2] ∧
    PZeroAncestorDead [6,13,7,7,3,6,4] ∧
    PZeroAncestorDead [13,6,15,14,6,12,8] ∧
    PZeroAncestorDead [1,13,6,6,10,11,1] ∧
    PZeroAncestorDead [3,6,13,13,1,3,4] := by
  exact ⟨node0544,node0545,node0546,node0547,node0548,node0549,node0550,node0551,node0552,node0553,node0554,node0555,node0556,node0557,node0558,node0559,node0560,node0561,node0562,node0563,node0564,node0565,node0566,node0567,node0568,node0569,node0570,node0571,node0572,node0573,node0574,node0575⟩

#print axioms pzero_chunk17_certificate

end Actual196SourceNineE8ThirdTwelvePZeroCertificate
