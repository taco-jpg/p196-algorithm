import P196.Actual196SourceNineE8ThirdTwelvePZeroFramework
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk18

/-!
Bounded exact saved-graph certificate, chunk 19.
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

private theorem node0608 : PZeroAncestorDead [6,17,12,12,7,1,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,12,7,1,18] = [[3,8,16,5,13,10,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk18_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem node0609 : PZeroAncestorDead [13,15,6,5,15,3,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,5,15,3,17] = [[6,17,12,12,7,1,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0608

private theorem node0610 : PZeroAncestorDead [3,8,16,5,13,12,11] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0611 : PZeroAncestorDead [6,17,12,12,7,6,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,12,7,6,4] = [[3,8,16,5,13,12,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0610

private theorem node0612 : PZeroAncestorDead [13,15,6,5,15,12,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,5,15,12,8] = [[6,17,12,12,7,6,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0611

private theorem node0613 : PZeroAncestorDead [3,8,16,5,13,12,13] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0614 : PZeroAncestorDead [6,17,12,12,7,6,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,12,7,6,8] = [[3,8,16,5,13,12,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0613

private theorem node0615 : PZeroAncestorDead [13,15,6,5,15,12,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,5,15,12,17] = [[6,17,12,12,7,6,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0614

private theorem node0616 : PZeroAncestorDead [3,8,16,7,16,5,1] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0617 : PZeroAncestorDead [6,17,12,16,12,11,3] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,16,12,11,3] = [[3,8,16,7,16,5,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0616

private theorem node0618 : PZeroAncestorDead [13,15,6,14,6,3,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,14,6,3,8] = [[6,17,12,16,12,11,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0617

private theorem node0619 : PZeroAncestorDead [3,8,16,7,16,5,4] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0620 : PZeroAncestorDead [6,17,12,16,12,11,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,16,12,11,8] = [[3,8,16,7,16,5,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0619

private theorem node0621 : PZeroAncestorDead [13,15,6,14,6,3,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,14,6,3,17] = [[6,17,12,16,12,11,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0620

private theorem node0622 : PZeroAncestorDead [3,8,16,7,16,7,6] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0623 : PZeroAncestorDead [6,17,12,16,12,15,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,16,12,15,13] = [[3,8,16,7,16,7,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0622

private theorem node0624 : PZeroAncestorDead [13,15,6,14,6,12,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,14,6,12,8] = [[6,17,12,16,12,15,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0623

private theorem node0625 : PZeroAncestorDead [3,8,16,7,16,7,9] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0626 : PZeroAncestorDead [6,17,12,16,12,15,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,16,12,15,18] = [[3,8,16,7,16,7,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0625

private theorem node0627 : PZeroAncestorDead [13,15,6,14,6,12,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,14,6,12,17] = [[6,17,12,16,12,15,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0626

private theorem node0628 : PZeroAncestorDead [3,8,16,7,18,10,1] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0629 : PZeroAncestorDead [6,17,12,16,17,1,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,16,17,1,4] = [[3,8,16,7,18,10,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0628

private theorem node0630 : PZeroAncestorDead [13,15,6,14,15,3,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,14,15,3,8] = [[6,17,12,16,17,1,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0629

private theorem node0631 : PZeroAncestorDead [3,8,16,7,18,10,3] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0632 : PZeroAncestorDead [6,17,12,16,17,1,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,16,17,1,8] = [[3,8,16,7,18,10,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0631

private theorem node0633 : PZeroAncestorDead [13,15,6,14,15,3,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,14,15,3,17] = [[6,17,12,16,17,1,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0632

private theorem node0634 : PZeroAncestorDead [3,8,16,7,18,12,6] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0635 : PZeroAncestorDead [6,17,12,16,17,5,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,16,17,5,14] = [[3,8,16,7,18,12,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0634

private theorem node0636 : PZeroAncestorDead [13,15,6,14,15,12,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,14,15,12,8] = [[6,17,12,16,17,5,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0635

private theorem node0637 : PZeroAncestorDead [3,8,16,7,18,12,8] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0638 : PZeroAncestorDead [6,17,12,16,17,5,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,16,17,5,18] = [[3,8,16,7,18,12,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0637

private theorem node0639 : PZeroAncestorDead [13,15,6,14,15,12,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,14,15,12,17] = [[6,17,12,16,17,5,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0638

theorem pzero_chunk19_certificate :
    PZeroAncestorDead [6,17,12,12,7,1,18] ∧
    PZeroAncestorDead [13,15,6,5,15,3,17] ∧
    PZeroAncestorDead [3,8,16,5,13,12,11] ∧
    PZeroAncestorDead [6,17,12,12,7,6,4] ∧
    PZeroAncestorDead [13,15,6,5,15,12,8] ∧
    PZeroAncestorDead [3,8,16,5,13,12,13] ∧
    PZeroAncestorDead [6,17,12,12,7,6,8] ∧
    PZeroAncestorDead [13,15,6,5,15,12,17] ∧
    PZeroAncestorDead [3,8,16,7,16,5,1] ∧
    PZeroAncestorDead [6,17,12,16,12,11,3] ∧
    PZeroAncestorDead [13,15,6,14,6,3,8] ∧
    PZeroAncestorDead [3,8,16,7,16,5,4] ∧
    PZeroAncestorDead [6,17,12,16,12,11,8] ∧
    PZeroAncestorDead [13,15,6,14,6,3,17] ∧
    PZeroAncestorDead [3,8,16,7,16,7,6] ∧
    PZeroAncestorDead [6,17,12,16,12,15,13] ∧
    PZeroAncestorDead [13,15,6,14,6,12,8] ∧
    PZeroAncestorDead [3,8,16,7,16,7,9] ∧
    PZeroAncestorDead [6,17,12,16,12,15,18] ∧
    PZeroAncestorDead [13,15,6,14,6,12,17] ∧
    PZeroAncestorDead [3,8,16,7,18,10,1] ∧
    PZeroAncestorDead [6,17,12,16,17,1,4] ∧
    PZeroAncestorDead [13,15,6,14,15,3,8] ∧
    PZeroAncestorDead [3,8,16,7,18,10,3] ∧
    PZeroAncestorDead [6,17,12,16,17,1,8] ∧
    PZeroAncestorDead [13,15,6,14,15,3,17] ∧
    PZeroAncestorDead [3,8,16,7,18,12,6] ∧
    PZeroAncestorDead [6,17,12,16,17,5,14] ∧
    PZeroAncestorDead [13,15,6,14,15,12,8] ∧
    PZeroAncestorDead [3,8,16,7,18,12,8] ∧
    PZeroAncestorDead [6,17,12,16,17,5,18] ∧
    PZeroAncestorDead [13,15,6,14,15,12,17] := by
  exact ⟨node0608,node0609,node0610,node0611,node0612,node0613,node0614,node0615,node0616,node0617,node0618,node0619,node0620,node0621,node0622,node0623,node0624,node0625,node0626,node0627,node0628,node0629,node0630,node0631,node0632,node0633,node0634,node0635,node0636,node0637,node0638,node0639⟩

#print axioms pzero_chunk19_certificate

end Actual196SourceNineE8ThirdTwelvePZeroCertificate
