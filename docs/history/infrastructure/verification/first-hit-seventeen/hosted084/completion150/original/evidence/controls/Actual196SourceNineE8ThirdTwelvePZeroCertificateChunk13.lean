import P196.Actual196SourceNineE8ThirdTwelvePZeroFramework
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk12

/-!
Bounded exact saved-graph certificate, chunk 13.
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

private theorem node0416 : PZeroAncestorDead [15,0,8,6,18,8,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,8,6,18,8,9] = [[7,10,3,13,8,14,4],[7,10,3,13,8,14,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact pzero_chunk12_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk12_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem node0417 : PZeroAncestorDead [7,10,3,17,18,13,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,3,17,18,13,14] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0418 : PZeroAncestorDead [15,0,8,15,18,8,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,8,15,18,8,9] = [[7,10,3,17,18,13,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0417

private theorem node0419 : PZeroAncestorDead [3,15,3,11,11,16,11] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0420 : PZeroAncestorDead [7,10,8,3,4,14,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,8,3,4,14,4] = [[3,15,3,11,11,16,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0419

private theorem node0421 : PZeroAncestorDead [3,15,3,11,11,16,14] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0422 : PZeroAncestorDead [7,10,8,3,4,14,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,8,3,4,14,9] = [[3,15,3,11,11,16,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0421

private theorem node0423 : PZeroAncestorDead [15,0,17,6,9,8,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,17,6,9,8,9] = [[7,10,8,3,4,14,4],[7,10,8,3,4,14,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0420
    · exact node0422

private theorem node0424 : PZeroAncestorDead [3,15,3,11,14,1,12] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0425 : PZeroAncestorDead [7,10,8,3,9,4,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,8,3,9,4,4] = [[3,15,3,11,14,1,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0424

private theorem node0426 : PZeroAncestorDead [15,0,17,6,18,8,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,17,6,18,8,9] = [[7,10,8,3,9,4,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0425

private theorem node0427 : PZeroAncestorDead [15,0,17,15,18,8,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,17,15,18,8,9] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0428 : PZeroAncestorDead [3,14,18,15,16,11,4] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0429 : PZeroAncestorDead [3,14,18,15,16,11,9] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0430 : PZeroAncestorDead [7,9,18,12,14,3,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,9,18,12,14,3,9] = [[3,14,18,15,16,11,4],[3,14,18,15,16,11,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0428
    · exact node0429

private theorem node0431 : PZeroAncestorDead [3,14,18,15,16,11,6] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0432 : PZeroAncestorDead [7,9,18,12,14,3,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,9,18,12,14,3,14] = [[3,14,18,15,16,11,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0431

private theorem node0433 : PZeroAncestorDead [3,17,8,11,4,7,2] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0434 : PZeroAncestorDead [3,17,8,11,9,6,12] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0435 : PZeroAncestorDead [7,14,18,2,9,14,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,14,18,2,9,14,4] = [[3,17,8,11,4,7,2],[3,17,8,11,9,6,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0433
    · exact node0434

private theorem node0436 : PZeroAncestorDead [3,17,8,11,4,7,4] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0437 : PZeroAncestorDead [3,17,8,11,9,6,9] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0438 : PZeroAncestorDead [3,17,8,11,9,6,14] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0439 : PZeroAncestorDead [7,14,18,2,9,14,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,14,18,2,9,14,9] = [[3,17,8,11,4,7,4],[3,17,8,11,9,6,9],[3,17,8,11,9,6,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact node0436
    · exact node0437
    · exact node0438

private theorem node0440 : PZeroAncestorDead [3,17,8,11,6,16,16] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0441 : PZeroAncestorDead [7,14,18,2,14,13,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,14,18,2,14,13,14] = [[3,17,8,11,6,16,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0440

private theorem node0442 : PZeroAncestorDead [15,9,17,6,9,8,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,9,17,6,9,8,9] = [[7,9,18,12,14,3,9],[7,9,18,12,14,3,14],[7,14,18,2,9,14,4],[7,14,18,2,9,14,9],[7,14,18,2,14,13,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact node0430
    · exact node0432
    · exact node0435
    · exact node0439
    · exact node0441

private theorem node0443 : PZeroAncestorDead [3,14,18,15,18,16,6] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0444 : PZeroAncestorDead [7,9,18,12,18,13,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,9,18,12,18,13,14] = [[3,14,18,15,18,16,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0443

private theorem node0445 : PZeroAncestorDead [15,9,17,6,18,8,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,9,17,6,18,8,9] = [[7,9,18,12,18,13,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0444

private theorem node0446 : PZeroAncestorDead [3,14,18,18,3,17,1] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0447 : PZeroAncestorDead [7,9,18,17,8,14,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,9,18,17,8,14,4] = [[3,14,18,18,3,17,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0446

theorem pzero_chunk13_certificate :
    PZeroAncestorDead [15,0,8,6,18,8,9] ∧
    PZeroAncestorDead [7,10,3,17,18,13,14] ∧
    PZeroAncestorDead [15,0,8,15,18,8,9] ∧
    PZeroAncestorDead [3,15,3,11,11,16,11] ∧
    PZeroAncestorDead [7,10,8,3,4,14,4] ∧
    PZeroAncestorDead [3,15,3,11,11,16,14] ∧
    PZeroAncestorDead [7,10,8,3,4,14,9] ∧
    PZeroAncestorDead [15,0,17,6,9,8,9] ∧
    PZeroAncestorDead [3,15,3,11,14,1,12] ∧
    PZeroAncestorDead [7,10,8,3,9,4,4] ∧
    PZeroAncestorDead [15,0,17,6,18,8,9] ∧
    PZeroAncestorDead [15,0,17,15,18,8,9] ∧
    PZeroAncestorDead [3,14,18,15,16,11,4] ∧
    PZeroAncestorDead [3,14,18,15,16,11,9] ∧
    PZeroAncestorDead [7,9,18,12,14,3,9] ∧
    PZeroAncestorDead [3,14,18,15,16,11,6] ∧
    PZeroAncestorDead [7,9,18,12,14,3,14] ∧
    PZeroAncestorDead [3,17,8,11,4,7,2] ∧
    PZeroAncestorDead [3,17,8,11,9,6,12] ∧
    PZeroAncestorDead [7,14,18,2,9,14,4] ∧
    PZeroAncestorDead [3,17,8,11,4,7,4] ∧
    PZeroAncestorDead [3,17,8,11,9,6,9] ∧
    PZeroAncestorDead [3,17,8,11,9,6,14] ∧
    PZeroAncestorDead [7,14,18,2,9,14,9] ∧
    PZeroAncestorDead [3,17,8,11,6,16,16] ∧
    PZeroAncestorDead [7,14,18,2,14,13,14] ∧
    PZeroAncestorDead [15,9,17,6,9,8,9] ∧
    PZeroAncestorDead [3,14,18,15,18,16,6] ∧
    PZeroAncestorDead [7,9,18,12,18,13,14] ∧
    PZeroAncestorDead [15,9,17,6,18,8,9] ∧
    PZeroAncestorDead [3,14,18,18,3,17,1] ∧
    PZeroAncestorDead [7,9,18,17,8,14,4] := by
  exact ⟨node0416,node0417,node0418,node0419,node0420,node0421,node0422,node0423,node0424,node0425,node0426,node0427,node0428,node0429,node0430,node0431,node0432,node0433,node0434,node0435,node0436,node0437,node0438,node0439,node0440,node0441,node0442,node0443,node0444,node0445,node0446,node0447⟩

#print axioms pzero_chunk13_certificate

end Actual196SourceNineE8ThirdTwelvePZeroCertificate
