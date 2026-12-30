import P196.Actual196SourceNineE8ThirdTwelvePZeroFramework
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk07
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk08
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk09

/-!
Bounded exact saved-graph certificate, chunk 11.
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

private theorem node0352 : PZeroAncestorDead [3,15,1,6,14,7,15] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0353 : PZeroAncestorDead [7,10,3,13,8,16,11] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,3,13,8,16,11] = [[3,15,1,6,14,7,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0352

private theorem node0354 : PZeroAncestorDead [15,0,8,6,18,13,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,8,6,18,13,4] = [[7,10,3,13,8,16,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0353

private theorem node0355 : PZeroAncestorDead [15,0,8,6,18,13,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,8,6,18,13,13] = [[7,10,3,13,8,16,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk07_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem node0356 : PZeroAncestorDead [7,10,3,17,18,11,11] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,3,17,18,11,11] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0357 : PZeroAncestorDead [15,0,8,15,18,4,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,8,15,18,4,4] = [[7,10,3,17,18,11,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0356

private theorem node0358 : PZeroAncestorDead [15,0,8,15,18,4,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,8,15,18,4,13] = [[7,10,3,17,18,11,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk08_certificate.2.2.2.1

private theorem node0359 : PZeroAncestorDead [7,10,3,17,18,16,1] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,3,17,18,16,1] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0360 : PZeroAncestorDead [15,0,8,15,18,13,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,8,15,18,13,4] = [[7,10,3,17,18,16,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0359

private theorem node0361 : PZeroAncestorDead [15,0,8,15,18,13,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,8,15,18,13,13] = [[7,10,3,17,18,16,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk08_certificate.2.2.2.2.2.2.2.1

private theorem node0362 : PZeroAncestorDead [7,10,8,3,4,12,1] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,8,3,4,12,1] = [[3,15,3,11,11,15,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk08_certificate.2.2.2.2.2.2.2.2.2.1

private theorem node0363 : PZeroAncestorDead [15,0,17,6,9,4,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,17,6,9,4,4] = [[7,10,8,3,4,12,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0362

private theorem node0364 : PZeroAncestorDead [15,0,17,6,9,4,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,17,6,9,4,13] = [[7,10,8,3,4,12,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk08_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node0365 : PZeroAncestorDead [15,0,17,6,18,4,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,17,6,18,4,4] = [[7,10,8,3,9,2,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk08_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node0366 : PZeroAncestorDead [7,10,8,3,9,2,6] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,8,3,9,2,6] = [[3,15,3,11,14,0,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk08_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node0367 : PZeroAncestorDead [15,0,17,6,18,4,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,17,6,18,4,13] = [[7,10,8,3,9,2,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0366

private theorem node0368 : PZeroAncestorDead [15,0,17,6,18,13,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,17,6,18,13,4] = [[7,10,8,3,9,6,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk08_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node0369 : PZeroAncestorDead [7,10,8,3,9,6,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,8,3,9,6,16] = [[3,15,3,11,14,2,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk08_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node0370 : PZeroAncestorDead [15,0,17,6,18,13,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,17,6,18,13,13] = [[7,10,8,3,9,6,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0369

private theorem node0371 : PZeroAncestorDead [15,0,17,15,18,4,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,17,15,18,4,4] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0372 : PZeroAncestorDead [15,0,17,15,18,4,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,17,15,18,4,13] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0373 : PZeroAncestorDead [15,0,17,15,18,13,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,17,15,18,13,4] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0374 : PZeroAncestorDead [15,0,17,15,18,13,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,17,15,18,13,13] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0375 : PZeroAncestorDead [3,17,8,11,4,6,0] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0376 : PZeroAncestorDead [3,17,8,11,9,5,10] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0377 : PZeroAncestorDead [7,14,18,2,9,12,1] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,14,18,2,9,12,1] = [[3,17,8,11,4,6,0],[3,17,8,11,9,5,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0375
    · exact node0376

private theorem node0378 : PZeroAncestorDead [7,14,18,2,14,11,11] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,14,18,2,14,11,11] = [[3,17,8,11,6,15,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk09_certificate.2.2.2.2.1

private theorem node0379 : PZeroAncestorDead [15,9,17,6,9,4,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,9,17,6,9,4,4] = [[7,9,18,12,14,1,12],[7,14,18,2,9,12,1],[7,14,18,2,14,11,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact pzero_chunk09_certificate.1
    · exact node0377
    · exact node0378

private theorem node0380 : PZeroAncestorDead [3,14,18,15,16,10,7] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0381 : PZeroAncestorDead [7,9,18,12,14,1,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,9,18,12,14,1,16] = [[3,14,18,15,16,10,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0380

private theorem node0382 : PZeroAncestorDead [15,9,17,6,9,4,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,9,17,6,9,4,13] = [[7,9,18,12,14,1,16],[7,14,18,2,9,12,6],[7,14,18,2,14,11,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact node0381
    · exact pzero_chunk09_certificate.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk09_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node0383 : PZeroAncestorDead [7,9,18,12,18,11,11] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,9,18,12,18,11,11] = [[3,14,18,15,18,15,5]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk09_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem pzero_chunk11_certificate :
    PZeroAncestorDead [3,15,1,6,14,7,15] ∧
    PZeroAncestorDead [7,10,3,13,8,16,11] ∧
    PZeroAncestorDead [15,0,8,6,18,13,4] ∧
    PZeroAncestorDead [15,0,8,6,18,13,13] ∧
    PZeroAncestorDead [7,10,3,17,18,11,11] ∧
    PZeroAncestorDead [15,0,8,15,18,4,4] ∧
    PZeroAncestorDead [15,0,8,15,18,4,13] ∧
    PZeroAncestorDead [7,10,3,17,18,16,1] ∧
    PZeroAncestorDead [15,0,8,15,18,13,4] ∧
    PZeroAncestorDead [15,0,8,15,18,13,13] ∧
    PZeroAncestorDead [7,10,8,3,4,12,1] ∧
    PZeroAncestorDead [15,0,17,6,9,4,4] ∧
    PZeroAncestorDead [15,0,17,6,9,4,13] ∧
    PZeroAncestorDead [15,0,17,6,18,4,4] ∧
    PZeroAncestorDead [7,10,8,3,9,2,6] ∧
    PZeroAncestorDead [15,0,17,6,18,4,13] ∧
    PZeroAncestorDead [15,0,17,6,18,13,4] ∧
    PZeroAncestorDead [7,10,8,3,9,6,16] ∧
    PZeroAncestorDead [15,0,17,6,18,13,13] ∧
    PZeroAncestorDead [15,0,17,15,18,4,4] ∧
    PZeroAncestorDead [15,0,17,15,18,4,13] ∧
    PZeroAncestorDead [15,0,17,15,18,13,4] ∧
    PZeroAncestorDead [15,0,17,15,18,13,13] ∧
    PZeroAncestorDead [3,17,8,11,4,6,0] ∧
    PZeroAncestorDead [3,17,8,11,9,5,10] ∧
    PZeroAncestorDead [7,14,18,2,9,12,1] ∧
    PZeroAncestorDead [7,14,18,2,14,11,11] ∧
    PZeroAncestorDead [15,9,17,6,9,4,4] ∧
    PZeroAncestorDead [3,14,18,15,16,10,7] ∧
    PZeroAncestorDead [7,9,18,12,14,1,16] ∧
    PZeroAncestorDead [15,9,17,6,9,4,13] ∧
    PZeroAncestorDead [7,9,18,12,18,11,11] := by
  exact ⟨node0352,node0353,node0354,node0355,node0356,node0357,node0358,node0359,node0360,node0361,node0362,node0363,node0364,node0365,node0366,node0367,node0368,node0369,node0370,node0371,node0372,node0373,node0374,node0375,node0376,node0377,node0378,node0379,node0380,node0381,node0382,node0383⟩

#print axioms pzero_chunk11_certificate

end Actual196SourceNineE8ThirdTwelvePZeroCertificate
