import P196.Actual196SourceNineE8ThirdTwelvePZeroFramework
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk04
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk07
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk08
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk09

/-!
Bounded exact saved-graph certificate, chunk 10.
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

private theorem node0320 : PZeroAncestorDead [3,14,18,18,3,16,2] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0321 : PZeroAncestorDead [7,9,18,17,8,12,6] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,9,18,17,8,12,6] = [[3,14,18,18,3,16,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0320

private theorem node0322 : PZeroAncestorDead [3,17,8,13,14,0,13] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0323 : PZeroAncestorDead [7,14,18,7,9,2,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,14,18,7,9,2,7] = [[3,17,8,13,14,0,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0322

private theorem node0324 : PZeroAncestorDead [15,9,17,15,18,4,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,9,17,15,18,4,14] = [[7,9,18,17,8,12,6],[7,14,18,7,9,2,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0321
    · exact node0323

private theorem node0325 : PZeroAncestorDead [3,14,18,18,3,18,5] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0326 : PZeroAncestorDead [7,9,18,17,8,16,12] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,9,18,17,8,16,12] = [[3,14,18,18,3,18,5]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0325

private theorem node0327 : PZeroAncestorDead [3,17,8,13,14,2,16] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0328 : PZeroAncestorDead [7,14,18,7,9,6,12] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,14,18,7,9,6,12] = [[3,17,8,13,14,2,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0327

private theorem node0329 : PZeroAncestorDead [15,9,17,15,18,13,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,9,17,15,18,13,5] = [[7,9,18,17,8,16,12],[7,14,18,7,9,6,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0326
    · exact node0328

private theorem node0330 : PZeroAncestorDead [3,14,18,18,3,18,7] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0331 : PZeroAncestorDead [7,9,18,17,8,16,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,9,18,17,8,16,16] = [[3,14,18,18,3,18,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0330

private theorem node0332 : PZeroAncestorDead [3,17,8,13,14,2,18] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0333 : PZeroAncestorDead [7,14,18,7,9,6,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,14,18,7,9,6,17] = [[3,17,8,13,14,2,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0332

private theorem node0334 : PZeroAncestorDead [15,9,17,15,18,13,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,9,17,15,18,13,14] = [[7,9,18,17,8,16,16],[7,14,18,7,9,6,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0331
    · exact node0333

private theorem node0335 : PZeroAncestorDead [6,6,8,14,15,13,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,6,8,14,15,13,9] = [[3,3,4,7,7,16,14],[15,0,8,6,9,4,5],[15,0,8,6,9,4,14],[15,0,8,6,18,4,5],[15,0,8,6,18,4,14],[15,0,8,6,18,13,5],[15,0,8,6,18,13,14],[15,0,8,15,18,4,5],[15,0,8,15,18,4,14],[15,0,8,15,18,13,5],[15,0,8,15,18,13,14],[15,0,17,6,9,4,5],[15,0,17,6,9,4,14],[15,0,17,6,18,4,5],[15,0,17,6,18,4,14],[15,0,17,6,18,13,5],[15,0,17,6,18,13,14],[15,0,17,15,18,4,5],[15,0,17,15,18,4,14],[15,0,17,15,18,13,5],[15,0,17,15,18,13,14],[15,9,17,6,9,4,5],[15,9,17,6,9,4,14],[15,9,17,6,18,4,5],[15,9,17,6,18,4,14],[15,9,17,6,18,13,5],[15,9,17,6,18,13,14],[15,9,17,15,18,4,5],[15,9,17,15,18,4,14],[15,9,17,15,18,13,5],[15,9,17,15,18,13,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pzero_chunk07_certificate.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk07_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk07_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk07_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk07_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk07_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk08_certificate.1
    · exact pzero_chunk08_certificate.2.2.1
    · exact pzero_chunk08_certificate.2.2.2.2.1
    · exact pzero_chunk08_certificate.2.2.2.2.2.2.1
    · exact pzero_chunk08_certificate.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk08_certificate.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk08_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk08_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk08_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk08_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk08_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk08_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk08_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk08_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk08_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk09_certificate.2.2.2.2.2.2.1
    · exact pzero_chunk09_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk09_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk09_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk09_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk09_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk09_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    · exact node0324
    · exact node0329
    · exact node0334

private theorem node0336 : PZeroAncestorDead [12,12,17,9,12,7,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,12,17,9,12,7,9] = [[6,6,8,9,16,3,4],[6,6,8,14,15,13,4],[6,6,8,14,15,13,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact pzero_chunk04_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    · exact pzero_chunk07_certificate.2.2.2.2.2.2.1
    · exact node0335

private theorem node0337 : PZeroAncestorDead [1,11,11,11,18,10,1] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0338 : PZeroAncestorDead [3,3,4,4,18,1,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,3,4,4,18,1,4] = [[1,11,11,11,18,10,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0337

private theorem node0339 : PZeroAncestorDead [6,6,8,9,16,3,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,6,8,9,16,3,9] = [[3,3,4,4,18,1,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0338

private theorem node0340 : PZeroAncestorDead [1,11,11,13,3,8,6] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0341 : PZeroAncestorDead [3,3,4,7,7,16,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,3,4,7,7,16,13] = [[1,11,11,13,3,8,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0340

private theorem node0342 : PZeroAncestorDead [15,0,8,6,9,4,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,8,6,9,4,4] = [[7,10,3,13,4,2,2],[7,10,3,13,9,1,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact pzero_chunk07_certificate.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk07_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node0343 : PZeroAncestorDead [7,10,3,13,4,2,6] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,3,13,4,2,6] = [[3,15,1,6,12,0,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk07_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node0344 : PZeroAncestorDead [3,15,1,6,9,10,17] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0345 : PZeroAncestorDead [3,15,1,6,14,10,7] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0346 : PZeroAncestorDead [7,10,3,13,9,1,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,3,13,9,1,16] = [[3,15,1,6,9,10,17],[3,15,1,6,14,10,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0344
    · exact node0345

private theorem node0347 : PZeroAncestorDead [15,0,8,6,9,4,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,8,6,9,4,13] = [[7,10,3,13,4,2,6],[7,10,3,13,9,1,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0343
    · exact node0346

private theorem node0348 : PZeroAncestorDead [3,15,1,6,14,5,10] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0349 : PZeroAncestorDead [7,10,3,13,8,12,1] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,3,13,8,12,1] = [[3,15,1,6,14,5,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0348

private theorem node0350 : PZeroAncestorDead [15,0,8,6,18,4,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,8,6,18,4,4] = [[7,10,3,13,8,12,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0349

private theorem node0351 : PZeroAncestorDead [15,0,8,6,18,4,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,8,6,18,4,13] = [[7,10,3,13,8,12,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk07_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem pzero_chunk10_certificate :
    PZeroAncestorDead [3,14,18,18,3,16,2] ∧
    PZeroAncestorDead [7,9,18,17,8,12,6] ∧
    PZeroAncestorDead [3,17,8,13,14,0,13] ∧
    PZeroAncestorDead [7,14,18,7,9,2,7] ∧
    PZeroAncestorDead [15,9,17,15,18,4,14] ∧
    PZeroAncestorDead [3,14,18,18,3,18,5] ∧
    PZeroAncestorDead [7,9,18,17,8,16,12] ∧
    PZeroAncestorDead [3,17,8,13,14,2,16] ∧
    PZeroAncestorDead [7,14,18,7,9,6,12] ∧
    PZeroAncestorDead [15,9,17,15,18,13,5] ∧
    PZeroAncestorDead [3,14,18,18,3,18,7] ∧
    PZeroAncestorDead [7,9,18,17,8,16,16] ∧
    PZeroAncestorDead [3,17,8,13,14,2,18] ∧
    PZeroAncestorDead [7,14,18,7,9,6,17] ∧
    PZeroAncestorDead [15,9,17,15,18,13,14] ∧
    PZeroAncestorDead [6,6,8,14,15,13,9] ∧
    PZeroAncestorDead [12,12,17,9,12,7,9] ∧
    PZeroAncestorDead [1,11,11,11,18,10,1] ∧
    PZeroAncestorDead [3,3,4,4,18,1,4] ∧
    PZeroAncestorDead [6,6,8,9,16,3,9] ∧
    PZeroAncestorDead [1,11,11,13,3,8,6] ∧
    PZeroAncestorDead [3,3,4,7,7,16,13] ∧
    PZeroAncestorDead [15,0,8,6,9,4,4] ∧
    PZeroAncestorDead [7,10,3,13,4,2,6] ∧
    PZeroAncestorDead [3,15,1,6,9,10,17] ∧
    PZeroAncestorDead [3,15,1,6,14,10,7] ∧
    PZeroAncestorDead [7,10,3,13,9,1,16] ∧
    PZeroAncestorDead [15,0,8,6,9,4,13] ∧
    PZeroAncestorDead [3,15,1,6,14,5,10] ∧
    PZeroAncestorDead [7,10,3,13,8,12,1] ∧
    PZeroAncestorDead [15,0,8,6,18,4,4] ∧
    PZeroAncestorDead [15,0,8,6,18,4,13] := by
  exact ⟨node0320,node0321,node0322,node0323,node0324,node0325,node0326,node0327,node0328,node0329,node0330,node0331,node0332,node0333,node0334,node0335,node0336,node0337,node0338,node0339,node0340,node0341,node0342,node0343,node0344,node0345,node0346,node0347,node0348,node0349,node0350,node0351⟩

#print axioms pzero_chunk10_certificate

end Actual196SourceNineE8ThirdTwelvePZeroCertificate
