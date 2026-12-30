import P196.Actual196SourceNineE8ThirdTwelvePZeroFramework
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk08

/-!
Bounded exact saved-graph certificate, chunk 09.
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

private theorem node0288 : PZeroAncestorDead [7,9,18,12,14,1,12] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,9,18,12,14,1,12] = [[3,14,18,15,16,10,5]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk08_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem node0289 : PZeroAncestorDead [3,17,8,11,4,6,1] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0290 : PZeroAncestorDead [3,17,8,11,9,5,11] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0291 : PZeroAncestorDead [7,14,18,2,9,12,2] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,14,18,2,9,12,2] = [[3,17,8,11,4,6,1],[3,17,8,11,9,5,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0289
    · exact node0290

private theorem node0292 : PZeroAncestorDead [3,17,8,11,6,15,15] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0293 : PZeroAncestorDead [7,14,18,2,14,11,12] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,14,18,2,14,11,12] = [[3,17,8,11,6,15,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0292

private theorem node0294 : PZeroAncestorDead [15,9,17,6,9,4,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,9,17,6,9,4,5] = [[7,9,18,12,14,1,12],[7,14,18,2,9,12,2],[7,14,18,2,14,11,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact node0288
    · exact node0291
    · exact node0293

private theorem node0295 : PZeroAncestorDead [3,14,18,15,16,10,8] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0296 : PZeroAncestorDead [7,9,18,12,14,1,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,9,18,12,14,1,17] = [[3,14,18,15,16,10,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0295

private theorem node0297 : PZeroAncestorDead [3,17,8,11,4,6,3] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0298 : PZeroAncestorDead [3,17,8,11,9,5,13] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0299 : PZeroAncestorDead [7,14,18,2,9,12,6] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,14,18,2,9,12,6] = [[3,17,8,11,4,6,3],[3,17,8,11,9,5,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0297
    · exact node0298

private theorem node0300 : PZeroAncestorDead [3,17,8,11,6,15,17] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0301 : PZeroAncestorDead [7,14,18,2,14,11,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,14,18,2,14,11,16] = [[3,17,8,11,6,15,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0300

private theorem node0302 : PZeroAncestorDead [15,9,17,6,9,4,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,9,17,6,9,4,14] = [[7,9,18,12,14,1,17],[7,14,18,2,9,12,6],[7,14,18,2,14,11,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact node0296
    · exact node0299
    · exact node0301

private theorem node0303 : PZeroAncestorDead [3,14,18,15,18,15,5] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0304 : PZeroAncestorDead [7,9,18,12,18,11,12] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,9,18,12,18,11,12] = [[3,14,18,15,18,15,5]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0303

private theorem node0305 : PZeroAncestorDead [15,9,17,6,18,4,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,9,17,6,18,4,5] = [[7,9,18,12,18,11,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0304

private theorem node0306 : PZeroAncestorDead [3,14,18,15,18,15,7] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0307 : PZeroAncestorDead [7,9,18,12,18,11,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,9,18,12,18,11,16] = [[3,14,18,15,18,15,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0306

private theorem node0308 : PZeroAncestorDead [15,9,17,6,18,4,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,9,17,6,18,4,14] = [[7,9,18,12,18,11,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0307

private theorem node0309 : PZeroAncestorDead [3,14,18,15,18,17,10] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0310 : PZeroAncestorDead [7,9,18,12,18,16,2] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,9,18,12,18,16,2] = [[3,14,18,15,18,17,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0309

private theorem node0311 : PZeroAncestorDead [15,9,17,6,18,13,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,9,17,6,18,13,5] = [[7,9,18,12,18,16,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0310

private theorem node0312 : PZeroAncestorDead [3,14,18,15,18,17,12] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0313 : PZeroAncestorDead [7,9,18,12,18,16,6] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,9,18,12,18,16,6] = [[3,14,18,15,18,17,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0312

private theorem node0314 : PZeroAncestorDead [15,9,17,6,18,13,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,9,17,6,18,13,14] = [[7,9,18,12,18,16,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0313

private theorem node0315 : PZeroAncestorDead [3,14,18,18,3,16,0] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0316 : PZeroAncestorDead [7,9,18,17,8,12,2] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,9,18,17,8,12,2] = [[3,14,18,18,3,16,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0315

private theorem node0317 : PZeroAncestorDead [3,17,8,13,14,0,11] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0318 : PZeroAncestorDead [7,14,18,7,9,2,2] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,14,18,7,9,2,2] = [[3,17,8,13,14,0,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0317

private theorem node0319 : PZeroAncestorDead [15,9,17,15,18,4,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,9,17,15,18,4,5] = [[7,9,18,17,8,12,2],[7,14,18,7,9,2,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0316
    · exact node0318

theorem pzero_chunk09_certificate :
    PZeroAncestorDead [7,9,18,12,14,1,12] ∧
    PZeroAncestorDead [3,17,8,11,4,6,1] ∧
    PZeroAncestorDead [3,17,8,11,9,5,11] ∧
    PZeroAncestorDead [7,14,18,2,9,12,2] ∧
    PZeroAncestorDead [3,17,8,11,6,15,15] ∧
    PZeroAncestorDead [7,14,18,2,14,11,12] ∧
    PZeroAncestorDead [15,9,17,6,9,4,5] ∧
    PZeroAncestorDead [3,14,18,15,16,10,8] ∧
    PZeroAncestorDead [7,9,18,12,14,1,17] ∧
    PZeroAncestorDead [3,17,8,11,4,6,3] ∧
    PZeroAncestorDead [3,17,8,11,9,5,13] ∧
    PZeroAncestorDead [7,14,18,2,9,12,6] ∧
    PZeroAncestorDead [3,17,8,11,6,15,17] ∧
    PZeroAncestorDead [7,14,18,2,14,11,16] ∧
    PZeroAncestorDead [15,9,17,6,9,4,14] ∧
    PZeroAncestorDead [3,14,18,15,18,15,5] ∧
    PZeroAncestorDead [7,9,18,12,18,11,12] ∧
    PZeroAncestorDead [15,9,17,6,18,4,5] ∧
    PZeroAncestorDead [3,14,18,15,18,15,7] ∧
    PZeroAncestorDead [7,9,18,12,18,11,16] ∧
    PZeroAncestorDead [15,9,17,6,18,4,14] ∧
    PZeroAncestorDead [3,14,18,15,18,17,10] ∧
    PZeroAncestorDead [7,9,18,12,18,16,2] ∧
    PZeroAncestorDead [15,9,17,6,18,13,5] ∧
    PZeroAncestorDead [3,14,18,15,18,17,12] ∧
    PZeroAncestorDead [7,9,18,12,18,16,6] ∧
    PZeroAncestorDead [15,9,17,6,18,13,14] ∧
    PZeroAncestorDead [3,14,18,18,3,16,0] ∧
    PZeroAncestorDead [7,9,18,17,8,12,2] ∧
    PZeroAncestorDead [3,17,8,13,14,0,11] ∧
    PZeroAncestorDead [7,14,18,7,9,2,2] ∧
    PZeroAncestorDead [15,9,17,15,18,4,5] := by
  exact ⟨node0288,node0289,node0290,node0291,node0292,node0293,node0294,node0295,node0296,node0297,node0298,node0299,node0300,node0301,node0302,node0303,node0304,node0305,node0306,node0307,node0308,node0309,node0310,node0311,node0312,node0313,node0314,node0315,node0316,node0317,node0318,node0319⟩

#print axioms pzero_chunk09_certificate

end Actual196SourceNineE8ThirdTwelvePZeroCertificate
