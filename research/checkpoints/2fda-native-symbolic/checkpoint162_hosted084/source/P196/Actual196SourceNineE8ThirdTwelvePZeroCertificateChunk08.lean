import P196.Actual196SourceNineE8ThirdTwelvePZeroFramework
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk07

/-!
Bounded exact saved-graph certificate, chunk 08.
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

private theorem node0256 : PZeroAncestorDead [15,0,8,6,18,13,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,8,6,18,13,14] = [[7,10,3,13,8,16,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk07_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem node0257 : PZeroAncestorDead [7,10,3,17,18,11,12] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,3,17,18,11,12] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0258 : PZeroAncestorDead [15,0,8,15,18,4,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,8,15,18,4,5] = [[7,10,3,17,18,11,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0257

private theorem node0259 : PZeroAncestorDead [7,10,3,17,18,11,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,3,17,18,11,16] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0260 : PZeroAncestorDead [15,0,8,15,18,4,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,8,15,18,4,14] = [[7,10,3,17,18,11,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0259

private theorem node0261 : PZeroAncestorDead [7,10,3,17,18,16,2] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,3,17,18,16,2] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0262 : PZeroAncestorDead [15,0,8,15,18,13,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,8,15,18,13,5] = [[7,10,3,17,18,16,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0261

private theorem node0263 : PZeroAncestorDead [7,10,3,17,18,16,6] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,3,17,18,16,6] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0264 : PZeroAncestorDead [15,0,8,15,18,13,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,8,15,18,13,14] = [[7,10,3,17,18,16,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0263

private theorem node0265 : PZeroAncestorDead [3,15,3,11,11,15,10] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0266 : PZeroAncestorDead [7,10,8,3,4,12,2] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,8,3,4,12,2] = [[3,15,3,11,11,15,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0265

private theorem node0267 : PZeroAncestorDead [15,0,17,6,9,4,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,17,6,9,4,5] = [[7,10,8,3,4,12,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0266

private theorem node0268 : PZeroAncestorDead [3,15,3,11,11,15,12] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0269 : PZeroAncestorDead [7,10,8,3,4,12,6] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,8,3,4,12,6] = [[3,15,3,11,11,15,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0268

private theorem node0270 : PZeroAncestorDead [15,0,17,6,9,4,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,17,6,9,4,14] = [[7,10,8,3,4,12,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0269

private theorem node0271 : PZeroAncestorDead [3,15,3,11,14,0,11] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0272 : PZeroAncestorDead [7,10,8,3,9,2,2] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,8,3,9,2,2] = [[3,15,3,11,14,0,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0271

private theorem node0273 : PZeroAncestorDead [15,0,17,6,18,4,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,17,6,18,4,5] = [[7,10,8,3,9,2,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0272

private theorem node0274 : PZeroAncestorDead [3,15,3,11,14,0,13] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0275 : PZeroAncestorDead [7,10,8,3,9,2,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,8,3,9,2,7] = [[3,15,3,11,14,0,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0274

private theorem node0276 : PZeroAncestorDead [15,0,17,6,18,4,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,17,6,18,4,14] = [[7,10,8,3,9,2,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0275

private theorem node0277 : PZeroAncestorDead [3,15,3,11,14,2,16] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0278 : PZeroAncestorDead [7,10,8,3,9,6,12] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,8,3,9,6,12] = [[3,15,3,11,14,2,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0277

private theorem node0279 : PZeroAncestorDead [15,0,17,6,18,13,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,17,6,18,13,5] = [[7,10,8,3,9,6,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0278

private theorem node0280 : PZeroAncestorDead [3,15,3,11,14,2,18] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0281 : PZeroAncestorDead [7,10,8,3,9,6,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,8,3,9,6,17] = [[3,15,3,11,14,2,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0280

private theorem node0282 : PZeroAncestorDead [15,0,17,6,18,13,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,17,6,18,13,14] = [[7,10,8,3,9,6,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0281

private theorem node0283 : PZeroAncestorDead [15,0,17,15,18,4,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,17,15,18,4,5] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0284 : PZeroAncestorDead [15,0,17,15,18,4,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,17,15,18,4,14] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0285 : PZeroAncestorDead [15,0,17,15,18,13,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,17,15,18,13,5] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0286 : PZeroAncestorDead [15,0,17,15,18,13,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,17,15,18,13,14] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0287 : PZeroAncestorDead [3,14,18,15,16,10,5] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

theorem pzero_chunk08_certificate :
    PZeroAncestorDead [15,0,8,6,18,13,14] ∧
    PZeroAncestorDead [7,10,3,17,18,11,12] ∧
    PZeroAncestorDead [15,0,8,15,18,4,5] ∧
    PZeroAncestorDead [7,10,3,17,18,11,16] ∧
    PZeroAncestorDead [15,0,8,15,18,4,14] ∧
    PZeroAncestorDead [7,10,3,17,18,16,2] ∧
    PZeroAncestorDead [15,0,8,15,18,13,5] ∧
    PZeroAncestorDead [7,10,3,17,18,16,6] ∧
    PZeroAncestorDead [15,0,8,15,18,13,14] ∧
    PZeroAncestorDead [3,15,3,11,11,15,10] ∧
    PZeroAncestorDead [7,10,8,3,4,12,2] ∧
    PZeroAncestorDead [15,0,17,6,9,4,5] ∧
    PZeroAncestorDead [3,15,3,11,11,15,12] ∧
    PZeroAncestorDead [7,10,8,3,4,12,6] ∧
    PZeroAncestorDead [15,0,17,6,9,4,14] ∧
    PZeroAncestorDead [3,15,3,11,14,0,11] ∧
    PZeroAncestorDead [7,10,8,3,9,2,2] ∧
    PZeroAncestorDead [15,0,17,6,18,4,5] ∧
    PZeroAncestorDead [3,15,3,11,14,0,13] ∧
    PZeroAncestorDead [7,10,8,3,9,2,7] ∧
    PZeroAncestorDead [15,0,17,6,18,4,14] ∧
    PZeroAncestorDead [3,15,3,11,14,2,16] ∧
    PZeroAncestorDead [7,10,8,3,9,6,12] ∧
    PZeroAncestorDead [15,0,17,6,18,13,5] ∧
    PZeroAncestorDead [3,15,3,11,14,2,18] ∧
    PZeroAncestorDead [7,10,8,3,9,6,17] ∧
    PZeroAncestorDead [15,0,17,6,18,13,14] ∧
    PZeroAncestorDead [15,0,17,15,18,4,5] ∧
    PZeroAncestorDead [15,0,17,15,18,4,14] ∧
    PZeroAncestorDead [15,0,17,15,18,13,5] ∧
    PZeroAncestorDead [15,0,17,15,18,13,14] ∧
    PZeroAncestorDead [3,14,18,15,16,10,5] := by
  exact ⟨node0256,node0257,node0258,node0259,node0260,node0261,node0262,node0263,node0264,node0265,node0266,node0267,node0268,node0269,node0270,node0271,node0272,node0273,node0274,node0275,node0276,node0277,node0278,node0279,node0280,node0281,node0282,node0283,node0284,node0285,node0286,node0287⟩

#print axioms pzero_chunk08_certificate

end Actual196SourceNineE8ThirdTwelvePZeroCertificate
