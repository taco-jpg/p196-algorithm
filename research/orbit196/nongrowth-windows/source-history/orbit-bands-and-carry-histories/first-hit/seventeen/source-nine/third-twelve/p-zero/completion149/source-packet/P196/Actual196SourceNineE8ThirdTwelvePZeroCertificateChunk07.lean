import P196.Actual196SourceNineE8ThirdTwelvePZeroFramework
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk05
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk06

/-!
Bounded exact saved-graph certificate, chunk 07.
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

private theorem node0224 : PZeroAncestorDead [3,17,8,13,14,2,9] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0225 : PZeroAncestorDead [3,17,8,13,14,2,14] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0226 : PZeroAncestorDead [7,14,18,7,9,6,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,14,18,7,9,6,9] = [[3,17,8,13,14,2,9],[3,17,8,13,14,2,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0224
    · exact node0225

private theorem node0227 : PZeroAncestorDead [3,17,8,13,14,2,17] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0228 : PZeroAncestorDead [7,14,18,7,9,6,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,14,18,7,9,6,14] = [[3,17,8,13,14,2,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0227

private theorem node0229 : PZeroAncestorDead [15,9,17,15,18,13,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,9,17,15,18,13,9] = [[7,9,18,17,8,16,14],[7,14,18,7,9,6,9],[7,14,18,7,9,6,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact pzero_chunk06_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    · exact node0226
    · exact node0228

private theorem node0230 : PZeroAncestorDead [6,6,8,14,15,13,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,6,8,14,15,13,4] = [[3,3,4,7,7,16,11],[15,0,8,6,9,4,0],[15,0,8,6,18,4,0],[15,0,8,6,18,13,0],[15,0,8,6,18,13,9],[15,0,8,15,18,4,0],[15,0,8,15,18,13,0],[15,0,8,15,18,13,9],[15,0,17,6,9,4,0],[15,0,17,6,18,4,0],[15,0,17,6,18,13,0],[15,0,17,6,18,13,9],[15,0,17,15,18,4,0],[15,0,17,15,18,13,0],[15,0,17,15,18,13,9],[15,9,17,6,9,4,0],[15,9,17,6,18,4,0],[15,9,17,6,18,13,0],[15,9,17,6,18,13,9],[15,9,17,15,18,4,0],[15,9,17,15,18,13,0],[15,9,17,15,18,13,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pzero_chunk05_certificate.2.1
    · exact pzero_chunk05_certificate.2.2.2.2.2.2.2.1
    · exact pzero_chunk05_certificate.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk05_certificate.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk05_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk05_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk05_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk05_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk05_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk05_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk05_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk06_certificate.2.2.1
    · exact pzero_chunk06_certificate.2.2.2.1
    · exact pzero_chunk06_certificate.2.2.2.2.1
    · exact pzero_chunk06_certificate.2.2.2.2.2.1
    · exact pzero_chunk06_certificate.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk06_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk06_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk06_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk06_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk06_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact node0229

private theorem node0231 : PZeroAncestorDead [1,11,11,13,3,8,7] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0232 : PZeroAncestorDead [3,3,4,7,7,16,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,3,4,7,7,16,14] = [[1,11,11,13,3,8,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0231

private theorem node0233 : PZeroAncestorDead [3,15,1,6,12,0,11] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0234 : PZeroAncestorDead [7,10,3,13,4,2,2] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,3,13,4,2,2] = [[3,15,1,6,12,0,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0233

private theorem node0235 : PZeroAncestorDead [3,15,1,6,9,10,15] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0236 : PZeroAncestorDead [3,15,1,6,14,10,5] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0237 : PZeroAncestorDead [7,10,3,13,9,1,12] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,3,13,9,1,12] = [[3,15,1,6,9,10,15],[3,15,1,6,14,10,5]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0235
    · exact node0236

private theorem node0238 : PZeroAncestorDead [15,0,8,6,9,4,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,8,6,9,4,5] = [[7,10,3,13,4,2,2],[7,10,3,13,9,1,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0234
    · exact node0237

private theorem node0239 : PZeroAncestorDead [3,15,1,6,12,0,13] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0240 : PZeroAncestorDead [7,10,3,13,4,2,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,3,13,4,2,7] = [[3,15,1,6,12,0,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0239

private theorem node0241 : PZeroAncestorDead [3,15,1,6,9,10,18] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0242 : PZeroAncestorDead [3,15,1,6,14,10,8] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0243 : PZeroAncestorDead [7,10,3,13,9,1,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,3,13,9,1,17] = [[3,15,1,6,9,10,18],[3,15,1,6,14,10,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0241
    · exact node0242

private theorem node0244 : PZeroAncestorDead [15,0,8,6,9,4,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,8,6,9,4,14] = [[7,10,3,13,4,2,7],[7,10,3,13,9,1,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0240
    · exact node0243

private theorem node0245 : PZeroAncestorDead [3,15,1,6,14,5,11] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0246 : PZeroAncestorDead [7,10,3,13,8,12,2] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,3,13,8,12,2] = [[3,15,1,6,14,5,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0245

private theorem node0247 : PZeroAncestorDead [15,0,8,6,18,4,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,8,6,18,4,5] = [[7,10,3,13,8,12,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0246

private theorem node0248 : PZeroAncestorDead [3,15,1,6,14,5,13] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0249 : PZeroAncestorDead [7,10,3,13,8,12,6] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,3,13,8,12,6] = [[3,15,1,6,14,5,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0248

private theorem node0250 : PZeroAncestorDead [15,0,8,6,18,4,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,8,6,18,4,14] = [[7,10,3,13,8,12,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0249

private theorem node0251 : PZeroAncestorDead [3,15,1,6,14,7,16] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0252 : PZeroAncestorDead [7,10,3,13,8,16,12] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,3,13,8,16,12] = [[3,15,1,6,14,7,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0251

private theorem node0253 : PZeroAncestorDead [15,0,8,6,18,13,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,8,6,18,13,5] = [[7,10,3,13,8,16,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0252

private theorem node0254 : PZeroAncestorDead [3,15,1,6,14,7,18] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0255 : PZeroAncestorDead [7,10,3,13,8,16,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,3,13,8,16,16] = [[3,15,1,6,14,7,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0254

theorem pzero_chunk07_certificate :
    PZeroAncestorDead [3,17,8,13,14,2,9] ∧
    PZeroAncestorDead [3,17,8,13,14,2,14] ∧
    PZeroAncestorDead [7,14,18,7,9,6,9] ∧
    PZeroAncestorDead [3,17,8,13,14,2,17] ∧
    PZeroAncestorDead [7,14,18,7,9,6,14] ∧
    PZeroAncestorDead [15,9,17,15,18,13,9] ∧
    PZeroAncestorDead [6,6,8,14,15,13,4] ∧
    PZeroAncestorDead [1,11,11,13,3,8,7] ∧
    PZeroAncestorDead [3,3,4,7,7,16,14] ∧
    PZeroAncestorDead [3,15,1,6,12,0,11] ∧
    PZeroAncestorDead [7,10,3,13,4,2,2] ∧
    PZeroAncestorDead [3,15,1,6,9,10,15] ∧
    PZeroAncestorDead [3,15,1,6,14,10,5] ∧
    PZeroAncestorDead [7,10,3,13,9,1,12] ∧
    PZeroAncestorDead [15,0,8,6,9,4,5] ∧
    PZeroAncestorDead [3,15,1,6,12,0,13] ∧
    PZeroAncestorDead [7,10,3,13,4,2,7] ∧
    PZeroAncestorDead [3,15,1,6,9,10,18] ∧
    PZeroAncestorDead [3,15,1,6,14,10,8] ∧
    PZeroAncestorDead [7,10,3,13,9,1,17] ∧
    PZeroAncestorDead [15,0,8,6,9,4,14] ∧
    PZeroAncestorDead [3,15,1,6,14,5,11] ∧
    PZeroAncestorDead [7,10,3,13,8,12,2] ∧
    PZeroAncestorDead [15,0,8,6,18,4,5] ∧
    PZeroAncestorDead [3,15,1,6,14,5,13] ∧
    PZeroAncestorDead [7,10,3,13,8,12,6] ∧
    PZeroAncestorDead [15,0,8,6,18,4,14] ∧
    PZeroAncestorDead [3,15,1,6,14,7,16] ∧
    PZeroAncestorDead [7,10,3,13,8,16,12] ∧
    PZeroAncestorDead [15,0,8,6,18,13,5] ∧
    PZeroAncestorDead [3,15,1,6,14,7,18] ∧
    PZeroAncestorDead [7,10,3,13,8,16,16] := by
  exact ⟨node0224,node0225,node0226,node0227,node0228,node0229,node0230,node0231,node0232,node0233,node0234,node0235,node0236,node0237,node0238,node0239,node0240,node0241,node0242,node0243,node0244,node0245,node0246,node0247,node0248,node0249,node0250,node0251,node0252,node0253,node0254,node0255⟩

#print axioms pzero_chunk07_certificate

end Actual196SourceNineE8ThirdTwelvePZeroCertificate
