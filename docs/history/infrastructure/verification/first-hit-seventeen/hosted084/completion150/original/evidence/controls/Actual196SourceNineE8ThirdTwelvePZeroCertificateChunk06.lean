import P196.Actual196SourceNineE8ThirdTwelvePZeroFramework
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk05

/-!
Bounded exact saved-graph certificate, chunk 06.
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

private theorem node0192 : PZeroAncestorDead [3,15,3,11,14,2,17] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0193 : PZeroAncestorDead [7,10,8,3,9,6,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,8,3,9,6,14] = [[3,15,3,11,14,2,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0192

private theorem node0194 : PZeroAncestorDead [15,0,17,6,18,13,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,17,6,18,13,9] = [[7,10,8,3,9,6,9],[7,10,8,3,9,6,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact pzero_chunk05_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    · exact node0193

private theorem node0195 : PZeroAncestorDead [15,0,17,15,18,4,0] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,17,15,18,4,0] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0196 : PZeroAncestorDead [15,0,17,15,18,13,0] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,17,15,18,13,0] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0197 : PZeroAncestorDead [15,0,17,15,18,13,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,17,15,18,13,9] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0198 : PZeroAncestorDead [3,14,18,15,16,10,4] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0199 : PZeroAncestorDead [7,9,18,12,14,1,10] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,9,18,12,14,1,10] = [[3,14,18,15,16,10,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0198

private theorem node0200 : PZeroAncestorDead [3,17,8,11,6,15,14] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0201 : PZeroAncestorDead [7,14,18,2,14,11,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,14,18,2,14,11,9] = [[3,17,8,11,6,15,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0200

private theorem node0202 : PZeroAncestorDead [15,9,17,6,9,4,0] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,9,17,6,9,4,0] = [[7,9,18,12,14,1,10],[7,14,18,2,14,11,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0199
    · exact node0201

private theorem node0203 : PZeroAncestorDead [3,14,18,15,18,15,4] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0204 : PZeroAncestorDead [3,14,18,15,18,15,9] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0205 : PZeroAncestorDead [7,9,18,12,18,11,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,9,18,12,18,11,9] = [[3,14,18,15,18,15,4],[3,14,18,15,18,15,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0203
    · exact node0204

private theorem node0206 : PZeroAncestorDead [15,9,17,6,18,4,0] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,9,17,6,18,4,0] = [[7,9,18,12,18,11,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0205

private theorem node0207 : PZeroAncestorDead [15,9,17,6,18,13,0] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,9,17,6,18,13,0] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0208 : PZeroAncestorDead [3,14,18,15,18,17,11] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0209 : PZeroAncestorDead [7,9,18,12,18,16,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,9,18,12,18,16,4] = [[3,14,18,15,18,17,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0208

private theorem node0210 : PZeroAncestorDead [3,14,18,15,18,17,14] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0211 : PZeroAncestorDead [7,9,18,12,18,16,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,9,18,12,18,16,9] = [[3,14,18,15,18,17,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0210

private theorem node0212 : PZeroAncestorDead [15,9,17,6,18,13,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,9,17,6,18,13,9] = [[7,9,18,12,18,16,4],[7,9,18,12,18,16,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0209
    · exact node0211

private theorem node0213 : PZeroAncestorDead [3,17,8,13,14,0,10] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0214 : PZeroAncestorDead [7,14,18,7,9,2,0] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,14,18,7,9,2,0] = [[3,17,8,13,14,0,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0213

private theorem node0215 : PZeroAncestorDead [15,9,17,15,18,4,0] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,9,17,15,18,4,0] = [[7,14,18,7,9,2,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0214

private theorem node0216 : PZeroAncestorDead [3,14,18,18,3,18,4] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0217 : PZeroAncestorDead [3,14,18,18,3,18,9] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0218 : PZeroAncestorDead [7,9,18,17,8,16,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,9,18,17,8,16,9] = [[3,14,18,18,3,18,4],[3,14,18,18,3,18,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0216
    · exact node0217

private theorem node0219 : PZeroAncestorDead [3,17,8,13,14,2,15] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0220 : PZeroAncestorDead [7,14,18,7,9,6,10] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,14,18,7,9,6,10] = [[3,17,8,13,14,2,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0219

private theorem node0221 : PZeroAncestorDead [15,9,17,15,18,13,0] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,9,17,15,18,13,0] = [[7,9,18,17,8,16,9],[7,14,18,7,9,6,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0218
    · exact node0220

private theorem node0222 : PZeroAncestorDead [3,14,18,18,3,18,6] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0223 : PZeroAncestorDead [7,9,18,17,8,16,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,9,18,17,8,16,14] = [[3,14,18,18,3,18,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0222

theorem pzero_chunk06_certificate :
    PZeroAncestorDead [3,15,3,11,14,2,17] ∧
    PZeroAncestorDead [7,10,8,3,9,6,14] ∧
    PZeroAncestorDead [15,0,17,6,18,13,9] ∧
    PZeroAncestorDead [15,0,17,15,18,4,0] ∧
    PZeroAncestorDead [15,0,17,15,18,13,0] ∧
    PZeroAncestorDead [15,0,17,15,18,13,9] ∧
    PZeroAncestorDead [3,14,18,15,16,10,4] ∧
    PZeroAncestorDead [7,9,18,12,14,1,10] ∧
    PZeroAncestorDead [3,17,8,11,6,15,14] ∧
    PZeroAncestorDead [7,14,18,2,14,11,9] ∧
    PZeroAncestorDead [15,9,17,6,9,4,0] ∧
    PZeroAncestorDead [3,14,18,15,18,15,4] ∧
    PZeroAncestorDead [3,14,18,15,18,15,9] ∧
    PZeroAncestorDead [7,9,18,12,18,11,9] ∧
    PZeroAncestorDead [15,9,17,6,18,4,0] ∧
    PZeroAncestorDead [15,9,17,6,18,13,0] ∧
    PZeroAncestorDead [3,14,18,15,18,17,11] ∧
    PZeroAncestorDead [7,9,18,12,18,16,4] ∧
    PZeroAncestorDead [3,14,18,15,18,17,14] ∧
    PZeroAncestorDead [7,9,18,12,18,16,9] ∧
    PZeroAncestorDead [15,9,17,6,18,13,9] ∧
    PZeroAncestorDead [3,17,8,13,14,0,10] ∧
    PZeroAncestorDead [7,14,18,7,9,2,0] ∧
    PZeroAncestorDead [15,9,17,15,18,4,0] ∧
    PZeroAncestorDead [3,14,18,18,3,18,4] ∧
    PZeroAncestorDead [3,14,18,18,3,18,9] ∧
    PZeroAncestorDead [7,9,18,17,8,16,9] ∧
    PZeroAncestorDead [3,17,8,13,14,2,15] ∧
    PZeroAncestorDead [7,14,18,7,9,6,10] ∧
    PZeroAncestorDead [15,9,17,15,18,13,0] ∧
    PZeroAncestorDead [3,14,18,18,3,18,6] ∧
    PZeroAncestorDead [7,9,18,17,8,16,14] := by
  exact ⟨node0192,node0193,node0194,node0195,node0196,node0197,node0198,node0199,node0200,node0201,node0202,node0203,node0204,node0205,node0206,node0207,node0208,node0209,node0210,node0211,node0212,node0213,node0214,node0215,node0216,node0217,node0218,node0219,node0220,node0221,node0222,node0223⟩

#print axioms pzero_chunk06_certificate

end Actual196SourceNineE8ThirdTwelvePZeroCertificate
