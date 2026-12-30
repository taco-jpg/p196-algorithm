import P196.Actual196SourceNineE8ThirdTwelvePZeroFramework
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk03

/-!
Bounded exact saved-graph certificate, chunk 04.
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

private theorem node0128 : PZeroAncestorDead [12,0,13,10,9,4,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,10,9,4,5] = [[6,0,6,15,4,2,2],[6,0,6,15,9,1,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact pzero_chunk03_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk03_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem node0129 : PZeroAncestorDead [3,0,3,7,12,0,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,7,12,0,13] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0130 : PZeroAncestorDead [6,0,6,15,4,2,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,15,4,2,7] = [[3,0,3,7,12,0,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0129

private theorem node0131 : PZeroAncestorDead [1,10,1,3,9,15,8] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0132 : PZeroAncestorDead [1,10,1,3,14,14,18] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0133 : PZeroAncestorDead [3,0,3,7,9,10,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,7,9,10,18] = [[1,10,1,3,9,15,8],[1,10,1,3,14,14,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0131
    · exact node0132

private theorem node0134 : PZeroAncestorDead [1,10,1,3,17,4,14] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0135 : PZeroAncestorDead [3,0,3,7,14,10,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,7,14,10,8] = [[1,10,1,3,17,4,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0134

private theorem node0136 : PZeroAncestorDead [6,0,6,15,9,1,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,15,9,1,17] = [[3,0,3,7,9,10,18],[3,0,3,7,14,10,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0133
    · exact node0135

private theorem node0137 : PZeroAncestorDead [12,0,13,10,9,4,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,10,9,4,14] = [[6,0,6,15,4,2,7],[6,0,6,15,9,1,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0130
    · exact node0136

private theorem node0138 : PZeroAncestorDead [3,2,8,7,7,0,16] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0139 : PZeroAncestorDead [6,4,16,14,14,1,12] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,14,14,1,12] = [[3,2,8,7,7,0,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0138

private theorem node0140 : PZeroAncestorDead [12,9,13,10,9,4,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,10,9,4,5] = [[6,4,16,14,14,1,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0139

private theorem node0141 : PZeroAncestorDead [3,2,8,7,7,0,18] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0142 : PZeroAncestorDead [6,4,16,14,14,1,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,14,14,1,17] = [[3,2,8,7,7,0,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0141

private theorem node0143 : PZeroAncestorDead [12,9,13,10,9,4,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,10,9,4,14] = [[6,4,16,14,14,1,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0142

private theorem node0144 : PZeroAncestorDead [3,3,4,5,0,14,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,3,4,5,0,14,9] = [[12,0,4,10,9,4,5],[12,0,4,10,9,4,14],[12,0,13,10,9,4,5],[12,0,13,10,9,4,14],[12,9,13,10,9,4,5],[12,9,13,10,9,4,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pzero_chunk03_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk03_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact node0128
    · exact node0137
    · exact node0140
    · exact node0143

private theorem node0145 : PZeroAncestorDead [6,6,8,10,1,8,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,6,8,10,1,8,9] = [[3,3,4,5,0,14,4],[3,3,4,5,0,14,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact pzero_chunk03_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact node0144

private theorem node0146 : PZeroAncestorDead [12,12,17,0,3,16,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,12,17,0,3,16,18] = [[6,6,8,10,1,8,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0145

private theorem node0147 : PZeroAncestorDead [1,11,11,12,0,18,7] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0148 : PZeroAncestorDead [3,3,4,5,2,16,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,3,4,5,2,16,16] = [[1,11,11,12,0,18,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0147

private theorem node0149 : PZeroAncestorDead [6,6,8,10,5,13,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,6,8,10,5,13,14] = [[3,3,4,5,2,16,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0148

private theorem node0150 : PZeroAncestorDead [12,12,17,0,12,7,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,12,17,0,12,7,9] = [[6,6,8,10,5,13,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0149

private theorem node0151 : PZeroAncestorDead [1,11,11,12,0,18,8] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0152 : PZeroAncestorDead [3,3,4,5,2,16,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,3,4,5,2,16,18] = [[1,11,11,12,0,18,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0151

private theorem node0153 : PZeroAncestorDead [6,6,8,10,5,13,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,6,8,10,5,13,18] = [[3,3,4,5,2,16,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0152

private theorem node0154 : PZeroAncestorDead [12,12,17,0,12,7,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,12,17,0,12,7,18] = [[6,6,8,10,5,13,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0153

private theorem node0155 : PZeroAncestorDead [6,6,8,10,5,18,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,6,8,10,5,18,8] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0156 : PZeroAncestorDead [12,12,17,0,12,16,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,12,17,0,12,16,18] = [[6,6,8,10,5,18,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0155

private theorem node0157 : PZeroAncestorDead [1,11,11,11,18,10,0] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0158 : PZeroAncestorDead [3,3,4,4,18,1,2] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,3,4,4,18,1,2] = [[1,11,11,11,18,10,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0157

private theorem node0159 : PZeroAncestorDead [6,6,8,9,16,3,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,6,8,9,16,3,4] = [[3,3,4,4,18,1,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0158

theorem pzero_chunk04_certificate :
    PZeroAncestorDead [12,0,13,10,9,4,5] ∧
    PZeroAncestorDead [3,0,3,7,12,0,13] ∧
    PZeroAncestorDead [6,0,6,15,4,2,7] ∧
    PZeroAncestorDead [1,10,1,3,9,15,8] ∧
    PZeroAncestorDead [1,10,1,3,14,14,18] ∧
    PZeroAncestorDead [3,0,3,7,9,10,18] ∧
    PZeroAncestorDead [1,10,1,3,17,4,14] ∧
    PZeroAncestorDead [3,0,3,7,14,10,8] ∧
    PZeroAncestorDead [6,0,6,15,9,1,17] ∧
    PZeroAncestorDead [12,0,13,10,9,4,14] ∧
    PZeroAncestorDead [3,2,8,7,7,0,16] ∧
    PZeroAncestorDead [6,4,16,14,14,1,12] ∧
    PZeroAncestorDead [12,9,13,10,9,4,5] ∧
    PZeroAncestorDead [3,2,8,7,7,0,18] ∧
    PZeroAncestorDead [6,4,16,14,14,1,17] ∧
    PZeroAncestorDead [12,9,13,10,9,4,14] ∧
    PZeroAncestorDead [3,3,4,5,0,14,9] ∧
    PZeroAncestorDead [6,6,8,10,1,8,9] ∧
    PZeroAncestorDead [12,12,17,0,3,16,18] ∧
    PZeroAncestorDead [1,11,11,12,0,18,7] ∧
    PZeroAncestorDead [3,3,4,5,2,16,16] ∧
    PZeroAncestorDead [6,6,8,10,5,13,14] ∧
    PZeroAncestorDead [12,12,17,0,12,7,9] ∧
    PZeroAncestorDead [1,11,11,12,0,18,8] ∧
    PZeroAncestorDead [3,3,4,5,2,16,18] ∧
    PZeroAncestorDead [6,6,8,10,5,13,18] ∧
    PZeroAncestorDead [12,12,17,0,12,7,18] ∧
    PZeroAncestorDead [6,6,8,10,5,18,8] ∧
    PZeroAncestorDead [12,12,17,0,12,16,18] ∧
    PZeroAncestorDead [1,11,11,11,18,10,0] ∧
    PZeroAncestorDead [3,3,4,4,18,1,2] ∧
    PZeroAncestorDead [6,6,8,9,16,3,4] := by
  exact ⟨node0128,node0129,node0130,node0131,node0132,node0133,node0134,node0135,node0136,node0137,node0138,node0139,node0140,node0141,node0142,node0143,node0144,node0145,node0146,node0147,node0148,node0149,node0150,node0151,node0152,node0153,node0154,node0155,node0156,node0157,node0158,node0159⟩

#print axioms pzero_chunk04_certificate

end Actual196SourceNineE8ThirdTwelvePZeroCertificate
