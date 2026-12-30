import P196.Actual196SourceNineE8ThirdTwelvePZeroFramework

/-!
Bounded exact saved-graph certificate, chunk 05.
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

private theorem node0160 : PZeroAncestorDead [1,11,11,13,3,8,5] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0161 : PZeroAncestorDead [3,3,4,7,7,16,11] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,3,4,7,7,16,11] = [[1,11,11,13,3,8,5]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0160

private theorem node0162 : PZeroAncestorDead [3,15,1,6,12,0,10] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0163 : PZeroAncestorDead [7,10,3,13,4,2,0] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,3,13,4,2,0] = [[3,15,1,6,12,0,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0162

private theorem node0164 : PZeroAncestorDead [3,15,1,6,9,10,14] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0165 : PZeroAncestorDead [3,15,1,6,14,10,4] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0166 : PZeroAncestorDead [7,10,3,13,9,1,10] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,3,13,9,1,10] = [[3,15,1,6,9,10,14],[3,15,1,6,14,10,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0164
    · exact node0165

private theorem node0167 : PZeroAncestorDead [15,0,8,6,9,4,0] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,8,6,9,4,0] = [[7,10,3,13,4,2,0],[7,10,3,13,9,1,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0163
    · exact node0166

private theorem node0168 : PZeroAncestorDead [15,0,8,6,18,4,0] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,8,6,18,4,0] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0169 : PZeroAncestorDead [3,15,1,6,14,7,9] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0170 : PZeroAncestorDead [3,15,1,6,14,7,14] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0171 : PZeroAncestorDead [7,10,3,13,8,16,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,3,13,8,16,9] = [[3,15,1,6,14,7,9],[3,15,1,6,14,7,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0169
    · exact node0170

private theorem node0172 : PZeroAncestorDead [15,0,8,6,18,13,0] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,8,6,18,13,0] = [[7,10,3,13,8,16,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0171

private theorem node0173 : PZeroAncestorDead [3,15,1,6,14,7,17] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0174 : PZeroAncestorDead [7,10,3,13,8,16,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,3,13,8,16,14] = [[3,15,1,6,14,7,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0173

private theorem node0175 : PZeroAncestorDead [15,0,8,6,18,13,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,8,6,18,13,9] = [[7,10,3,13,8,16,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0174

private theorem node0176 : PZeroAncestorDead [7,10,3,17,18,11,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,3,17,18,11,9] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0177 : PZeroAncestorDead [15,0,8,15,18,4,0] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,8,15,18,4,0] = [[7,10,3,17,18,11,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0176

private theorem node0178 : PZeroAncestorDead [15,0,8,15,18,13,0] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,8,15,18,13,0] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0179 : PZeroAncestorDead [7,10,3,17,18,16,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,3,17,18,16,4] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0180 : PZeroAncestorDead [7,10,3,17,18,16,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,3,17,18,16,9] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0181 : PZeroAncestorDead [15,0,8,15,18,13,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,8,15,18,13,9] = [[7,10,3,17,18,16,4],[7,10,3,17,18,16,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0179
    · exact node0180

private theorem node0182 : PZeroAncestorDead [15,0,17,6,9,4,0] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,17,6,9,4,0] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0183 : PZeroAncestorDead [3,15,3,11,14,0,10] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0184 : PZeroAncestorDead [7,10,8,3,9,2,0] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,8,3,9,2,0] = [[3,15,3,11,14,0,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0183

private theorem node0185 : PZeroAncestorDead [15,0,17,6,18,4,0] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,17,6,18,4,0] = [[7,10,8,3,9,2,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0184

private theorem node0186 : PZeroAncestorDead [3,15,3,11,14,2,15] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0187 : PZeroAncestorDead [7,10,8,3,9,6,10] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,8,3,9,6,10] = [[3,15,3,11,14,2,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0186

private theorem node0188 : PZeroAncestorDead [15,0,17,6,18,13,0] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,17,6,18,13,0] = [[7,10,8,3,9,6,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0187

private theorem node0189 : PZeroAncestorDead [3,15,3,11,14,2,9] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0190 : PZeroAncestorDead [3,15,3,11,14,2,14] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0191 : PZeroAncestorDead [7,10,8,3,9,6,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,8,3,9,6,9] = [[3,15,3,11,14,2,9],[3,15,3,11,14,2,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0189
    · exact node0190

theorem pzero_chunk05_certificate :
    PZeroAncestorDead [1,11,11,13,3,8,5] ∧
    PZeroAncestorDead [3,3,4,7,7,16,11] ∧
    PZeroAncestorDead [3,15,1,6,12,0,10] ∧
    PZeroAncestorDead [7,10,3,13,4,2,0] ∧
    PZeroAncestorDead [3,15,1,6,9,10,14] ∧
    PZeroAncestorDead [3,15,1,6,14,10,4] ∧
    PZeroAncestorDead [7,10,3,13,9,1,10] ∧
    PZeroAncestorDead [15,0,8,6,9,4,0] ∧
    PZeroAncestorDead [15,0,8,6,18,4,0] ∧
    PZeroAncestorDead [3,15,1,6,14,7,9] ∧
    PZeroAncestorDead [3,15,1,6,14,7,14] ∧
    PZeroAncestorDead [7,10,3,13,8,16,9] ∧
    PZeroAncestorDead [15,0,8,6,18,13,0] ∧
    PZeroAncestorDead [3,15,1,6,14,7,17] ∧
    PZeroAncestorDead [7,10,3,13,8,16,14] ∧
    PZeroAncestorDead [15,0,8,6,18,13,9] ∧
    PZeroAncestorDead [7,10,3,17,18,11,9] ∧
    PZeroAncestorDead [15,0,8,15,18,4,0] ∧
    PZeroAncestorDead [15,0,8,15,18,13,0] ∧
    PZeroAncestorDead [7,10,3,17,18,16,4] ∧
    PZeroAncestorDead [7,10,3,17,18,16,9] ∧
    PZeroAncestorDead [15,0,8,15,18,13,9] ∧
    PZeroAncestorDead [15,0,17,6,9,4,0] ∧
    PZeroAncestorDead [3,15,3,11,14,0,10] ∧
    PZeroAncestorDead [7,10,8,3,9,2,0] ∧
    PZeroAncestorDead [15,0,17,6,18,4,0] ∧
    PZeroAncestorDead [3,15,3,11,14,2,15] ∧
    PZeroAncestorDead [7,10,8,3,9,6,10] ∧
    PZeroAncestorDead [15,0,17,6,18,13,0] ∧
    PZeroAncestorDead [3,15,3,11,14,2,9] ∧
    PZeroAncestorDead [3,15,3,11,14,2,14] ∧
    PZeroAncestorDead [7,10,8,3,9,6,9] := by
  exact ⟨node0160,node0161,node0162,node0163,node0164,node0165,node0166,node0167,node0168,node0169,node0170,node0171,node0172,node0173,node0174,node0175,node0176,node0177,node0178,node0179,node0180,node0181,node0182,node0183,node0184,node0185,node0186,node0187,node0188,node0189,node0190,node0191⟩

#print axioms pzero_chunk05_certificate

end Actual196SourceNineE8ThirdTwelvePZeroCertificate
