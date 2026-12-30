import P196.Actual196SourceNineE8ThirdTwelvePZeroFramework
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk02

/-!
Bounded exact saved-graph certificate, chunk 03.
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

private theorem node0096 : PZeroAncestorDead [6,6,8,10,1,3,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,6,8,10,1,3,14] = [[3,3,4,5,0,11,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk02_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem node0097 : PZeroAncestorDead [12,12,17,0,3,7,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,12,17,0,3,7,9] = [[6,6,8,10,1,3,9],[6,6,8,10,1,3,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact pzero_chunk02_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact node0096

private theorem node0098 : PZeroAncestorDead [12,12,17,0,3,7,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,12,17,0,3,7,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0099 : PZeroAncestorDead [12,0,4,10,9,4,0] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,4,10,9,4,0] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0100 : PZeroAncestorDead [3,0,3,7,12,0,10] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,7,12,0,10] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0101 : PZeroAncestorDead [6,0,6,15,4,2,0] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,15,4,2,0] = [[3,0,3,7,12,0,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0100

private theorem node0102 : PZeroAncestorDead [1,10,1,3,9,15,6] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0103 : PZeroAncestorDead [1,10,1,3,14,14,16] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0104 : PZeroAncestorDead [3,0,3,7,9,10,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,7,9,10,14] = [[1,10,1,3,9,15,6],[1,10,1,3,14,14,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0102
    · exact node0103

private theorem node0105 : PZeroAncestorDead [1,10,1,3,17,4,12] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0106 : PZeroAncestorDead [3,0,3,7,14,10,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,7,14,10,4] = [[1,10,1,3,17,4,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0105

private theorem node0107 : PZeroAncestorDead [6,0,6,15,9,1,10] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,15,9,1,10] = [[3,0,3,7,9,10,14],[3,0,3,7,14,10,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0104
    · exact node0106

private theorem node0108 : PZeroAncestorDead [12,0,13,10,9,4,0] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,10,9,4,0] = [[6,0,6,15,4,2,0],[6,0,6,15,9,1,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0101
    · exact node0107

private theorem node0109 : PZeroAncestorDead [3,2,8,7,7,0,15] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0110 : PZeroAncestorDead [6,4,16,14,14,1,10] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,14,14,1,10] = [[3,2,8,7,7,0,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0109

private theorem node0111 : PZeroAncestorDead [12,9,13,10,9,4,0] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,10,9,4,0] = [[6,4,16,14,14,1,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0110

private theorem node0112 : PZeroAncestorDead [3,3,4,5,0,14,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,3,4,5,0,14,4] = [[12,0,4,10,9,4,0],[12,0,13,10,9,4,0],[12,9,13,10,9,4,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact node0099
    · exact node0108
    · exact node0111

private theorem node0113 : PZeroAncestorDead [1,10,0,1,6,2,15] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0114 : PZeroAncestorDead [3,0,1,2,12,5,11] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,1,2,12,5,11] = [[1,10,0,1,6,2,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0113

private theorem node0115 : PZeroAncestorDead [6,0,2,5,4,12,2] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,2,5,4,12,2] = [[3,0,1,2,12,5,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0114

private theorem node0116 : PZeroAncestorDead [12,0,4,10,9,4,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,4,10,9,4,5] = [[6,0,2,5,4,12,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0115

private theorem node0117 : PZeroAncestorDead [1,10,0,1,6,2,16] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0118 : PZeroAncestorDead [3,0,1,2,12,5,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,1,2,12,5,13] = [[1,10,0,1,6,2,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0117

private theorem node0119 : PZeroAncestorDead [6,0,2,5,4,12,6] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,2,5,4,12,6] = [[3,0,1,2,12,5,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0118

private theorem node0120 : PZeroAncestorDead [12,0,4,10,9,4,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,4,10,9,4,14] = [[6,0,2,5,4,12,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0119

private theorem node0121 : PZeroAncestorDead [3,0,3,7,12,0,11] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,7,12,0,11] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0122 : PZeroAncestorDead [6,0,6,15,4,2,2] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,15,4,2,2] = [[3,0,3,7,12,0,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0121

private theorem node0123 : PZeroAncestorDead [1,10,1,3,9,15,7] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0124 : PZeroAncestorDead [1,10,1,3,14,14,17] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0125 : PZeroAncestorDead [3,0,3,7,9,10,15] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,7,9,10,15] = [[1,10,1,3,9,15,7],[1,10,1,3,14,14,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0123
    · exact node0124

private theorem node0126 : PZeroAncestorDead [3,0,3,7,14,10,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,7,14,10,5] = [[1,10,1,3,17,4,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0105

private theorem node0127 : PZeroAncestorDead [6,0,6,15,9,1,12] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,15,9,1,12] = [[3,0,3,7,9,10,15],[3,0,3,7,14,10,5]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0125
    · exact node0126

theorem pzero_chunk03_certificate :
    PZeroAncestorDead [6,6,8,10,1,3,14] ∧
    PZeroAncestorDead [12,12,17,0,3,7,9] ∧
    PZeroAncestorDead [12,12,17,0,3,7,18] ∧
    PZeroAncestorDead [12,0,4,10,9,4,0] ∧
    PZeroAncestorDead [3,0,3,7,12,0,10] ∧
    PZeroAncestorDead [6,0,6,15,4,2,0] ∧
    PZeroAncestorDead [1,10,1,3,9,15,6] ∧
    PZeroAncestorDead [1,10,1,3,14,14,16] ∧
    PZeroAncestorDead [3,0,3,7,9,10,14] ∧
    PZeroAncestorDead [1,10,1,3,17,4,12] ∧
    PZeroAncestorDead [3,0,3,7,14,10,4] ∧
    PZeroAncestorDead [6,0,6,15,9,1,10] ∧
    PZeroAncestorDead [12,0,13,10,9,4,0] ∧
    PZeroAncestorDead [3,2,8,7,7,0,15] ∧
    PZeroAncestorDead [6,4,16,14,14,1,10] ∧
    PZeroAncestorDead [12,9,13,10,9,4,0] ∧
    PZeroAncestorDead [3,3,4,5,0,14,4] ∧
    PZeroAncestorDead [1,10,0,1,6,2,15] ∧
    PZeroAncestorDead [3,0,1,2,12,5,11] ∧
    PZeroAncestorDead [6,0,2,5,4,12,2] ∧
    PZeroAncestorDead [12,0,4,10,9,4,5] ∧
    PZeroAncestorDead [1,10,0,1,6,2,16] ∧
    PZeroAncestorDead [3,0,1,2,12,5,13] ∧
    PZeroAncestorDead [6,0,2,5,4,12,6] ∧
    PZeroAncestorDead [12,0,4,10,9,4,14] ∧
    PZeroAncestorDead [3,0,3,7,12,0,11] ∧
    PZeroAncestorDead [6,0,6,15,4,2,2] ∧
    PZeroAncestorDead [1,10,1,3,9,15,7] ∧
    PZeroAncestorDead [1,10,1,3,14,14,17] ∧
    PZeroAncestorDead [3,0,3,7,9,10,15] ∧
    PZeroAncestorDead [3,0,3,7,14,10,5] ∧
    PZeroAncestorDead [6,0,6,15,9,1,12] := by
  exact ⟨node0096,node0097,node0098,node0099,node0100,node0101,node0102,node0103,node0104,node0105,node0106,node0107,node0108,node0109,node0110,node0111,node0112,node0113,node0114,node0115,node0116,node0117,node0118,node0119,node0120,node0121,node0122,node0123,node0124,node0125,node0126,node0127⟩

#print axioms pzero_chunk03_certificate

end Actual196SourceNineE8ThirdTwelvePZeroCertificate
