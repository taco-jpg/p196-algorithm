import P196.Actual196SourceNineE8ThirdTwelvePZeroFramework
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk00

/-!
Bounded exact saved-graph certificate, chunk 01.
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

private theorem node0032 : PZeroAncestorDead [6,13,2,17,2,11,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,17,2,11,13] = [[3,6,11,8,1,5,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk00_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem node0033 : PZeroAncestorDead [13,6,6,14,6,3,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,14,6,3,8] = [[6,13,2,17,2,11,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0032

private theorem node0034 : PZeroAncestorDead [6,13,2,17,2,11,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,17,2,11,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0035 : PZeroAncestorDead [13,6,6,14,6,3,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,14,6,3,17] = [[6,13,2,17,2,11,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0034

private theorem node0036 : PZeroAncestorDead [1,13,5,4,0,14,0] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0037 : PZeroAncestorDead [3,6,11,8,1,8,1] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,11,8,1,8,1] = [[1,13,5,4,0,14,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0036

private theorem node0038 : PZeroAncestorDead [6,13,2,17,2,16,3] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,17,2,16,3] = [[3,6,11,8,1,8,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0037

private theorem node0039 : PZeroAncestorDead [13,6,6,14,6,12,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,14,6,12,8] = [[6,13,2,17,2,16,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0038

private theorem node0040 : PZeroAncestorDead [1,13,5,4,0,14,1] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0041 : PZeroAncestorDead [3,6,11,8,1,8,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,11,8,1,8,4] = [[1,13,5,4,0,14,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0040

private theorem node0042 : PZeroAncestorDead [6,13,2,17,2,16,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,17,2,16,8] = [[3,6,11,8,1,8,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0041

private theorem node0043 : PZeroAncestorDead [13,6,6,14,6,12,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,14,6,12,17] = [[6,13,2,17,2,16,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0042

private theorem node0044 : PZeroAncestorDead [1,13,5,4,1,15,7] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0045 : PZeroAncestorDead [12,3,8,0,3,7,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,3,8,0,3,7,9] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0046 : PZeroAncestorDead [12,3,8,0,3,7,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,3,8,0,3,7,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0047 : PZeroAncestorDead [12,3,8,0,3,16,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,3,8,0,3,16,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0048 : PZeroAncestorDead [12,3,8,0,12,7,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,3,8,0,12,7,9] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0049 : PZeroAncestorDead [12,3,8,0,12,7,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,3,8,0,12,7,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0050 : PZeroAncestorDead [12,3,8,0,12,16,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,3,8,0,12,16,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0051 : PZeroAncestorDead [6,1,18,9,11,3,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,1,18,9,11,3,4] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0052 : PZeroAncestorDead [12,3,17,0,3,7,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,3,17,0,3,7,9] = [[6,1,18,9,11,3,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0051

private theorem node0053 : PZeroAncestorDead [6,1,18,9,11,3,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,1,18,9,11,3,9] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0054 : PZeroAncestorDead [12,3,17,0,3,7,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,3,17,0,3,7,18] = [[6,1,18,9,11,3,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0053

private theorem node0055 : PZeroAncestorDead [12,3,17,0,3,16,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,3,17,0,3,16,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0056 : PZeroAncestorDead [6,1,18,9,15,13,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,1,18,9,15,13,4] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0057 : PZeroAncestorDead [6,1,18,9,15,13,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,1,18,9,15,13,9] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0058 : PZeroAncestorDead [12,3,17,0,12,7,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,3,17,0,12,7,9] = [[6,1,18,9,15,13,4],[6,1,18,9,15,13,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0056
    · exact node0057

private theorem node0059 : PZeroAncestorDead [6,1,18,9,15,13,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,1,18,9,15,13,8] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0060 : PZeroAncestorDead [12,3,17,0,12,7,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,3,17,0,12,7,18] = [[6,1,18,9,15,13,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0059

private theorem node0061 : PZeroAncestorDead [6,1,18,9,15,17,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,1,18,9,15,17,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0062 : PZeroAncestorDead [12,3,17,0,12,16,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,3,17,0,12,16,18] = [[6,1,18,9,15,17,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0061

private theorem node0063 : PZeroAncestorDead [6,1,18,14,5,13,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,1,18,14,5,13,14] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem pzero_chunk01_certificate :
    PZeroAncestorDead [6,13,2,17,2,11,13] ∧
    PZeroAncestorDead [13,6,6,14,6,3,8] ∧
    PZeroAncestorDead [6,13,2,17,2,11,18] ∧
    PZeroAncestorDead [13,6,6,14,6,3,17] ∧
    PZeroAncestorDead [1,13,5,4,0,14,0] ∧
    PZeroAncestorDead [3,6,11,8,1,8,1] ∧
    PZeroAncestorDead [6,13,2,17,2,16,3] ∧
    PZeroAncestorDead [13,6,6,14,6,12,8] ∧
    PZeroAncestorDead [1,13,5,4,0,14,1] ∧
    PZeroAncestorDead [3,6,11,8,1,8,4] ∧
    PZeroAncestorDead [6,13,2,17,2,16,8] ∧
    PZeroAncestorDead [13,6,6,14,6,12,17] ∧
    PZeroAncestorDead [1,13,5,4,1,15,7] ∧
    PZeroAncestorDead [12,3,8,0,3,7,9] ∧
    PZeroAncestorDead [12,3,8,0,3,7,18] ∧
    PZeroAncestorDead [12,3,8,0,3,16,18] ∧
    PZeroAncestorDead [12,3,8,0,12,7,9] ∧
    PZeroAncestorDead [12,3,8,0,12,7,18] ∧
    PZeroAncestorDead [12,3,8,0,12,16,18] ∧
    PZeroAncestorDead [6,1,18,9,11,3,4] ∧
    PZeroAncestorDead [12,3,17,0,3,7,9] ∧
    PZeroAncestorDead [6,1,18,9,11,3,9] ∧
    PZeroAncestorDead [12,3,17,0,3,7,18] ∧
    PZeroAncestorDead [12,3,17,0,3,16,18] ∧
    PZeroAncestorDead [6,1,18,9,15,13,4] ∧
    PZeroAncestorDead [6,1,18,9,15,13,9] ∧
    PZeroAncestorDead [12,3,17,0,12,7,9] ∧
    PZeroAncestorDead [6,1,18,9,15,13,8] ∧
    PZeroAncestorDead [12,3,17,0,12,7,18] ∧
    PZeroAncestorDead [6,1,18,9,15,17,18] ∧
    PZeroAncestorDead [12,3,17,0,12,16,18] ∧
    PZeroAncestorDead [6,1,18,14,5,13,14] := by
  exact ⟨node0032,node0033,node0034,node0035,node0036,node0037,node0038,node0039,node0040,node0041,node0042,node0043,node0044,node0045,node0046,node0047,node0048,node0049,node0050,node0051,node0052,node0053,node0054,node0055,node0056,node0057,node0058,node0059,node0060,node0061,node0062,node0063⟩

#print axioms pzero_chunk01_certificate

end Actual196SourceNineE8ThirdTwelvePZeroCertificate
