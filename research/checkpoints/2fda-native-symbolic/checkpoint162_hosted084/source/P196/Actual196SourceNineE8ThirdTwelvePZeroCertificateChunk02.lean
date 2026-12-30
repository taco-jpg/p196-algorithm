import P196.Actual196SourceNineE8ThirdTwelvePZeroFramework
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk01

/-!
Bounded exact saved-graph certificate, chunk 02.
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

private theorem node0064 : PZeroAncestorDead [12,3,17,9,12,7,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,3,17,9,12,7,9] = [[6,1,18,14,5,13,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk01_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem node0065 : PZeroAncestorDead [6,1,18,14,5,13,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,1,18,14,5,13,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0066 : PZeroAncestorDead [12,3,17,9,12,7,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,3,17,9,12,7,18] = [[6,1,18,14,5,13,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0065

private theorem node0067 : PZeroAncestorDead [6,1,18,14,5,18,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,1,18,14,5,18,8] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0068 : PZeroAncestorDead [12,3,17,9,12,16,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,3,17,9,12,16,18] = [[6,1,18,14,5,18,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0067

private theorem node0069 : PZeroAncestorDead [1,11,10,9,9,17,17] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0070 : PZeroAncestorDead [3,3,2,0,0,16,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,3,2,0,0,16,16] = [[1,11,10,9,9,17,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0069

private theorem node0071 : PZeroAncestorDead [6,6,4,0,1,13,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,6,4,0,1,13,14] = [[3,3,2,0,0,16,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0070

private theorem node0072 : PZeroAncestorDead [12,12,8,0,3,7,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,12,8,0,3,7,9] = [[6,6,4,0,1,13,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0071

private theorem node0073 : PZeroAncestorDead [1,11,10,9,9,17,18] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0074 : PZeroAncestorDead [3,3,2,0,0,16,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,3,2,0,0,16,18] = [[1,11,10,9,9,17,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0073

private theorem node0075 : PZeroAncestorDead [6,6,4,0,1,13,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,6,4,0,1,13,18] = [[3,3,2,0,0,16,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0074

private theorem node0076 : PZeroAncestorDead [12,12,8,0,3,7,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,12,8,0,3,7,18] = [[6,6,4,0,1,13,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0075

private theorem node0077 : PZeroAncestorDead [6,6,4,0,1,18,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,6,4,0,1,18,8] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0078 : PZeroAncestorDead [12,12,8,0,3,16,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,12,8,0,3,16,18] = [[6,6,4,0,1,18,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0077

private theorem node0079 : PZeroAncestorDead [1,11,10,9,11,0,4] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0080 : PZeroAncestorDead [3,3,2,0,3,1,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,3,2,0,3,1,9] = [[1,11,10,9,11,0,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0079

private theorem node0081 : PZeroAncestorDead [1,11,10,9,11,0,7] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0082 : PZeroAncestorDead [3,3,2,0,3,1,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,3,2,0,3,1,14] = [[1,11,10,9,11,0,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0081

private theorem node0083 : PZeroAncestorDead [6,6,4,0,6,3,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,6,4,0,6,3,9] = [[3,3,2,0,3,1,9],[3,3,2,0,3,1,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0080
    · exact node0082

private theorem node0084 : PZeroAncestorDead [1,11,10,9,11,0,8] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0085 : PZeroAncestorDead [3,3,2,0,3,1,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,3,2,0,3,1,17] = [[1,11,10,9,11,0,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0084

private theorem node0086 : PZeroAncestorDead [6,6,4,0,6,3,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,6,4,0,6,3,14] = [[3,3,2,0,3,1,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0085

private theorem node0087 : PZeroAncestorDead [12,12,8,0,12,7,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,12,8,0,12,7,9] = [[6,6,4,0,6,3,9],[6,6,4,0,6,3,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0083
    · exact node0086

private theorem node0088 : PZeroAncestorDead [12,12,8,0,12,7,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,12,8,0,12,7,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0089 : PZeroAncestorDead [1,11,10,9,11,1,12] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0090 : PZeroAncestorDead [3,3,2,0,3,4,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,3,2,0,3,4,4] = [[1,11,10,9,11,1,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0089

private theorem node0091 : PZeroAncestorDead [6,6,4,0,6,8,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,6,4,0,6,8,9] = [[3,3,2,0,3,4,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0090

private theorem node0092 : PZeroAncestorDead [12,12,8,0,12,16,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,12,8,0,12,16,18] = [[6,6,4,0,6,8,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0091

private theorem node0093 : PZeroAncestorDead [3,3,4,5,0,11,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,3,4,5,0,11,14] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0094 : PZeroAncestorDead [6,6,8,10,1,3,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,6,8,10,1,3,9] = [[3,3,4,5,0,11,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0093

private theorem node0095 : PZeroAncestorDead [3,3,4,5,0,11,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,3,4,5,0,11,16] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem pzero_chunk02_certificate :
    PZeroAncestorDead [12,3,17,9,12,7,9] ∧
    PZeroAncestorDead [6,1,18,14,5,13,18] ∧
    PZeroAncestorDead [12,3,17,9,12,7,18] ∧
    PZeroAncestorDead [6,1,18,14,5,18,8] ∧
    PZeroAncestorDead [12,3,17,9,12,16,18] ∧
    PZeroAncestorDead [1,11,10,9,9,17,17] ∧
    PZeroAncestorDead [3,3,2,0,0,16,16] ∧
    PZeroAncestorDead [6,6,4,0,1,13,14] ∧
    PZeroAncestorDead [12,12,8,0,3,7,9] ∧
    PZeroAncestorDead [1,11,10,9,9,17,18] ∧
    PZeroAncestorDead [3,3,2,0,0,16,18] ∧
    PZeroAncestorDead [6,6,4,0,1,13,18] ∧
    PZeroAncestorDead [12,12,8,0,3,7,18] ∧
    PZeroAncestorDead [6,6,4,0,1,18,8] ∧
    PZeroAncestorDead [12,12,8,0,3,16,18] ∧
    PZeroAncestorDead [1,11,10,9,11,0,4] ∧
    PZeroAncestorDead [3,3,2,0,3,1,9] ∧
    PZeroAncestorDead [1,11,10,9,11,0,7] ∧
    PZeroAncestorDead [3,3,2,0,3,1,14] ∧
    PZeroAncestorDead [6,6,4,0,6,3,9] ∧
    PZeroAncestorDead [1,11,10,9,11,0,8] ∧
    PZeroAncestorDead [3,3,2,0,3,1,17] ∧
    PZeroAncestorDead [6,6,4,0,6,3,14] ∧
    PZeroAncestorDead [12,12,8,0,12,7,9] ∧
    PZeroAncestorDead [12,12,8,0,12,7,18] ∧
    PZeroAncestorDead [1,11,10,9,11,1,12] ∧
    PZeroAncestorDead [3,3,2,0,3,4,4] ∧
    PZeroAncestorDead [6,6,4,0,6,8,9] ∧
    PZeroAncestorDead [12,12,8,0,12,16,18] ∧
    PZeroAncestorDead [3,3,4,5,0,11,14] ∧
    PZeroAncestorDead [6,6,8,10,1,3,9] ∧
    PZeroAncestorDead [3,3,4,5,0,11,16] := by
  exact ⟨node0064,node0065,node0066,node0067,node0068,node0069,node0070,node0071,node0072,node0073,node0074,node0075,node0076,node0077,node0078,node0079,node0080,node0081,node0082,node0083,node0084,node0085,node0086,node0087,node0088,node0089,node0090,node0091,node0092,node0093,node0094,node0095⟩

#print axioms pzero_chunk02_certificate

end Actual196SourceNineE8ThirdTwelvePZeroCertificate
