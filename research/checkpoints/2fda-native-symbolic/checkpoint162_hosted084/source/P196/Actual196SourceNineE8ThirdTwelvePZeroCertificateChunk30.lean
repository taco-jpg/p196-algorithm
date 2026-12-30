import P196.Actual196SourceNineE8ThirdTwelvePZeroFramework
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk24
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk25
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk26

/-!
Bounded exact saved-graph certificate, chunk 30.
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

private theorem node0960 : PZeroAncestorDead [3,0,1,2,12,14,11] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,1,2,12,14,11] = [[1,10,0,1,6,7,5]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk24_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node0961 : PZeroAncestorDead [6,0,2,5,5,10,3] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,2,5,5,10,3] = [[3,0,1,2,12,14,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0960

private theorem node0962 : PZeroAncestorDead [12,0,4,10,11,0,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,4,10,11,0,7] = [[6,0,2,5,5,10,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0961

private theorem node0963 : PZeroAncestorDead [12,0,4,10,11,0,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,4,10,11,0,16] = [[6,0,2,5,5,10,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk24_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node0964 : PZeroAncestorDead [6,0,2,5,5,9,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,2,5,5,9,18] = [[3,0,1,2,12,14,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk24_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node0965 : PZeroAncestorDead [12,0,4,10,11,9,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,4,10,11,9,16] = [[6,0,2,5,5,9,18],[6,0,2,5,5,14,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0964
    · exact pzero_chunk24_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node0966 : PZeroAncestorDead [6,0,6,10,10,9,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,10,10,9,13] = [[3,0,3,5,5,4,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk24_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node0967 : PZeroAncestorDead [12,0,13,1,2,0,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,1,2,0,7] = [[6,0,6,10,10,9,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0966

private theorem node0968 : PZeroAncestorDead [12,0,13,1,2,0,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,1,2,0,16] = [[6,0,6,10,10,9,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk25_certificate.2.2.1

private theorem node0969 : PZeroAncestorDead [12,0,13,1,11,0,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,1,11,0,7] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0970 : PZeroAncestorDead [12,0,13,1,11,0,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,1,11,0,16] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0971 : PZeroAncestorDead [6,0,6,10,15,4,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,10,15,4,8] = [[3,0,3,5,7,12,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk25_certificate.2.2.2.2.2.2.2.1

private theorem node0972 : PZeroAncestorDead [12,0,13,1,11,9,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,1,11,9,16] = [[6,0,6,10,15,4,8],[6,0,6,10,15,9,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0971
    · exact pzero_chunk25_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node0973 : PZeroAncestorDead [6,0,6,15,0,10,3] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,15,0,10,3] = [[3,0,3,7,10,4,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk25_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node0974 : PZeroAncestorDead [12,0,13,10,2,0,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,10,2,0,7] = [[6,0,6,15,0,10,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0973

private theorem node0975 : PZeroAncestorDead [12,0,13,10,2,0,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,10,2,0,16] = [[6,0,6,15,0,10,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk25_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node0976 : PZeroAncestorDead [12,0,13,10,11,0,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,10,11,0,7] = [[6,0,6,15,5,0,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk25_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node0977 : PZeroAncestorDead [6,0,6,15,5,0,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,15,5,0,8] = [[3,0,3,7,12,9,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk25_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node0978 : PZeroAncestorDead [12,0,13,10,11,0,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,10,11,0,16] = [[6,0,6,15,5,0,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0977

private theorem node0979 : PZeroAncestorDead [6,0,6,15,5,4,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,15,5,4,18] = [[3,0,3,7,12,11,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk26_certificate.2.2.1

private theorem node0980 : PZeroAncestorDead [12,0,13,10,11,9,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,10,11,9,16] = [[6,0,6,15,5,4,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0979

private theorem node0981 : PZeroAncestorDead [6,4,16,10,0,10,3] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,10,0,10,3] = [[3,2,8,5,0,5,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk26_certificate.2.2.2.2.2.1

private theorem node0982 : PZeroAncestorDead [12,9,13,1,2,0,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,1,2,0,7] = [[6,4,16,10,0,10,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0981

private theorem node0983 : PZeroAncestorDead [12,9,13,1,2,0,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,1,2,0,16] = [[6,4,16,10,0,10,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk26_certificate.2.2.2.2.2.2.2.2.2.1

private theorem node0984 : PZeroAncestorDead [12,9,13,1,11,0,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,1,11,0,7] = [[6,4,16,10,5,0,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk26_certificate.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node0985 : PZeroAncestorDead [6,4,16,10,5,0,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,10,5,0,8] = [[3,2,8,5,2,10,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk26_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node0986 : PZeroAncestorDead [12,9,13,1,11,0,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,1,11,0,16] = [[6,4,16,10,5,0,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0985

private theorem node0987 : PZeroAncestorDead [6,4,16,10,5,4,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,10,5,4,18] = [[3,2,8,5,2,12,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk26_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node0988 : PZeroAncestorDead [12,9,13,1,11,9,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,1,11,9,16] = [[6,4,16,10,5,4,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0987

private theorem node0989 : PZeroAncestorDead [6,4,16,14,10,9,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,14,10,9,13] = [[3,2,8,7,5,4,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk26_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node0990 : PZeroAncestorDead [12,9,13,10,2,0,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,10,2,0,7] = [[6,4,16,14,10,9,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0989

private theorem node0991 : PZeroAncestorDead [12,9,13,10,2,0,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,10,2,0,16] = [[6,4,16,14,10,9,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk26_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem pzero_chunk30_certificate :
    PZeroAncestorDead [3,0,1,2,12,14,11] ∧
    PZeroAncestorDead [6,0,2,5,5,10,3] ∧
    PZeroAncestorDead [12,0,4,10,11,0,7] ∧
    PZeroAncestorDead [12,0,4,10,11,0,16] ∧
    PZeroAncestorDead [6,0,2,5,5,9,18] ∧
    PZeroAncestorDead [12,0,4,10,11,9,16] ∧
    PZeroAncestorDead [6,0,6,10,10,9,13] ∧
    PZeroAncestorDead [12,0,13,1,2,0,7] ∧
    PZeroAncestorDead [12,0,13,1,2,0,16] ∧
    PZeroAncestorDead [12,0,13,1,11,0,7] ∧
    PZeroAncestorDead [12,0,13,1,11,0,16] ∧
    PZeroAncestorDead [6,0,6,10,15,4,8] ∧
    PZeroAncestorDead [12,0,13,1,11,9,16] ∧
    PZeroAncestorDead [6,0,6,15,0,10,3] ∧
    PZeroAncestorDead [12,0,13,10,2,0,7] ∧
    PZeroAncestorDead [12,0,13,10,2,0,16] ∧
    PZeroAncestorDead [12,0,13,10,11,0,7] ∧
    PZeroAncestorDead [6,0,6,15,5,0,8] ∧
    PZeroAncestorDead [12,0,13,10,11,0,16] ∧
    PZeroAncestorDead [6,0,6,15,5,4,18] ∧
    PZeroAncestorDead [12,0,13,10,11,9,16] ∧
    PZeroAncestorDead [6,4,16,10,0,10,3] ∧
    PZeroAncestorDead [12,9,13,1,2,0,7] ∧
    PZeroAncestorDead [12,9,13,1,2,0,16] ∧
    PZeroAncestorDead [12,9,13,1,11,0,7] ∧
    PZeroAncestorDead [6,4,16,10,5,0,8] ∧
    PZeroAncestorDead [12,9,13,1,11,0,16] ∧
    PZeroAncestorDead [6,4,16,10,5,4,18] ∧
    PZeroAncestorDead [12,9,13,1,11,9,16] ∧
    PZeroAncestorDead [6,4,16,14,10,9,13] ∧
    PZeroAncestorDead [12,9,13,10,2,0,7] ∧
    PZeroAncestorDead [12,9,13,10,2,0,16] := by
  exact ⟨node0960,node0961,node0962,node0963,node0964,node0965,node0966,node0967,node0968,node0969,node0970,node0971,node0972,node0973,node0974,node0975,node0976,node0977,node0978,node0979,node0980,node0981,node0982,node0983,node0984,node0985,node0986,node0987,node0988,node0989,node0990,node0991⟩

#print axioms pzero_chunk30_certificate

end Actual196SourceNineE8ThirdTwelvePZeroCertificate
