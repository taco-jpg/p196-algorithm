import P196.Actual196SourceNineE8ThirdTwelvePZeroFramework
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk23
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk26
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk27
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk29
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk30

/-!
Bounded exact saved-graph certificate, chunk 31.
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

private theorem node0992 : PZeroAncestorDead [12,9,13,10,11,0,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,10,11,0,7] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0993 : PZeroAncestorDead [12,9,13,10,11,0,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,10,11,0,16] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0994 : PZeroAncestorDead [6,4,16,14,15,4,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,14,15,4,8] = [[3,2,8,7,7,12,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk26_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node0995 : PZeroAncestorDead [12,9,13,10,11,9,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,10,11,9,16] = [[6,4,16,14,15,4,8],[6,4,16,14,15,9,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node0994
    · exact pzero_chunk27_certificate.1

private theorem node0996 : PZeroAncestorDead [3,3,4,5,3,2,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,3,4,5,3,2,7] = [[1,11,11,12,1,1,3],[12,0,4,1,2,0,7],[12,0,4,1,2,0,16],[12,0,4,1,11,0,7],[12,0,4,1,11,0,16],[12,0,4,1,11,9,16],[12,0,4,10,2,0,7],[12,0,4,10,2,0,16],[12,0,4,10,11,0,7],[12,0,4,10,11,0,16],[12,0,4,10,11,9,16],[12,0,13,1,2,0,7],[12,0,13,1,2,0,16],[12,0,13,1,11,0,7],[12,0,13,1,11,0,16],[12,0,13,1,11,9,16],[12,0,13,10,2,0,7],[12,0,13,10,2,0,16],[12,0,13,10,11,0,7],[12,0,13,10,11,0,16],[12,0,13,10,11,9,16],[12,9,13,1,2,0,7],[12,9,13,1,2,0,16],[12,9,13,1,11,0,7],[12,9,13,1,11,0,16],[12,9,13,1,11,9,16],[12,9,13,10,2,0,7],[12,9,13,10,2,0,16],[12,9,13,10,11,0,7],[12,9,13,10,11,0,16],[12,9,13,10,11,9,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pzero_chunk23_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk29_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk29_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk29_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk29_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk29_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk29_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk29_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    · exact pzero_chunk30_certificate.2.2.1
    · exact pzero_chunk30_certificate.2.2.2.1
    · exact pzero_chunk30_certificate.2.2.2.2.2.1
    · exact pzero_chunk30_certificate.2.2.2.2.2.2.2.1
    · exact pzero_chunk30_certificate.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk30_certificate.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk30_certificate.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk30_certificate.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk30_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk30_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk30_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk30_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk30_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk30_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk30_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk30_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk30_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk30_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk30_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk30_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    · exact node0992
    · exact node0993
    · exact node0995

private theorem node0997 : PZeroAncestorDead [6,6,8,10,6,4,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,6,8,10,6,4,14] = [[3,3,4,5,3,2,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0996

private theorem node0998 : PZeroAncestorDead [12,12,17,0,13,9,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,12,17,0,13,9,8] = [[6,6,8,10,6,4,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0997

private theorem node0999 : PZeroAncestorDead [6,6,8,9,16,14,3] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,6,8,9,16,14,3] = [[3,3,4,4,18,6,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk27_certificate.2.2.2.2.2.2.1

private theorem node1000 : PZeroAncestorDead [3,3,4,7,8,2,2] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,3,4,7,8,2,2] = [[1,11,11,13,3,11,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk27_certificate.2.2.2.2.2.2.2.2.1

private theorem node1001 : PZeroAncestorDead [3,15,1,6,12,3,2] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1002 : PZeroAncestorDead [7,10,3,13,4,7,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,3,13,4,7,4] = [[3,15,1,6,12,3,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1001

private theorem node1003 : PZeroAncestorDead [3,15,1,6,9,13,4] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1004 : PZeroAncestorDead [3,15,1,6,9,13,9] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1005 : PZeroAncestorDead [3,15,1,6,14,12,14] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1006 : PZeroAncestorDead [7,10,3,13,9,6,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,3,13,9,6,9] = [[3,15,1,6,9,13,4],[3,15,1,6,9,13,9],[3,15,1,6,14,12,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact node1003
    · exact node1004
    · exact node1005

private theorem node1007 : PZeroAncestorDead [3,15,1,6,9,13,6] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1008 : PZeroAncestorDead [3,15,1,6,14,12,16] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1009 : PZeroAncestorDead [7,10,3,13,9,6,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,3,13,9,6,14] = [[3,15,1,6,9,13,6],[3,15,1,6,14,12,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node1007
    · exact node1008

private theorem node1010 : PZeroAncestorDead [15,0,8,6,9,14,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,8,6,9,14,9] = [[7,10,3,13,4,7,4],[7,10,3,13,9,6,9],[7,10,3,13,9,6,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact node1002
    · exact node1006
    · exact node1009

private theorem node1011 : PZeroAncestorDead [3,15,3,11,11,18,1] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1012 : PZeroAncestorDead [7,10,8,3,4,17,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,8,3,4,17,4] = [[3,15,3,11,11,18,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1011

private theorem node1013 : PZeroAncestorDead [3,15,3,11,11,18,4] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1014 : PZeroAncestorDead [3,15,3,11,11,18,9] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1015 : PZeroAncestorDead [7,10,8,3,4,17,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,10,8,3,4,17,9] = [[3,15,3,11,11,18,4],[3,15,3,11,11,18,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node1013
    · exact node1014

private theorem node1016 : PZeroAncestorDead [15,0,17,6,9,14,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,0,17,6,9,14,9] = [[7,10,8,3,4,17,4],[7,10,8,3,4,17,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node1012
    · exact node1015

private theorem node1017 : PZeroAncestorDead [3,14,18,15,16,12,14] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1018 : PZeroAncestorDead [7,9,18,12,14,6,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,9,18,12,14,6,9] = [[3,14,18,15,16,12,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1017

private theorem node1019 : PZeroAncestorDead [3,14,18,15,16,12,16] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1020 : PZeroAncestorDead [7,9,18,12,14,6,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,9,18,12,14,6,14] = [[3,14,18,15,16,12,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1019

private theorem node1021 : PZeroAncestorDead [3,17,8,11,4,8,12] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1022 : PZeroAncestorDead [3,17,8,11,9,8,2] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1023 : PZeroAncestorDead [7,14,18,2,9,17,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,14,18,2,9,17,4] = [[3,17,8,11,4,8,12],[3,17,8,11,9,8,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node1021
    · exact node1022

theorem pzero_chunk31_certificate :
    PZeroAncestorDead [12,9,13,10,11,0,7] ∧
    PZeroAncestorDead [12,9,13,10,11,0,16] ∧
    PZeroAncestorDead [6,4,16,14,15,4,8] ∧
    PZeroAncestorDead [12,9,13,10,11,9,16] ∧
    PZeroAncestorDead [3,3,4,5,3,2,7] ∧
    PZeroAncestorDead [6,6,8,10,6,4,14] ∧
    PZeroAncestorDead [12,12,17,0,13,9,8] ∧
    PZeroAncestorDead [6,6,8,9,16,14,3] ∧
    PZeroAncestorDead [3,3,4,7,8,2,2] ∧
    PZeroAncestorDead [3,15,1,6,12,3,2] ∧
    PZeroAncestorDead [7,10,3,13,4,7,4] ∧
    PZeroAncestorDead [3,15,1,6,9,13,4] ∧
    PZeroAncestorDead [3,15,1,6,9,13,9] ∧
    PZeroAncestorDead [3,15,1,6,14,12,14] ∧
    PZeroAncestorDead [7,10,3,13,9,6,9] ∧
    PZeroAncestorDead [3,15,1,6,9,13,6] ∧
    PZeroAncestorDead [3,15,1,6,14,12,16] ∧
    PZeroAncestorDead [7,10,3,13,9,6,14] ∧
    PZeroAncestorDead [15,0,8,6,9,14,9] ∧
    PZeroAncestorDead [3,15,3,11,11,18,1] ∧
    PZeroAncestorDead [7,10,8,3,4,17,4] ∧
    PZeroAncestorDead [3,15,3,11,11,18,4] ∧
    PZeroAncestorDead [3,15,3,11,11,18,9] ∧
    PZeroAncestorDead [7,10,8,3,4,17,9] ∧
    PZeroAncestorDead [15,0,17,6,9,14,9] ∧
    PZeroAncestorDead [3,14,18,15,16,12,14] ∧
    PZeroAncestorDead [7,9,18,12,14,6,9] ∧
    PZeroAncestorDead [3,14,18,15,16,12,16] ∧
    PZeroAncestorDead [7,9,18,12,14,6,14] ∧
    PZeroAncestorDead [3,17,8,11,4,8,12] ∧
    PZeroAncestorDead [3,17,8,11,9,8,2] ∧
    PZeroAncestorDead [7,14,18,2,9,17,4] := by
  exact ⟨node0992,node0993,node0994,node0995,node0996,node0997,node0998,node0999,node1000,node1001,node1002,node1003,node1004,node1005,node1006,node1007,node1008,node1009,node1010,node1011,node1012,node1013,node1014,node1015,node1016,node1017,node1018,node1019,node1020,node1021,node1022,node1023⟩

#print axioms pzero_chunk31_certificate

end Actual196SourceNineE8ThirdTwelvePZeroCertificate
