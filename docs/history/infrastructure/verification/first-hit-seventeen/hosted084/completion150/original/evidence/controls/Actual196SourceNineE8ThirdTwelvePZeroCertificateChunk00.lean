import P196.Actual196SourceNineE8ThirdTwelvePZeroFramework

/-!
Bounded exact saved-graph certificate, chunk 00.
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

private theorem node0000 : PZeroAncestorDead [1,2,13,2,7,17,2] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0001 : PZeroAncestorDead [2,5,6,5,15,14,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,5,6,5,15,14,5] = [[1,2,13,2,7,17,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0000

private theorem node0002 : PZeroAncestorDead [1,13,5,2,18,2,0] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0003 : PZeroAncestorDead [3,6,11,5,16,5,1] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,11,5,16,5,1] = [[1,13,5,2,18,2,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0002

private theorem node0004 : PZeroAncestorDead [6,13,2,12,12,11,3] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,12,12,11,3] = [[3,6,11,5,16,5,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0003

private theorem node0005 : PZeroAncestorDead [13,6,6,5,6,3,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,5,6,3,8] = [[6,13,2,12,12,11,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0004

private theorem node0006 : PZeroAncestorDead [1,13,5,2,18,2,2] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0007 : PZeroAncestorDead [3,6,11,5,16,5,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,11,5,16,5,4] = [[1,13,5,2,18,2,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0006

private theorem node0008 : PZeroAncestorDead [6,13,2,12,12,11,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,12,12,11,8] = [[3,6,11,5,16,5,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0007

private theorem node0009 : PZeroAncestorDead [13,6,6,5,6,3,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,5,6,3,17] = [[6,13,2,12,12,11,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0008

private theorem node0010 : PZeroAncestorDead [1,13,5,2,18,3,3] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0011 : PZeroAncestorDead [3,6,11,5,16,7,6] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,11,5,16,7,6] = [[1,13,5,2,18,3,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0010

private theorem node0012 : PZeroAncestorDead [6,13,2,12,12,15,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,12,12,15,13] = [[3,6,11,5,16,7,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0011

private theorem node0013 : PZeroAncestorDead [13,6,6,5,6,12,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,5,6,12,8] = [[6,13,2,12,12,15,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0012

private theorem node0014 : PZeroAncestorDead [1,13,5,2,18,3,4] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0015 : PZeroAncestorDead [3,6,11,5,16,7,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,11,5,16,7,9] = [[1,13,5,2,18,3,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0014

private theorem node0016 : PZeroAncestorDead [6,13,2,12,12,15,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,12,12,15,18] = [[3,6,11,5,16,7,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0015

private theorem node0017 : PZeroAncestorDead [13,6,6,5,6,12,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,5,6,12,17] = [[6,13,2,12,12,15,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0016

private theorem node0018 : PZeroAncestorDead [3,6,11,5,18,10,1] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,11,5,18,10,1] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0019 : PZeroAncestorDead [6,13,2,12,17,1,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,12,17,1,4] = [[3,6,11,5,18,10,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0018

private theorem node0020 : PZeroAncestorDead [13,6,6,5,15,3,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,5,15,3,8] = [[6,13,2,12,17,1,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0019

private theorem node0021 : PZeroAncestorDead [3,6,11,5,18,10,3] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,11,5,18,10,3] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0022 : PZeroAncestorDead [6,13,2,12,17,1,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,12,17,1,8] = [[3,6,11,5,18,10,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0021

private theorem node0023 : PZeroAncestorDead [13,6,6,5,15,3,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,5,15,3,17] = [[6,13,2,12,17,1,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0022

private theorem node0024 : PZeroAncestorDead [3,6,11,5,18,12,6] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,11,5,18,12,6] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0025 : PZeroAncestorDead [6,13,2,12,17,5,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,12,17,5,14] = [[3,6,11,5,18,12,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0024

private theorem node0026 : PZeroAncestorDead [13,6,6,5,15,12,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,5,15,12,8] = [[6,13,2,12,17,5,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0025

private theorem node0027 : PZeroAncestorDead [3,6,11,5,18,12,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,11,5,18,12,8] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0028 : PZeroAncestorDead [6,13,2,12,17,5,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,12,17,5,18] = [[3,6,11,5,18,12,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0027

private theorem node0029 : PZeroAncestorDead [13,6,6,5,15,12,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,5,15,12,17] = [[6,13,2,12,17,5,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0028

private theorem node0030 : PZeroAncestorDead [1,13,5,4,0,12,17] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0031 : PZeroAncestorDead [3,6,11,8,1,5,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,11,8,1,5,16] = [[1,13,5,4,0,12,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0030

theorem pzero_chunk00_certificate :
    PZeroAncestorDead [1,2,13,2,7,17,2] ∧
    PZeroAncestorDead [2,5,6,5,15,14,5] ∧
    PZeroAncestorDead [1,13,5,2,18,2,0] ∧
    PZeroAncestorDead [3,6,11,5,16,5,1] ∧
    PZeroAncestorDead [6,13,2,12,12,11,3] ∧
    PZeroAncestorDead [13,6,6,5,6,3,8] ∧
    PZeroAncestorDead [1,13,5,2,18,2,2] ∧
    PZeroAncestorDead [3,6,11,5,16,5,4] ∧
    PZeroAncestorDead [6,13,2,12,12,11,8] ∧
    PZeroAncestorDead [13,6,6,5,6,3,17] ∧
    PZeroAncestorDead [1,13,5,2,18,3,3] ∧
    PZeroAncestorDead [3,6,11,5,16,7,6] ∧
    PZeroAncestorDead [6,13,2,12,12,15,13] ∧
    PZeroAncestorDead [13,6,6,5,6,12,8] ∧
    PZeroAncestorDead [1,13,5,2,18,3,4] ∧
    PZeroAncestorDead [3,6,11,5,16,7,9] ∧
    PZeroAncestorDead [6,13,2,12,12,15,18] ∧
    PZeroAncestorDead [13,6,6,5,6,12,17] ∧
    PZeroAncestorDead [3,6,11,5,18,10,1] ∧
    PZeroAncestorDead [6,13,2,12,17,1,4] ∧
    PZeroAncestorDead [13,6,6,5,15,3,8] ∧
    PZeroAncestorDead [3,6,11,5,18,10,3] ∧
    PZeroAncestorDead [6,13,2,12,17,1,8] ∧
    PZeroAncestorDead [13,6,6,5,15,3,17] ∧
    PZeroAncestorDead [3,6,11,5,18,12,6] ∧
    PZeroAncestorDead [6,13,2,12,17,5,14] ∧
    PZeroAncestorDead [13,6,6,5,15,12,8] ∧
    PZeroAncestorDead [3,6,11,5,18,12,8] ∧
    PZeroAncestorDead [6,13,2,12,17,5,18] ∧
    PZeroAncestorDead [13,6,6,5,15,12,17] ∧
    PZeroAncestorDead [1,13,5,4,0,12,17] ∧
    PZeroAncestorDead [3,6,11,8,1,5,16] := by
  exact ⟨node0000,node0001,node0002,node0003,node0004,node0005,node0006,node0007,node0008,node0009,node0010,node0011,node0012,node0013,node0014,node0015,node0016,node0017,node0018,node0019,node0020,node0021,node0022,node0023,node0024,node0025,node0026,node0027,node0028,node0029,node0030,node0031⟩

#print axioms pzero_chunk00_certificate

end Actual196SourceNineE8ThirdTwelvePZeroCertificate
