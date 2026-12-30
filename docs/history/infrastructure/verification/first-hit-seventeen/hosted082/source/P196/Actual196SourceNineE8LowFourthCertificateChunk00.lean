import P196.Actual196SourceNineE8HighFourthCertificate

/-!
Source-only partition of the original low-fourth certificate.
This chunk retains original rows dead000 through dead031.
Every row proof body and both original kernel decisions are unchanged.
Only row lemmas needed by another chunk are exposed as technical reuse.
The original native080 failure remains separate; this source has no native entry.
-/
namespace Actual196SourceNineE8LowFourthCertificate

open SevenColumn
open Actual196SourceNineE8HighFourthCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem dead000 : SixAncestorDead [1,10,0,0,0,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,0,0,0,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead001 : SixAncestorDead [1,10,0,0,2,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,0,0,2,0] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead002 : SixAncestorDead [1,10,0,0,2,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,0,0,2,1] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead003 : SixAncestorDead [1,10,1,2,10,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,1,2,10,15] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead004 : SixAncestorDead [1,10,1,2,10,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,1,2,10,16] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead005 : SixAncestorDead [1,10,1,2,11,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,1,2,11,17] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead006 : SixAncestorDead [1,10,1,2,11,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,1,2,11,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead007 : SixAncestorDead [1,10,1,3,14,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,1,3,14,7] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead008 : SixAncestorDead [1,10,1,3,14,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,1,3,14,8] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead009 : SixAncestorDead [1,11,3,12,7,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,11,3,12,7,15] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead010 : SixAncestorDead [1,11,3,12,7,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,11,3,12,7,16] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead011 : SixAncestorDead [1,11,3,12,8,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,11,3,12,8,17] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead012 : SixAncestorDead [1,11,3,12,8,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,11,3,12,8,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead013 : SixAncestorDead [1,11,3,13,11,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,11,3,13,11,7] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead014 : SixAncestorDead [1,11,3,13,11,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,11,3,13,11,8] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead015 : SixAncestorDead [1,10,0,0,0,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,0,0,0,17] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead016 : SixAncestorDead [1,10,1,2,10,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,1,2,10,14] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead017 : SixAncestorDead [1,11,3,12,7,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,11,3,12,7,9] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead018 : SixAncestorDead [1,11,3,12,7,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,11,3,12,7,14] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead019 : SixAncestorDead [1,10,0,0,2,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,0,0,2,2] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead020 : SixAncestorDead [3,0,1,0,1,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,1,0,1,16] = [[1,10,0,0,0,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead000

theorem dead021 : SixAncestorDead [3,0,1,0,1,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,1,0,1,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead022 : SixAncestorDead [3,0,1,0,4,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,1,0,4,1] = [[1,10,0,0,2,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead001

theorem dead023 : SixAncestorDead [3,0,1,0,4,3] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,1,0,4,3] = [[1,10,0,0,2,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead002

theorem dead024 : SixAncestorDead [3,0,3,5,1,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,5,1,11] = [[1,10,1,2,10,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead003

theorem dead025 : SixAncestorDead [3,0,3,5,1,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,5,1,13] = [[1,10,1,2,10,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead004

theorem dead026 : SixAncestorDead [3,0,3,5,3,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,5,3,16] = [[1,10,1,2,11,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead005

theorem dead027 : SixAncestorDead [3,0,3,5,3,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,5,3,18] = [[1,10,1,2,11,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead006

theorem dead028 : SixAncestorDead [3,0,3,7,8,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,7,8,16] = [[1,10,1,3,14,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead007

theorem dead029 : SixAncestorDead [3,0,3,7,8,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,7,8,18] = [[1,10,1,3,14,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead008

theorem dead030 : SixAncestorDead [3,2,8,4,16,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,2,8,4,16,10] = [[1,11,3,12,7,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead009

theorem dead031 : SixAncestorDead [3,2,8,4,16,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,2,8,4,16,12] = [[1,11,3,12,7,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead010

def lowFourthChunk00Rows : List (List Nat) := [
  [1,10,0,0,0,18],
  [1,10,0,0,2,0],
  [1,10,0,0,2,1],
  [1,10,1,2,10,15],
  [1,10,1,2,10,16],
  [1,10,1,2,11,17],
  [1,10,1,2,11,18],
  [1,10,1,3,14,7],
  [1,10,1,3,14,8],
  [1,11,3,12,7,15],
  [1,11,3,12,7,16],
  [1,11,3,12,8,17],
  [1,11,3,12,8,18],
  [1,11,3,13,11,7],
  [1,11,3,13,11,8],
  [1,10,0,0,0,17],
  [1,10,1,2,10,14],
  [1,11,3,12,7,9],
  [1,11,3,12,7,14],
  [1,10,0,0,2,2],
  [3,0,1,0,1,16],
  [3,0,1,0,1,18],
  [3,0,1,0,4,1],
  [3,0,1,0,4,3],
  [3,0,3,5,1,11],
  [3,0,3,5,1,13],
  [3,0,3,5,3,16],
  [3,0,3,5,3,18],
  [3,0,3,7,8,16],
  [3,0,3,7,8,18],
  [3,2,8,4,16,10],
  [3,2,8,4,16,12]
]

theorem low_fourth_chunk00_graph_dead :
    ∀ p : List Nat, p ∈ lowFourthChunk00Rows → SixAncestorDead p := by
  intro p hp
  simp only [lowFourthChunk00Rows,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dead000
  · exact dead001
  · exact dead002
  · exact dead003
  · exact dead004
  · exact dead005
  · exact dead006
  · exact dead007
  · exact dead008
  · exact dead009
  · exact dead010
  · exact dead011
  · exact dead012
  · exact dead013
  · exact dead014
  · exact dead015
  · exact dead016
  · exact dead017
  · exact dead018
  · exact dead019
  · exact dead020
  · exact dead021
  · exact dead022
  · exact dead023
  · exact dead024
  · exact dead025
  · exact dead026
  · exact dead027
  · exact dead028
  · exact dead029
  · exact dead030
  · exact dead031

#print axioms dead000
#print axioms dead001
#print axioms dead002
#print axioms dead003
#print axioms dead004
#print axioms dead005
#print axioms dead006
#print axioms dead007
#print axioms dead008
#print axioms dead009
#print axioms dead010
#print axioms dead011
#print axioms dead012
#print axioms dead013
#print axioms dead014
#print axioms dead015
#print axioms dead016
#print axioms dead017
#print axioms dead018
#print axioms dead019
#print axioms dead020
#print axioms dead021
#print axioms dead022
#print axioms dead023
#print axioms dead024
#print axioms dead025
#print axioms dead026
#print axioms dead027
#print axioms dead028
#print axioms dead029
#print axioms dead030
#print axioms dead031
#print axioms low_fourth_chunk00_graph_dead

end Actual196SourceNineE8LowFourthCertificate
