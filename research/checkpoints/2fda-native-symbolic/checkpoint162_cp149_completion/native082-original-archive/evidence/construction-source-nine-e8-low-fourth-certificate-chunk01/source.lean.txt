import P196.Actual196SourceNineE8HighFourthCertificate
import P196.Actual196SourceNineE8LowFourthCertificateChunk00

/-!
Source-only partition of the original low-fourth certificate.
This chunk retains original rows dead032 through dead063.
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

theorem dead032 : SixAncestorDead [3,2,8,4,18,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,2,8,4,18,15] = [[1,11,3,12,8,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead011

theorem dead033 : SixAncestorDead [3,2,8,4,18,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,2,8,4,18,17] = [[1,11,3,12,8,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead012

theorem dead034 : SixAncestorDead [3,2,8,7,3,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,2,8,7,3,16] = [[1,11,3,13,11,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead013

theorem dead035 : SixAncestorDead [3,2,8,7,3,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,2,8,7,3,18] = [[1,11,3,13,11,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead014

theorem dead036 : SixAncestorDead [3,0,1,0,1,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,1,0,1,15] = [[1,10,0,0,0,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead015

theorem dead037 : SixAncestorDead [3,0,1,0,1,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,1,0,1,17] = [[1,10,0,0,0,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead000

theorem dead038 : SixAncestorDead [3,0,1,0,4,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,1,0,4,0] = [[1,10,0,0,2,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead001

theorem dead039 : SixAncestorDead [3,0,1,0,4,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,1,0,4,2] = [[1,10,0,0,2,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead002

theorem dead040 : SixAncestorDead [3,0,3,5,1,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,5,1,10] = [[1,10,1,2,10,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead016

theorem dead041 : SixAncestorDead [3,0,3,5,1,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,5,1,12] = [[1,10,1,2,10,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead003

theorem dead042 : SixAncestorDead [3,0,3,5,3,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,5,3,15] = [[1,10,1,2,11,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead005

theorem dead043 : SixAncestorDead [3,0,3,5,3,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,5,3,17] = [[1,10,1,2,11,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead006

theorem dead044 : SixAncestorDead [3,0,3,7,8,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,7,8,15] = [[1,10,1,3,14,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead007

theorem dead045 : SixAncestorDead [3,0,3,7,8,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,7,8,17] = [[1,10,1,3,14,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead008

theorem dead046 : SixAncestorDead [3,2,8,4,16,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,2,8,4,16,9] = [[1,11,3,12,7,9],[1,11,3,12,7,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead017
    · exact dead018

theorem dead047 : SixAncestorDead [3,2,8,4,18,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,2,8,4,18,14] = [[1,11,3,12,8,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead011

theorem dead048 : SixAncestorDead [3,2,8,7,3,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,2,8,7,3,15] = [[1,11,3,13,11,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead013

theorem dead049 : SixAncestorDead [3,2,8,7,3,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,2,8,7,3,17] = [[1,11,3,13,11,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead014

theorem dead050 : SixAncestorDead [3,0,1,0,4,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,1,0,4,4] = [[1,10,0,0,2,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead019

theorem dead051 : SixAncestorDead [3,0,3,5,1,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,5,1,14] = [[1,10,1,2,10,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead004

theorem dead052 : SixAncestorDead [3,2,8,4,16,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,2,8,4,16,11] = [[1,11,3,12,7,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead009

theorem dead053 : SixAncestorDead [3,2,8,4,16,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,2,8,4,16,13] = [[1,11,3,12,7,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead010

theorem dead054 : SixAncestorDead [3,2,8,4,18,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,2,8,4,18,16] = [[1,11,3,12,8,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead012

theorem dead055 : SixAncestorDead [3,2,8,4,18,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,2,8,4,18,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead056 : SixAncestorDead [6,0,2,0,3,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,2,0,3,12] = [[3,0,1,0,1,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead020

theorem dead057 : SixAncestorDead [6,0,2,0,3,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,2,0,3,17] = [[3,0,1,0,1,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead021

theorem dead058 : SixAncestorDead [6,0,2,0,8,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,2,0,8,2] = [[3,0,1,0,4,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead022

theorem dead059 : SixAncestorDead [6,0,2,0,8,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,2,0,8,7] = [[3,0,1,0,4,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead023

theorem dead060 : SixAncestorDead [6,0,6,10,3,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,10,3,2] = [[3,0,3,5,1,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead024

theorem dead061 : SixAncestorDead [6,0,6,10,3,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,10,3,7] = [[3,0,3,5,1,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead025

theorem dead062 : SixAncestorDead [6,0,6,10,7,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,10,7,12] = [[3,0,3,5,3,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead026

theorem dead063 : SixAncestorDead [6,0,6,10,7,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,10,7,17] = [[3,0,3,5,3,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead027

def lowFourthChunk01Rows : List (List Nat) := [
  [3,2,8,4,18,15],
  [3,2,8,4,18,17],
  [3,2,8,7,3,16],
  [3,2,8,7,3,18],
  [3,0,1,0,1,15],
  [3,0,1,0,1,17],
  [3,0,1,0,4,0],
  [3,0,1,0,4,2],
  [3,0,3,5,1,10],
  [3,0,3,5,1,12],
  [3,0,3,5,3,15],
  [3,0,3,5,3,17],
  [3,0,3,7,8,15],
  [3,0,3,7,8,17],
  [3,2,8,4,16,9],
  [3,2,8,4,18,14],
  [3,2,8,7,3,15],
  [3,2,8,7,3,17],
  [3,0,1,0,4,4],
  [3,0,3,5,1,14],
  [3,2,8,4,16,11],
  [3,2,8,4,16,13],
  [3,2,8,4,18,16],
  [3,2,8,4,18,18],
  [6,0,2,0,3,12],
  [6,0,2,0,3,17],
  [6,0,2,0,8,2],
  [6,0,2,0,8,7],
  [6,0,6,10,3,2],
  [6,0,6,10,3,7],
  [6,0,6,10,7,12],
  [6,0,6,10,7,17]
]

theorem low_fourth_chunk01_graph_dead :
    ∀ p : List Nat, p ∈ lowFourthChunk01Rows → SixAncestorDead p := by
  intro p hp
  simp only [lowFourthChunk01Rows,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dead032
  · exact dead033
  · exact dead034
  · exact dead035
  · exact dead036
  · exact dead037
  · exact dead038
  · exact dead039
  · exact dead040
  · exact dead041
  · exact dead042
  · exact dead043
  · exact dead044
  · exact dead045
  · exact dead046
  · exact dead047
  · exact dead048
  · exact dead049
  · exact dead050
  · exact dead051
  · exact dead052
  · exact dead053
  · exact dead054
  · exact dead055
  · exact dead056
  · exact dead057
  · exact dead058
  · exact dead059
  · exact dead060
  · exact dead061
  · exact dead062
  · exact dead063

#print axioms dead032
#print axioms dead033
#print axioms dead034
#print axioms dead035
#print axioms dead036
#print axioms dead037
#print axioms dead038
#print axioms dead039
#print axioms dead040
#print axioms dead041
#print axioms dead042
#print axioms dead043
#print axioms dead044
#print axioms dead045
#print axioms dead046
#print axioms dead047
#print axioms dead048
#print axioms dead049
#print axioms dead050
#print axioms dead051
#print axioms dead052
#print axioms dead053
#print axioms dead054
#print axioms dead055
#print axioms dead056
#print axioms dead057
#print axioms dead058
#print axioms dead059
#print axioms dead060
#print axioms dead061
#print axioms dead062
#print axioms dead063
#print axioms low_fourth_chunk01_graph_dead

end Actual196SourceNineE8LowFourthCertificate
