import P196.Actual196SourceNineE8HighFourthCertificate
import P196.Actual196SourceNineE8LowFourthCertificateChunk00
import P196.Actual196SourceNineE8LowFourthCertificateChunk01
import P196.Actual196SourceNineE8LowFourthCertificateChunk02

/-!
Source-only partition of the original low-fourth certificate.
This chunk retains original rows dead096 through dead127.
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

theorem dead096 : SixAncestorDead [6,0,6,10,3,3] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,10,3,3] = [[3,0,3,5,1,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead024

theorem dead097 : SixAncestorDead [6,0,6,10,3,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,10,3,8] = [[3,0,3,5,1,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead051

theorem dead098 : SixAncestorDead [6,0,6,10,7,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,10,7,13] = [[3,0,3,5,3,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead026

theorem dead099 : SixAncestorDead [6,0,6,10,7,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,10,7,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead100 : SixAncestorDead [6,0,6,9,18,3] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,9,18,3] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead101 : SixAncestorDead [6,0,6,14,17,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,14,17,13] = [[3,0,3,7,8,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead028

theorem dead102 : SixAncestorDead [6,0,6,9,18,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,9,18,7] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead103 : SixAncestorDead [6,0,6,14,17,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,14,17,17] = [[3,0,3,7,8,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead029

theorem dead104 : SixAncestorDead [6,4,16,9,13,3] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,9,13,3] = [[3,2,8,4,16,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead052

theorem dead105 : SixAncestorDead [6,4,16,9,13,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,9,13,7] = [[3,2,8,4,16,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead053

theorem dead106 : SixAncestorDead [6,4,16,9,17,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,9,17,13] = [[3,2,8,4,18,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead054

theorem dead107 : SixAncestorDead [6,4,16,9,17,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,9,17,17] = [[3,2,8,4,18,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead055

theorem dead108 : SixAncestorDead [6,4,16,14,7,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,14,7,13] = [[3,2,8,7,3,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead034

theorem dead109 : SixAncestorDead [6,4,16,14,7,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,14,7,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead110 : SixAncestorDead [1,10,7,18,2,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,7,18,2,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead111 : SixAncestorDead [1,11,10,8,0,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,11,10,8,0,9] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead112 : SixAncestorDead [1,11,10,8,0,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,11,10,8,0,14] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead113 : SixAncestorDead [1,11,10,8,0,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,11,10,8,0,17] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead114 : SixAncestorDead [1,11,10,8,0,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,11,10,8,0,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead115 : SixAncestorDead [1,11,11,10,10,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,11,11,10,10,15] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead116 : SixAncestorDead [1,11,11,11,13,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,11,11,11,13,5] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead117 : SixAncestorDead [12,0,4,0,7,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,4,0,7,5] = [[6,0,2,0,3,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead056

theorem dead118 : SixAncestorDead [12,0,4,0,7,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,4,0,7,14] = [[6,0,2,0,3,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead057

theorem dead119 : SixAncestorDead [12,0,4,0,16,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,4,0,16,5] = [[6,0,2,0,8,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead058

theorem dead120 : SixAncestorDead [12,0,4,0,16,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,4,0,16,14] = [[6,0,2,0,8,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead059

theorem dead121 : SixAncestorDead [12,0,13,0,7,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,0,7,5] = [[6,0,6,10,3,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead060

theorem dead122 : SixAncestorDead [12,0,13,0,7,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,0,7,14] = [[6,0,6,10,3,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead061

theorem dead123 : SixAncestorDead [12,0,13,0,16,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,0,16,5] = [[6,0,6,10,7,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead062

theorem dead124 : SixAncestorDead [12,0,13,0,16,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,0,16,14] = [[6,0,6,10,7,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead063

theorem dead125 : SixAncestorDead [12,0,13,9,16,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,9,16,5] = [[6,0,6,9,18,2],[6,0,6,14,17,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead064
    · exact dead065

theorem dead126 : SixAncestorDead [12,0,13,9,16,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,9,16,14] = [[6,0,6,9,18,6],[6,0,6,14,17,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead066
    · exact dead067

theorem dead127 : SixAncestorDead [12,9,13,0,7,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,0,7,5] = [[6,4,16,9,13,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead068

def lowFourthChunk03Rows : List (List Nat) := [
  [6,0,6,10,3,3],
  [6,0,6,10,3,8],
  [6,0,6,10,7,13],
  [6,0,6,10,7,18],
  [6,0,6,9,18,3],
  [6,0,6,14,17,13],
  [6,0,6,9,18,7],
  [6,0,6,14,17,17],
  [6,4,16,9,13,3],
  [6,4,16,9,13,7],
  [6,4,16,9,17,13],
  [6,4,16,9,17,17],
  [6,4,16,14,7,13],
  [6,4,16,14,7,18],
  [1,10,7,18,2,18],
  [1,11,10,8,0,9],
  [1,11,10,8,0,14],
  [1,11,10,8,0,17],
  [1,11,10,8,0,18],
  [1,11,11,10,10,15],
  [1,11,11,11,13,5],
  [12,0,4,0,7,5],
  [12,0,4,0,7,14],
  [12,0,4,0,16,5],
  [12,0,4,0,16,14],
  [12,0,13,0,7,5],
  [12,0,13,0,7,14],
  [12,0,13,0,16,5],
  [12,0,13,0,16,14],
  [12,0,13,9,16,5],
  [12,0,13,9,16,14],
  [12,9,13,0,7,5]
]

theorem low_fourth_chunk03_graph_dead :
    ∀ p : List Nat, p ∈ lowFourthChunk03Rows → SixAncestorDead p := by
  intro p hp
  simp only [lowFourthChunk03Rows,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dead096
  · exact dead097
  · exact dead098
  · exact dead099
  · exact dead100
  · exact dead101
  · exact dead102
  · exact dead103
  · exact dead104
  · exact dead105
  · exact dead106
  · exact dead107
  · exact dead108
  · exact dead109
  · exact dead110
  · exact dead111
  · exact dead112
  · exact dead113
  · exact dead114
  · exact dead115
  · exact dead116
  · exact dead117
  · exact dead118
  · exact dead119
  · exact dead120
  · exact dead121
  · exact dead122
  · exact dead123
  · exact dead124
  · exact dead125
  · exact dead126
  · exact dead127

#print axioms dead096
#print axioms dead097
#print axioms dead098
#print axioms dead099
#print axioms dead100
#print axioms dead101
#print axioms dead102
#print axioms dead103
#print axioms dead104
#print axioms dead105
#print axioms dead106
#print axioms dead107
#print axioms dead108
#print axioms dead109
#print axioms dead110
#print axioms dead111
#print axioms dead112
#print axioms dead113
#print axioms dead114
#print axioms dead115
#print axioms dead116
#print axioms dead117
#print axioms dead118
#print axioms dead119
#print axioms dead120
#print axioms dead121
#print axioms dead122
#print axioms dead123
#print axioms dead124
#print axioms dead125
#print axioms dead126
#print axioms dead127
#print axioms low_fourth_chunk03_graph_dead

end Actual196SourceNineE8LowFourthCertificate
