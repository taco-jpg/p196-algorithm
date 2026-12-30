import P196.Actual196SourceNineE8HighFourthCertificate
import P196.Actual196SourceNineE8LowFourthCertificateChunk02
import P196.Actual196SourceNineE8LowFourthCertificateChunk03

/-!
Source-only partition of the original low-fourth certificate.
This chunk retains original rows dead128 through dead159.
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

theorem dead128 : SixAncestorDead [12,9,13,0,7,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,0,7,14] = [[6,4,16,9,13,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead069

theorem dead129 : SixAncestorDead [12,9,13,0,16,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,0,16,5] = [[6,4,16,9,17,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead070

theorem dead130 : SixAncestorDead [12,9,13,0,16,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,0,16,14] = [[6,4,16,9,17,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead071

theorem dead131 : SixAncestorDead [12,9,13,9,16,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,9,16,5] = [[6,4,16,14,7,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead072

theorem dead132 : SixAncestorDead [12,9,13,9,16,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,9,16,14] = [[6,4,16,14,7,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead073

theorem dead133 : SixAncestorDead [1,11,11,11,13,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,11,11,11,13,4] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead134 : SixAncestorDead [1,11,11,11,13,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,11,11,11,13,9] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead135 : SixAncestorDead [12,0,4,0,7,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,4,0,7,2] = [[6,0,2,0,3,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead074

theorem dead136 : SixAncestorDead [12,0,4,0,7,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,4,0,7,11] = [[6,0,2,0,3,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead075

theorem dead137 : SixAncestorDead [12,0,4,0,16,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,4,0,16,2] = [[6,0,2,0,8,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead076

theorem dead138 : SixAncestorDead [12,0,4,0,16,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,4,0,16,11] = [[6,0,2,0,8,5]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead077

theorem dead139 : SixAncestorDead [12,0,13,0,7,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,0,7,2] = [[6,0,6,10,3,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead078

theorem dead140 : SixAncestorDead [12,0,13,0,7,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,0,7,11] = [[6,0,6,10,3,5]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead079

theorem dead141 : SixAncestorDead [12,0,13,0,16,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,0,16,2] = [[6,0,6,10,7,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead080

theorem dead142 : SixAncestorDead [12,0,13,0,16,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,0,16,11] = [[6,0,6,10,7,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead081

theorem dead143 : SixAncestorDead [12,0,13,9,16,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,9,16,2] = [[6,0,6,9,18,0],[6,0,6,14,17,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead082
    · exact dead083

theorem dead144 : SixAncestorDead [12,0,13,9,16,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,9,16,11] = [[6,0,6,9,18,5],[6,0,6,14,17,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead084
    · exact dead085

theorem dead145 : SixAncestorDead [12,9,13,0,7,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,0,7,2] = [[6,4,16,9,13,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead086

theorem dead146 : SixAncestorDead [12,9,13,0,7,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,0,7,11] = [[6,4,16,9,13,5]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead087

theorem dead147 : SixAncestorDead [12,9,13,0,16,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,0,16,2] = [[6,4,16,9,17,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead088

theorem dead148 : SixAncestorDead [12,9,13,0,16,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,0,16,11] = [[6,4,16,9,17,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead089

theorem dead149 : SixAncestorDead [12,9,13,9,16,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,9,16,2] = [[6,4,16,14,7,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead090

theorem dead150 : SixAncestorDead [12,9,13,9,16,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,9,16,11] = [[6,4,16,14,7,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead091

theorem dead151 : SixAncestorDead [1,11,11,11,13,6] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,11,11,11,13,6] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead152 : SixAncestorDead [12,0,4,0,7,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,4,0,7,7] = [[6,0,2,0,3,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead092

theorem dead153 : SixAncestorDead [12,0,4,0,7,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,4,0,7,16] = [[6,0,2,0,3,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead093

theorem dead154 : SixAncestorDead [12,0,4,0,16,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,4,0,16,7] = [[6,0,2,0,8,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead094

theorem dead155 : SixAncestorDead [12,0,4,0,16,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,4,0,16,16] = [[6,0,2,0,8,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead095

theorem dead156 : SixAncestorDead [12,0,13,0,7,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,0,7,7] = [[6,0,6,10,3,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead096

theorem dead157 : SixAncestorDead [12,0,13,0,7,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,0,7,16] = [[6,0,6,10,3,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead097

theorem dead158 : SixAncestorDead [12,0,13,0,16,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,0,16,7] = [[6,0,6,10,7,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead098

theorem dead159 : SixAncestorDead [12,0,13,0,16,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,0,16,16] = [[6,0,6,10,7,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead099

def lowFourthChunk04Rows : List (List Nat) := [
  [12,9,13,0,7,14],
  [12,9,13,0,16,5],
  [12,9,13,0,16,14],
  [12,9,13,9,16,5],
  [12,9,13,9,16,14],
  [1,11,11,11,13,4],
  [1,11,11,11,13,9],
  [12,0,4,0,7,2],
  [12,0,4,0,7,11],
  [12,0,4,0,16,2],
  [12,0,4,0,16,11],
  [12,0,13,0,7,2],
  [12,0,13,0,7,11],
  [12,0,13,0,16,2],
  [12,0,13,0,16,11],
  [12,0,13,9,16,2],
  [12,0,13,9,16,11],
  [12,9,13,0,7,2],
  [12,9,13,0,7,11],
  [12,9,13,0,16,2],
  [12,9,13,0,16,11],
  [12,9,13,9,16,2],
  [12,9,13,9,16,11],
  [1,11,11,11,13,6],
  [12,0,4,0,7,7],
  [12,0,4,0,7,16],
  [12,0,4,0,16,7],
  [12,0,4,0,16,16],
  [12,0,13,0,7,7],
  [12,0,13,0,7,16],
  [12,0,13,0,16,7],
  [12,0,13,0,16,16]
]

theorem low_fourth_chunk04_graph_dead :
    ∀ p : List Nat, p ∈ lowFourthChunk04Rows → SixAncestorDead p := by
  intro p hp
  simp only [lowFourthChunk04Rows,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dead128
  · exact dead129
  · exact dead130
  · exact dead131
  · exact dead132
  · exact dead133
  · exact dead134
  · exact dead135
  · exact dead136
  · exact dead137
  · exact dead138
  · exact dead139
  · exact dead140
  · exact dead141
  · exact dead142
  · exact dead143
  · exact dead144
  · exact dead145
  · exact dead146
  · exact dead147
  · exact dead148
  · exact dead149
  · exact dead150
  · exact dead151
  · exact dead152
  · exact dead153
  · exact dead154
  · exact dead155
  · exact dead156
  · exact dead157
  · exact dead158
  · exact dead159

#print axioms dead128
#print axioms dead129
#print axioms dead130
#print axioms dead131
#print axioms dead132
#print axioms dead133
#print axioms dead134
#print axioms dead135
#print axioms dead136
#print axioms dead137
#print axioms dead138
#print axioms dead139
#print axioms dead140
#print axioms dead141
#print axioms dead142
#print axioms dead143
#print axioms dead144
#print axioms dead145
#print axioms dead146
#print axioms dead147
#print axioms dead148
#print axioms dead149
#print axioms dead150
#print axioms dead151
#print axioms dead152
#print axioms dead153
#print axioms dead154
#print axioms dead155
#print axioms dead156
#print axioms dead157
#print axioms dead158
#print axioms dead159
#print axioms low_fourth_chunk04_graph_dead

end Actual196SourceNineE8LowFourthCertificate
