import P196.Actual196SourceNineE8HighFourthCertificate
import P196.Actual196SourceNineE8LowFourthCertificateChunk03

/-!
Source-only partition of the original low-fourth certificate.
This chunk retains original rows dead160 through dead191.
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

theorem dead160 : SixAncestorDead [12,0,13,9,16,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,9,16,7] = [[6,0,6,9,18,3],[6,0,6,14,17,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead100
    · exact dead101

theorem dead161 : SixAncestorDead [12,0,13,9,16,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,9,16,16] = [[6,0,6,9,18,7],[6,0,6,14,17,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead102
    · exact dead103

theorem dead162 : SixAncestorDead [12,9,13,0,7,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,0,7,7] = [[6,4,16,9,13,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead104

theorem dead163 : SixAncestorDead [12,9,13,0,7,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,0,7,16] = [[6,4,16,9,13,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead105

theorem dead164 : SixAncestorDead [12,9,13,0,16,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,0,16,7] = [[6,4,16,9,17,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead106

theorem dead165 : SixAncestorDead [12,9,13,0,16,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,0,16,16] = [[6,4,16,9,17,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead107

theorem dead166 : SixAncestorDead [12,9,13,9,16,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,9,16,7] = [[6,4,16,14,7,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead108

theorem dead167 : SixAncestorDead [12,9,13,9,16,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,9,16,16] = [[6,4,16,14,7,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead109

theorem dead168 : SixAncestorDead [1,10,7,18,6,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,7,18,6,8] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead169 : SixAncestorDead [1,10,7,18,6,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,7,18,6,9] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead170 : SixAncestorDead [1,11,10,8,4,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,11,10,8,4,8] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead171 : SixAncestorDead [1,11,10,8,4,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,11,10,8,4,9] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead172 : SixAncestorDead [1,10,4,8,9,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,4,8,9,15] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead173 : SixAncestorDead [1,10,4,8,14,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,4,8,14,14] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead174 : SixAncestorDead [1,10,9,8,4,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,9,8,4,15] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead175 : SixAncestorDead [1,10,8,3,7,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,8,3,7,10] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead176 : SixAncestorDead [1,10,4,8,9,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,4,8,9,16] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead177 : SixAncestorDead [1,10,4,8,14,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,4,8,14,16] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead178 : SixAncestorDead [1,10,9,8,4,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,9,8,4,16] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead179 : SixAncestorDead [1,10,8,3,7,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,8,3,7,11] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead180 : SixAncestorDead [1,10,4,8,15,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,4,8,15,17] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead181 : SixAncestorDead [1,10,9,8,5,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,9,8,5,17] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead182 : SixAncestorDead [1,10,6,18,10,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,6,18,10,7] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead183 : SixAncestorDead [1,10,8,3,8,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,8,3,8,12] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead184 : SixAncestorDead [1,10,4,8,15,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,4,8,15,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead185 : SixAncestorDead [1,10,6,18,10,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,6,18,10,8] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead186 : SixAncestorDead [1,10,8,3,8,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,8,3,8,13] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead187 : SixAncestorDead [1,10,4,8,15,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,4,8,15,0] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead188 : SixAncestorDead [1,10,9,8,5,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,9,8,5,0] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead189 : SixAncestorDead [1,10,6,18,9,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,6,18,9,10] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead190 : SixAncestorDead [1,10,8,3,7,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,8,3,7,15] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead191 : SixAncestorDead [1,10,4,8,15,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,4,8,15,1] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

def lowFourthChunk05Rows : List (List Nat) := [
  [12,0,13,9,16,7],
  [12,0,13,9,16,16],
  [12,9,13,0,7,7],
  [12,9,13,0,7,16],
  [12,9,13,0,16,7],
  [12,9,13,0,16,16],
  [12,9,13,9,16,7],
  [12,9,13,9,16,16],
  [1,10,7,18,6,8],
  [1,10,7,18,6,9],
  [1,11,10,8,4,8],
  [1,11,10,8,4,9],
  [1,10,4,8,9,15],
  [1,10,4,8,14,14],
  [1,10,9,8,4,15],
  [1,10,8,3,7,10],
  [1,10,4,8,9,16],
  [1,10,4,8,14,16],
  [1,10,9,8,4,16],
  [1,10,8,3,7,11],
  [1,10,4,8,15,17],
  [1,10,9,8,5,17],
  [1,10,6,18,10,7],
  [1,10,8,3,8,12],
  [1,10,4,8,15,18],
  [1,10,6,18,10,8],
  [1,10,8,3,8,13],
  [1,10,4,8,15,0],
  [1,10,9,8,5,0],
  [1,10,6,18,9,10],
  [1,10,8,3,7,15],
  [1,10,4,8,15,1]
]

theorem low_fourth_chunk05_graph_dead :
    ∀ p : List Nat, p ∈ lowFourthChunk05Rows → SixAncestorDead p := by
  intro p hp
  simp only [lowFourthChunk05Rows,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dead160
  · exact dead161
  · exact dead162
  · exact dead163
  · exact dead164
  · exact dead165
  · exact dead166
  · exact dead167
  · exact dead168
  · exact dead169
  · exact dead170
  · exact dead171
  · exact dead172
  · exact dead173
  · exact dead174
  · exact dead175
  · exact dead176
  · exact dead177
  · exact dead178
  · exact dead179
  · exact dead180
  · exact dead181
  · exact dead182
  · exact dead183
  · exact dead184
  · exact dead185
  · exact dead186
  · exact dead187
  · exact dead188
  · exact dead189
  · exact dead190
  · exact dead191

#print axioms dead160
#print axioms dead161
#print axioms dead162
#print axioms dead163
#print axioms dead164
#print axioms dead165
#print axioms dead166
#print axioms dead167
#print axioms dead168
#print axioms dead169
#print axioms dead170
#print axioms dead171
#print axioms dead172
#print axioms dead173
#print axioms dead174
#print axioms dead175
#print axioms dead176
#print axioms dead177
#print axioms dead178
#print axioms dead179
#print axioms dead180
#print axioms dead181
#print axioms dead182
#print axioms dead183
#print axioms dead184
#print axioms dead185
#print axioms dead186
#print axioms dead187
#print axioms dead188
#print axioms dead189
#print axioms dead190
#print axioms dead191
#print axioms low_fourth_chunk05_graph_dead

end Actual196SourceNineE8LowFourthCertificate
