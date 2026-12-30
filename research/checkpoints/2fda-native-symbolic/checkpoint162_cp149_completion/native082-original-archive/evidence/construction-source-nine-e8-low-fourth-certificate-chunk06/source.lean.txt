import P196.Actual196SourceNineE8HighFourthCertificate
import P196.Actual196SourceNineE8LowFourthCertificateChunk03
import P196.Actual196SourceNineE8LowFourthCertificateChunk04
import P196.Actual196SourceNineE8LowFourthCertificateChunk05

/-!
Source-only partition of the original low-fourth certificate.
This chunk retains original rows dead192 through dead223.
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

theorem dead192 : SixAncestorDead [1,10,9,8,5,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,9,8,5,1] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead193 : SixAncestorDead [1,10,6,18,9,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,6,18,9,11] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead194 : SixAncestorDead [1,10,8,3,7,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,8,3,7,16] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead195 : SixAncestorDead [1,10,4,8,16,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,4,8,16,2] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead196 : SixAncestorDead [1,10,9,8,6,3] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,9,8,6,3] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead197 : SixAncestorDead [1,10,6,18,10,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,6,18,10,13] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead198 : SixAncestorDead [1,10,8,3,8,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,8,3,8,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead199 : SixAncestorDead [1,10,4,8,16,3] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,4,8,16,3] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead200 : SixAncestorDead [1,10,9,8,6,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,9,8,6,4] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead201 : SixAncestorDead [1,10,6,18,10,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,6,18,10,14] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead202 : SixAncestorDead [1,10,8,3,7,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,8,3,7,17] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead203 : SixAncestorDead [3,0,16,16,6,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,16,16,6,17] = [[1,10,7,18,2,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead110

theorem dead204 : SixAncestorDead [3,0,16,18,11,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,16,18,11,14] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead205 : SixAncestorDead [3,0,16,18,11,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,16,18,11,16] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead206 : SixAncestorDead [3,3,1,17,1,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,3,1,17,1,9] = [[1,11,10,8,0,9],[1,11,10,8,0,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead111
    · exact dead112

theorem dead207 : SixAncestorDead [3,3,1,17,1,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,3,1,17,1,14] = [[1,11,10,8,0,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead113

theorem dead208 : SixAncestorDead [3,3,1,17,1,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,3,1,17,1,17] = [[1,11,10,8,0,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead114

theorem dead209 : SixAncestorDead [3,3,4,2,2,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,3,4,2,2,12] = [[1,11,11,10,10,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead115

theorem dead210 : SixAncestorDead [3,3,4,4,7,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,3,4,4,7,12] = [[1,11,11,11,13,5],[12,0,4,0,7,5],[12,0,4,0,7,14],[12,0,4,0,16,5],[12,0,4,0,16,14],[12,0,13,0,7,5],[12,0,13,0,7,14],[12,0,13,0,16,5],[12,0,13,0,16,14],[12,0,13,9,16,5],[12,0,13,9,16,14],[12,9,13,0,7,5],[12,9,13,0,7,14],[12,9,13,0,16,5],[12,9,13,0,16,14],[12,9,13,9,16,5],[12,9,13,9,16,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · exact dead128
    · exact dead129
    · exact dead130
    · exact dead131
    · exact dead132

theorem dead211 : SixAncestorDead [3,3,4,4,7,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,3,4,4,7,9] = [[1,11,11,11,13,4],[1,11,11,11,13,9],[12,0,4,0,7,2],[12,0,4,0,7,11],[12,0,4,0,16,2],[12,0,4,0,16,11],[12,0,13,0,7,2],[12,0,13,0,7,11],[12,0,13,0,16,2],[12,0,13,0,16,11],[12,0,13,9,16,2],[12,0,13,9,16,11],[12,9,13,0,7,2],[12,9,13,0,7,11],[12,9,13,0,16,2],[12,9,13,0,16,11],[12,9,13,9,16,2],[12,9,13,9,16,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

theorem dead212 : SixAncestorDead [3,3,4,4,7,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,3,4,4,7,14] = [[1,11,11,11,13,6],[12,0,4,0,7,7],[12,0,4,0,7,16],[12,0,4,0,16,7],[12,0,4,0,16,16],[12,0,13,0,7,7],[12,0,13,0,7,16],[12,0,13,0,16,7],[12,0,13,0,16,16],[12,0,13,9,16,7],[12,0,13,9,16,16],[12,9,13,0,7,7],[12,9,13,0,7,16],[12,9,13,0,16,7],[12,9,13,0,16,16],[12,9,13,9,16,7],[12,9,13,9,16,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact dead151
    · exact dead152
    · exact dead153
    · exact dead154
    · exact dead155
    · exact dead156
    · exact dead157
    · exact dead158
    · exact dead159
    · exact dead160
    · exact dead161
    · exact dead162
    · exact dead163
    · exact dead164
    · exact dead165
    · exact dead166
    · exact dead167

theorem dead213 : SixAncestorDead [3,0,16,16,13,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,16,16,13,16] = [[1,10,7,18,6,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead168

theorem dead214 : SixAncestorDead [3,0,16,16,13,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,16,16,13,18] = [[1,10,7,18,6,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead169

theorem dead215 : SixAncestorDead [3,3,1,17,8,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,3,1,17,8,16] = [[1,11,10,8,4,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead170

theorem dead216 : SixAncestorDead [3,3,1,17,8,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,3,1,17,8,18] = [[1,11,10,8,4,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead171

theorem dead217 : SixAncestorDead [3,0,9,17,9,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,9,17,9,10] = [[1,10,4,8,9,15],[1,10,4,8,14,14],[1,10,9,8,4,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact dead172
    · exact dead173
    · exact dead174

theorem dead218 : SixAncestorDead [3,0,17,6,15,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,17,6,15,0] = [[1,10,8,3,7,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead175

theorem dead219 : SixAncestorDead [3,0,9,17,9,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,9,17,9,13] = [[1,10,4,8,9,16],[1,10,4,8,14,16],[1,10,9,8,4,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact dead176
    · exact dead177
    · exact dead178

theorem dead220 : SixAncestorDead [3,0,17,6,15,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,17,6,15,2] = [[1,10,8,3,7,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead179

theorem dead221 : SixAncestorDead [3,0,9,17,11,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,9,17,11,15] = [[1,10,4,8,15,17],[1,10,9,8,5,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead180
    · exact dead181

theorem dead222 : SixAncestorDead [3,0,14,17,1,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,14,17,1,16] = [[1,10,6,18,10,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead182

theorem dead223 : SixAncestorDead [3,0,17,6,17,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,17,6,17,5] = [[1,10,8,3,8,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead183

def lowFourthChunk06Rows : List (List Nat) := [
  [1,10,9,8,5,1],
  [1,10,6,18,9,11],
  [1,10,8,3,7,16],
  [1,10,4,8,16,2],
  [1,10,9,8,6,3],
  [1,10,6,18,10,13],
  [1,10,8,3,8,18],
  [1,10,4,8,16,3],
  [1,10,9,8,6,4],
  [1,10,6,18,10,14],
  [1,10,8,3,7,17],
  [3,0,16,16,6,17],
  [3,0,16,18,11,14],
  [3,0,16,18,11,16],
  [3,3,1,17,1,9],
  [3,3,1,17,1,14],
  [3,3,1,17,1,17],
  [3,3,4,2,2,12],
  [3,3,4,4,7,12],
  [3,3,4,4,7,9],
  [3,3,4,4,7,14],
  [3,0,16,16,13,16],
  [3,0,16,16,13,18],
  [3,3,1,17,8,16],
  [3,3,1,17,8,18],
  [3,0,9,17,9,10],
  [3,0,17,6,15,0],
  [3,0,9,17,9,13],
  [3,0,17,6,15,2],
  [3,0,9,17,11,15],
  [3,0,14,17,1,16],
  [3,0,17,6,17,5]
]

theorem low_fourth_chunk06_graph_dead :
    ∀ p : List Nat, p ∈ lowFourthChunk06Rows → SixAncestorDead p := by
  intro p hp
  simp only [lowFourthChunk06Rows,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dead192
  · exact dead193
  · exact dead194
  · exact dead195
  · exact dead196
  · exact dead197
  · exact dead198
  · exact dead199
  · exact dead200
  · exact dead201
  · exact dead202
  · exact dead203
  · exact dead204
  · exact dead205
  · exact dead206
  · exact dead207
  · exact dead208
  · exact dead209
  · exact dead210
  · exact dead211
  · exact dead212
  · exact dead213
  · exact dead214
  · exact dead215
  · exact dead216
  · exact dead217
  · exact dead218
  · exact dead219
  · exact dead220
  · exact dead221
  · exact dead222
  · exact dead223

#print axioms dead192
#print axioms dead193
#print axioms dead194
#print axioms dead195
#print axioms dead196
#print axioms dead197
#print axioms dead198
#print axioms dead199
#print axioms dead200
#print axioms dead201
#print axioms dead202
#print axioms dead203
#print axioms dead204
#print axioms dead205
#print axioms dead206
#print axioms dead207
#print axioms dead208
#print axioms dead209
#print axioms dead210
#print axioms dead211
#print axioms dead212
#print axioms dead213
#print axioms dead214
#print axioms dead215
#print axioms dead216
#print axioms dead217
#print axioms dead218
#print axioms dead219
#print axioms dead220
#print axioms dead221
#print axioms dead222
#print axioms dead223
#print axioms low_fourth_chunk06_graph_dead

end Actual196SourceNineE8LowFourthCertificate
