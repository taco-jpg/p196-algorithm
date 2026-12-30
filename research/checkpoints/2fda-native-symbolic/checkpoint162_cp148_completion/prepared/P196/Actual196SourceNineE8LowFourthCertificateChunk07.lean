import P196.Actual196SourceNineE8HighFourthCertificate
import P196.Actual196SourceNineE8LowFourthCertificateChunk05
import P196.Actual196SourceNineE8LowFourthCertificateChunk06

/-!
Source-only partition of the original low-fourth certificate.
This chunk retains original rows dead224 through dead255.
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

theorem dead224 : SixAncestorDead [3,0,9,17,11,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,9,17,11,18] = [[1,10,4,8,15,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead184

theorem dead225 : SixAncestorDead [3,0,14,17,1,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,14,17,1,18] = [[1,10,6,18,10,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead185

theorem dead226 : SixAncestorDead [3,0,17,6,17,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,17,6,17,7] = [[1,10,8,3,8,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead186

theorem dead227 : SixAncestorDead [3,0,9,17,10,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,9,17,10,1] = [[1,10,4,8,15,0],[1,10,9,8,5,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead187
    · exact dead188

theorem dead228 : SixAncestorDead [3,0,14,17,0,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,14,17,0,2] = [[1,10,6,18,9,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead189

theorem dead229 : SixAncestorDead [3,0,17,6,15,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,17,6,15,11] = [[1,10,8,3,7,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead190

theorem dead230 : SixAncestorDead [3,0,9,17,10,3] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,9,17,10,3] = [[1,10,4,8,15,1],[1,10,9,8,5,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead191
    · exact dead192

theorem dead231 : SixAncestorDead [3,0,14,17,0,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,14,17,0,4] = [[1,10,6,18,9,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead193

theorem dead232 : SixAncestorDead [3,0,17,6,15,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,17,6,15,13] = [[1,10,8,3,7,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead194

theorem dead233 : SixAncestorDead [3,0,9,17,12,6] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,9,17,12,6] = [[1,10,4,8,16,2],[1,10,9,8,6,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead195
    · exact dead196

theorem dead234 : SixAncestorDead [3,0,14,17,2,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,14,17,2,7] = [[1,10,6,18,10,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead197

theorem dead235 : SixAncestorDead [3,0,17,6,17,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,17,6,17,16] = [[1,10,8,3,8,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead198

theorem dead236 : SixAncestorDead [3,0,9,17,12,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,9,17,12,8] = [[1,10,4,8,16,3],[1,10,9,8,6,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead199
    · exact dead200

theorem dead237 : SixAncestorDead [3,0,14,17,2,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,14,17,2,9] = [[1,10,6,18,10,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead201

theorem dead238 : SixAncestorDead [3,0,17,6,17,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,17,6,17,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead239 : SixAncestorDead [3,0,17,6,15,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,17,6,15,14] = [[1,10,8,3,7,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead202

theorem dead240 : SixAncestorDead [6,1,13,13,14,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,1,13,13,14,14] = [[3,0,16,16,6,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead203

theorem dead241 : SixAncestorDead [6,1,13,18,4,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,1,13,18,4,9] = [[3,0,16,18,11,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead204

theorem dead242 : SixAncestorDead [6,1,13,18,4,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,1,13,18,4,14] = [[3,0,16,18,11,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead205

theorem dead243 : SixAncestorDead [6,1,18,3,15,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,1,18,3,15,4] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead244 : SixAncestorDead [6,1,18,3,15,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,1,18,3,15,9] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead245 : SixAncestorDead [6,1,18,8,5,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,1,18,8,5,4] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead246 : SixAncestorDead [6,6,3,14,4,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,6,3,14,4,9] = [[3,3,1,17,1,9],[3,3,1,17,1,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead206
    · exact dead207

theorem dead247 : SixAncestorDead [6,6,3,14,4,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,6,3,14,4,14] = [[3,3,1,17,1,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead208

theorem dead248 : SixAncestorDead [6,6,3,18,14,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,6,3,18,14,14] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead249 : SixAncestorDead [6,6,8,4,5,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,6,8,4,5,4] = [[3,3,4,2,2,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead209

theorem dead250 : SixAncestorDead [6,6,8,8,15,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,6,8,8,15,4] = [[3,3,4,4,7,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead210

theorem dead251 : SixAncestorDead [6,6,8,8,15,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,6,8,8,15,9] = [[3,3,4,4,7,9],[3,3,4,4,7,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead211
    · exact dead212

theorem dead252 : SixAncestorDead [6,1,13,14,8,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,1,13,14,8,13] = [[3,0,16,16,13,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead213

theorem dead253 : SixAncestorDead [6,1,13,14,8,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,1,13,14,8,18] = [[3,0,16,16,13,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead214

theorem dead254 : SixAncestorDead [6,6,3,14,18,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,6,3,14,18,13] = [[3,3,1,17,8,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead215

theorem dead255 : SixAncestorDead [6,6,3,14,18,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,6,3,14,18,17] = [[3,3,1,17,8,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead216

def lowFourthChunk07Rows : List (List Nat) := [
  [3,0,9,17,11,18],
  [3,0,14,17,1,18],
  [3,0,17,6,17,7],
  [3,0,9,17,10,1],
  [3,0,14,17,0,2],
  [3,0,17,6,15,11],
  [3,0,9,17,10,3],
  [3,0,14,17,0,4],
  [3,0,17,6,15,13],
  [3,0,9,17,12,6],
  [3,0,14,17,2,7],
  [3,0,17,6,17,16],
  [3,0,9,17,12,8],
  [3,0,14,17,2,9],
  [3,0,17,6,17,18],
  [3,0,17,6,15,14],
  [6,1,13,13,14,14],
  [6,1,13,18,4,9],
  [6,1,13,18,4,14],
  [6,1,18,3,15,4],
  [6,1,18,3,15,9],
  [6,1,18,8,5,4],
  [6,6,3,14,4,9],
  [6,6,3,14,4,14],
  [6,6,3,18,14,14],
  [6,6,8,4,5,4],
  [6,6,8,8,15,4],
  [6,6,8,8,15,9],
  [6,1,13,14,8,13],
  [6,1,13,14,8,18],
  [6,6,3,14,18,13],
  [6,6,3,14,18,17]
]

theorem low_fourth_chunk07_graph_dead :
    ∀ p : List Nat, p ∈ lowFourthChunk07Rows → SixAncestorDead p := by
  intro p hp
  simp only [lowFourthChunk07Rows,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dead224
  · exact dead225
  · exact dead226
  · exact dead227
  · exact dead228
  · exact dead229
  · exact dead230
  · exact dead231
  · exact dead232
  · exact dead233
  · exact dead234
  · exact dead235
  · exact dead236
  · exact dead237
  · exact dead238
  · exact dead239
  · exact dead240
  · exact dead241
  · exact dead242
  · exact dead243
  · exact dead244
  · exact dead245
  · exact dead246
  · exact dead247
  · exact dead248
  · exact dead249
  · exact dead250
  · exact dead251
  · exact dead252
  · exact dead253
  · exact dead254
  · exact dead255

#print axioms dead224
#print axioms dead225
#print axioms dead226
#print axioms dead227
#print axioms dead228
#print axioms dead229
#print axioms dead230
#print axioms dead231
#print axioms dead232
#print axioms dead233
#print axioms dead234
#print axioms dead235
#print axioms dead236
#print axioms dead237
#print axioms dead238
#print axioms dead239
#print axioms dead240
#print axioms dead241
#print axioms dead242
#print axioms dead243
#print axioms dead244
#print axioms dead245
#print axioms dead246
#print axioms dead247
#print axioms dead248
#print axioms dead249
#print axioms dead250
#print axioms dead251
#print axioms dead252
#print axioms dead253
#print axioms dead254
#print axioms dead255
#print axioms low_fourth_chunk07_graph_dead

end Actual196SourceNineE8LowFourthCertificate
