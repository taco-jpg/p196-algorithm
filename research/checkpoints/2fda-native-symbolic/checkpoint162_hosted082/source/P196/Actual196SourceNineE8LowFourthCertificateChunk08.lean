import P196.Actual196SourceNineE8HighFourthCertificate
import P196.Actual196SourceNineE8LowFourthCertificateChunk06
import P196.Actual196SourceNineE8LowFourthCertificateChunk07

/-!
Source-only partition of the original low-fourth certificate.
This chunk retains original rows dead256 through dead287.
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

theorem dead256 : SixAncestorDead [6,6,3,14,18,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,6,3,14,18,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead257 : SixAncestorDead [6,1,9,15,0,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,1,9,15,0,2] = [[3,0,9,17,9,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead217

theorem dead258 : SixAncestorDead [6,1,14,14,10,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,1,14,14,10,2] = [[3,0,17,6,15,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead218

theorem dead259 : SixAncestorDead [6,1,9,15,0,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,1,9,15,0,7] = [[3,0,9,17,9,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead219

theorem dead260 : SixAncestorDead [6,1,14,14,10,6] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,1,14,14,10,6] = [[3,0,17,6,15,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead220

theorem dead261 : SixAncestorDead [6,1,9,15,4,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,1,9,15,4,12] = [[3,0,9,17,11,15],[3,0,14,17,1,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead221
    · exact dead222

theorem dead262 : SixAncestorDead [6,1,14,14,14,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,1,14,14,14,12] = [[3,0,17,6,17,5]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead223

theorem dead263 : SixAncestorDead [6,1,9,15,4,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,1,9,15,4,17] = [[3,0,9,17,11,18],[3,0,14,17,1,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead224
    · exact dead225

theorem dead264 : SixAncestorDead [6,1,14,14,14,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,1,14,14,14,16] = [[3,0,17,6,17,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead226

theorem dead265 : SixAncestorDead [6,1,9,15,1,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,1,9,15,1,4] = [[3,0,9,17,10,1],[3,0,14,17,0,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead227
    · exact dead228

theorem dead266 : SixAncestorDead [6,1,14,14,11,3] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,1,14,14,11,3] = [[3,0,17,6,15,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead229

theorem dead267 : SixAncestorDead [6,1,9,15,1,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,1,9,15,1,8] = [[3,0,9,17,10,3],[3,0,14,17,0,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead230
    · exact dead231

theorem dead268 : SixAncestorDead [6,1,14,14,11,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,1,14,14,11,8] = [[3,0,17,6,15,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead232

theorem dead269 : SixAncestorDead [6,1,9,15,5,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,1,9,15,5,14] = [[3,0,9,17,12,6],[3,0,14,17,2,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead233
    · exact dead234

theorem dead270 : SixAncestorDead [6,1,14,14,15,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,1,14,14,15,13] = [[3,0,17,6,17,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead235

theorem dead271 : SixAncestorDead [6,1,9,15,5,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,1,9,15,5,18] = [[3,0,9,17,12,8],[3,0,14,17,2,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead236
    · exact dead237

theorem dead272 : SixAncestorDead [6,1,14,14,15,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,1,14,14,15,18] = [[3,0,17,6,17,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead238

theorem dead273 : SixAncestorDead [6,1,14,14,11,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,1,14,14,11,4] = [[3,0,17,6,15,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead229

theorem dead274 : SixAncestorDead [6,1,14,14,11,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,1,14,14,11,9] = [[3,0,17,6,15,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead239

theorem dead275 : SixAncestorDead [1,13,4,17,10,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,13,4,17,10,5] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead276 : SixAncestorDead [1,13,4,17,11,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,13,4,17,11,10] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead277 : SixAncestorDead [12,3,7,8,10,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,3,7,8,10,9] = [[6,1,13,13,14,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead240

theorem dead278 : SixAncestorDead [12,3,7,17,10,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,3,7,17,10,9] = [[6,1,13,18,4,9],[6,1,13,18,4,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead241
    · exact dead242

theorem dead279 : SixAncestorDead [12,3,16,8,10,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,3,16,8,10,9] = [[6,1,18,3,15,4],[6,1,18,3,15,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead243
    · exact dead244

theorem dead280 : SixAncestorDead [12,3,16,17,10,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,3,16,17,10,9] = [[6,1,18,8,5,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead245

theorem dead281 : SixAncestorDead [12,12,7,8,10,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,12,7,8,10,9] = [[6,6,3,14,4,9],[6,6,3,14,4,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead246
    · exact dead247

theorem dead282 : SixAncestorDead [12,12,7,17,10,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,12,7,17,10,9] = [[6,6,3,18,14,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead248

theorem dead283 : SixAncestorDead [12,12,16,8,10,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,12,16,8,10,9] = [[6,6,8,4,5,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead249

theorem dead284 : SixAncestorDead [12,12,16,17,10,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,12,16,17,10,9] = [[6,6,8,8,15,4],[6,6,8,8,15,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead250
    · exact dead251

theorem dead285 : SixAncestorDead [1,13,4,17,11,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,13,4,17,11,7] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead286 : SixAncestorDead [1,13,4,17,11,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,13,4,17,11,8] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead287 : SixAncestorDead [1,13,4,18,13,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,13,4,18,13,17] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

def lowFourthChunk08Rows : List (List Nat) := [
  [6,6,3,14,18,18],
  [6,1,9,15,0,2],
  [6,1,14,14,10,2],
  [6,1,9,15,0,7],
  [6,1,14,14,10,6],
  [6,1,9,15,4,12],
  [6,1,14,14,14,12],
  [6,1,9,15,4,17],
  [6,1,14,14,14,16],
  [6,1,9,15,1,4],
  [6,1,14,14,11,3],
  [6,1,9,15,1,8],
  [6,1,14,14,11,8],
  [6,1,9,15,5,14],
  [6,1,14,14,15,13],
  [6,1,9,15,5,18],
  [6,1,14,14,15,18],
  [6,1,14,14,11,4],
  [6,1,14,14,11,9],
  [1,13,4,17,10,5],
  [1,13,4,17,11,10],
  [12,3,7,8,10,9],
  [12,3,7,17,10,9],
  [12,3,16,8,10,9],
  [12,3,16,17,10,9],
  [12,12,7,8,10,9],
  [12,12,7,17,10,9],
  [12,12,16,8,10,9],
  [12,12,16,17,10,9],
  [1,13,4,17,11,7],
  [1,13,4,17,11,8],
  [1,13,4,18,13,17]
]

theorem low_fourth_chunk08_graph_dead :
    ∀ p : List Nat, p ∈ lowFourthChunk08Rows → SixAncestorDead p := by
  intro p hp
  simp only [lowFourthChunk08Rows,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dead256
  · exact dead257
  · exact dead258
  · exact dead259
  · exact dead260
  · exact dead261
  · exact dead262
  · exact dead263
  · exact dead264
  · exact dead265
  · exact dead266
  · exact dead267
  · exact dead268
  · exact dead269
  · exact dead270
  · exact dead271
  · exact dead272
  · exact dead273
  · exact dead274
  · exact dead275
  · exact dead276
  · exact dead277
  · exact dead278
  · exact dead279
  · exact dead280
  · exact dead281
  · exact dead282
  · exact dead283
  · exact dead284
  · exact dead285
  · exact dead286
  · exact dead287

#print axioms dead256
#print axioms dead257
#print axioms dead258
#print axioms dead259
#print axioms dead260
#print axioms dead261
#print axioms dead262
#print axioms dead263
#print axioms dead264
#print axioms dead265
#print axioms dead266
#print axioms dead267
#print axioms dead268
#print axioms dead269
#print axioms dead270
#print axioms dead271
#print axioms dead272
#print axioms dead273
#print axioms dead274
#print axioms dead275
#print axioms dead276
#print axioms dead277
#print axioms dead278
#print axioms dead279
#print axioms dead280
#print axioms dead281
#print axioms dead282
#print axioms dead283
#print axioms dead284
#print axioms dead285
#print axioms dead286
#print axioms dead287
#print axioms low_fourth_chunk08_graph_dead

end Actual196SourceNineE8LowFourthCertificate
