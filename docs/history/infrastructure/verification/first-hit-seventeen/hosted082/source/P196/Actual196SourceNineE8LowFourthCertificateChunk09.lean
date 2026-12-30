import P196.Actual196SourceNineE8HighFourthCertificate
import P196.Actual196SourceNineE8LowFourthCertificateChunk07
import P196.Actual196SourceNineE8LowFourthCertificateChunk08

/-!
Source-only partition of the original low-fourth certificate.
This chunk retains original rows dead288 through dead319.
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

private theorem dead288 : SixAncestorDead [12,3,7,9,18,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,3,7,9,18,7] = [[6,1,13,14,8,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead252

private theorem dead289 : SixAncestorDead [12,3,7,9,18,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,3,7,9,18,16] = [[6,1,13,14,8,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead253

private theorem dead290 : SixAncestorDead [12,12,7,9,18,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,12,7,9,18,7] = [[6,6,3,14,18,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead254

private theorem dead291 : SixAncestorDead [12,12,7,9,18,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,12,7,9,18,16] = [[6,6,3,14,18,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead255

theorem dead292 : SixAncestorDead [1,13,4,18,13,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,13,4,18,13,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead293 : SixAncestorDead [12,3,7,9,18,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,3,7,9,18,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead294 : SixAncestorDead [12,12,7,9,18,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,12,7,9,18,18] = [[6,6,3,14,18,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead256

theorem dead295 : SixAncestorDead [1,13,6,0,1,3] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,13,6,0,1,3] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead296 : SixAncestorDead [12,3,9,10,1,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,3,9,10,1,5] = [[6,1,9,15,0,2],[6,1,14,14,10,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead257
    · exact dead258

theorem dead297 : SixAncestorDead [12,3,9,10,1,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,3,9,10,1,14] = [[6,1,9,15,0,7],[6,1,14,14,10,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead259
    · exact dead260

theorem dead298 : SixAncestorDead [12,3,9,10,10,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,3,9,10,10,5] = [[6,1,9,15,4,12],[6,1,14,14,14,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead261
    · exact dead262

theorem dead299 : SixAncestorDead [12,3,9,10,10,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,3,9,10,10,14] = [[6,1,9,15,4,17],[6,1,14,14,14,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead263
    · exact dead264

theorem dead300 : SixAncestorDead [1,13,6,0,2,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,13,6,0,2,5] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead301 : SixAncestorDead [12,3,9,10,3,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,3,9,10,3,8] = [[6,1,9,15,1,4],[6,1,14,14,11,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead265
    · exact dead266

theorem dead302 : SixAncestorDead [12,3,9,10,3,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,3,9,10,3,17] = [[6,1,9,15,1,8],[6,1,14,14,11,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead267
    · exact dead268

theorem dead303 : SixAncestorDead [12,3,9,10,12,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,3,9,10,12,8] = [[6,1,9,15,5,14],[6,1,14,14,15,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead269
    · exact dead270

theorem dead304 : SixAncestorDead [12,3,9,10,12,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,3,9,10,12,17] = [[6,1,9,15,5,18],[6,1,14,14,15,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead271
    · exact dead272

theorem dead305 : SixAncestorDead [1,13,6,0,2,6] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,13,6,0,2,6] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead306 : SixAncestorDead [12,3,9,10,3,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,3,9,10,3,9] = [[6,1,9,15,1,4],[6,1,14,14,11,4],[6,1,14,14,11,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact dead265
    · exact dead273
    · exact dead274

theorem dead307 : SixAncestorDead [1,14,7,7,8,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,14,7,7,8,5] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead308 : SixAncestorDead [1,14,7,7,9,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,14,7,7,9,7] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead309 : SixAncestorDead [1,14,7,7,9,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,14,7,7,9,8] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead310 : SixAncestorDead [1,14,7,8,11,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,14,7,8,11,17] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead311 : SixAncestorDead [1,14,7,8,11,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,14,7,8,11,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead312 : SixAncestorDead [1,14,8,11,1,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,14,8,11,1,15] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead313 : SixAncestorDead [1,14,8,11,1,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,14,8,11,1,16] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead314 : SixAncestorDead [3,6,10,15,1,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,10,15,1,11] = [[1,13,4,17,10,5]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead275

theorem dead315 : SixAncestorDead [3,6,10,15,4,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,10,15,4,1] = [[1,13,4,17,11,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead276

theorem dead316 : SixAncestorDead [3,6,10,15,9,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,10,15,9,0] = [[12,3,7,8,10,9],[12,3,7,17,10,9],[12,3,16,8,10,9],[12,3,16,17,10,9],[12,12,7,8,10,9],[12,12,7,17,10,9],[12,12,16,8,10,9],[12,12,16,17,10,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact dead277
    · exact dead278
    · exact dead279
    · exact dead280
    · exact dead281
    · exact dead282
    · exact dead283
    · exact dead284

theorem dead317 : SixAncestorDead [3,6,10,15,3,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,10,15,3,16] = [[1,13,4,17,11,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead285

theorem dead318 : SixAncestorDead [3,6,10,15,3,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,10,15,3,18] = [[1,13,4,17,11,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead286

theorem dead319 : SixAncestorDead [3,6,10,17,8,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,10,17,8,16] = [[1,13,4,18,13,17],[12,3,7,9,18,7],[12,3,7,9,18,16],[12,12,7,9,18,7],[12,12,7,9,18,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact dead287
    · exact dead288
    · exact dead289
    · exact dead290
    · exact dead291

def lowFourthChunk09Rows : List (List Nat) := [
  [12,3,7,9,18,7],
  [12,3,7,9,18,16],
  [12,12,7,9,18,7],
  [12,12,7,9,18,16],
  [1,13,4,18,13,18],
  [12,3,7,9,18,18],
  [12,12,7,9,18,18],
  [1,13,6,0,1,3],
  [12,3,9,10,1,5],
  [12,3,9,10,1,14],
  [12,3,9,10,10,5],
  [12,3,9,10,10,14],
  [1,13,6,0,2,5],
  [12,3,9,10,3,8],
  [12,3,9,10,3,17],
  [12,3,9,10,12,8],
  [12,3,9,10,12,17],
  [1,13,6,0,2,6],
  [12,3,9,10,3,9],
  [1,14,7,7,8,5],
  [1,14,7,7,9,7],
  [1,14,7,7,9,8],
  [1,14,7,8,11,17],
  [1,14,7,8,11,18],
  [1,14,8,11,1,15],
  [1,14,8,11,1,16],
  [3,6,10,15,1,11],
  [3,6,10,15,4,1],
  [3,6,10,15,9,0],
  [3,6,10,15,3,16],
  [3,6,10,15,3,18],
  [3,6,10,17,8,16]
]

theorem low_fourth_chunk09_graph_dead :
    ∀ p : List Nat, p ∈ lowFourthChunk09Rows → SixAncestorDead p := by
  intro p hp
  simp only [lowFourthChunk09Rows,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dead288
  · exact dead289
  · exact dead290
  · exact dead291
  · exact dead292
  · exact dead293
  · exact dead294
  · exact dead295
  · exact dead296
  · exact dead297
  · exact dead298
  · exact dead299
  · exact dead300
  · exact dead301
  · exact dead302
  · exact dead303
  · exact dead304
  · exact dead305
  · exact dead306
  · exact dead307
  · exact dead308
  · exact dead309
  · exact dead310
  · exact dead311
  · exact dead312
  · exact dead313
  · exact dead314
  · exact dead315
  · exact dead316
  · exact dead317
  · exact dead318
  · exact dead319

#print axioms dead292
#print axioms dead293
#print axioms dead294
#print axioms dead295
#print axioms dead296
#print axioms dead297
#print axioms dead298
#print axioms dead299
#print axioms dead300
#print axioms dead301
#print axioms dead302
#print axioms dead303
#print axioms dead304
#print axioms dead305
#print axioms dead306
#print axioms dead307
#print axioms dead308
#print axioms dead309
#print axioms dead310
#print axioms dead311
#print axioms dead312
#print axioms dead313
#print axioms dead314
#print axioms dead315
#print axioms dead316
#print axioms dead317
#print axioms dead318
#print axioms dead319
#print axioms low_fourth_chunk09_graph_dead

end Actual196SourceNineE8LowFourthCertificate
