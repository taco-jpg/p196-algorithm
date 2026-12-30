import P196.Actual196SourceNineE8HighFourthCertificate
import P196.Actual196SourceNineE8LowFourthCertificateChunk09

/-!
Source-only partition of the original low-fourth certificate.
This chunk retains original rows dead320 through dead351.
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

private theorem dead320 : SixAncestorDead [3,6,10,17,8,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,10,17,8,18] = [[1,13,4,18,13,18],[12,3,7,9,18,18],[12,12,7,9,18,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact dead292
    · exact dead293
    · exact dead294

private theorem dead321 : SixAncestorDead [3,6,13,0,2,6] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,0,2,6] = [[1,13,6,0,1,3],[12,3,9,10,1,5],[12,3,9,10,1,14],[12,3,9,10,10,5],[12,3,9,10,10,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact dead295
    · exact dead296
    · exact dead297
    · exact dead298
    · exact dead299

private theorem dead322 : SixAncestorDead [3,6,13,0,4,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,0,4,11] = [[1,13,6,0,2,5],[12,3,9,10,3,8],[12,3,9,10,3,17],[12,3,9,10,12,8],[12,3,9,10,12,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact dead300
    · exact dead301
    · exact dead302
    · exact dead303
    · exact dead304

private theorem dead323 : SixAncestorDead [3,6,13,0,4,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,0,4,13] = [[1,13,6,0,2,6],[12,3,9,10,3,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead305
    · exact dead306

private theorem dead324 : SixAncestorDead [3,8,15,14,16,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,8,15,14,16,10] = [[1,14,7,7,8,5]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead307

private theorem dead325 : SixAncestorDead [3,8,15,14,18,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,8,15,14,18,15] = [[1,14,7,7,9,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead308

private theorem dead326 : SixAncestorDead [3,8,15,14,18,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,8,15,14,18,17] = [[1,14,7,7,9,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead309

private theorem dead327 : SixAncestorDead [3,8,15,17,3,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,8,15,17,3,16] = [[1,14,7,8,11,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead310

private theorem dead328 : SixAncestorDead [3,8,15,17,3,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,8,15,17,3,18] = [[1,14,7,8,11,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead311

private theorem dead329 : SixAncestorDead [3,8,18,2,4,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,8,18,2,4,11] = [[1,14,8,11,1,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead312

private theorem dead330 : SixAncestorDead [3,8,18,2,4,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,8,18,2,4,13] = [[1,14,8,11,1,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead313

private theorem dead331 : SixAncestorDead [1,2,12,11,2,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,2,12,11,2,8] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead332 : SixAncestorDead [6,13,1,11,4,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,1,11,4,2] = [[3,6,10,15,1,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead314

private theorem dead333 : SixAncestorDead [6,13,1,11,9,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,1,11,9,2] = [[3,6,10,15,4,1],[3,6,10,15,9,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead315
    · exact dead316

theorem dead334 : SixAncestorDead [6,13,1,11,8,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,1,11,8,12] = [[3,6,10,15,3,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead317

theorem dead335 : SixAncestorDead [6,13,1,11,8,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,1,11,8,17] = [[3,6,10,15,3,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead318

theorem dead336 : SixAncestorDead [6,13,1,15,18,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,1,15,18,12] = [[3,6,10,17,8,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead319

theorem dead337 : SixAncestorDead [6,13,1,15,18,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,1,15,18,16] = [[3,6,10,17,8,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead320

theorem dead338 : SixAncestorDead [6,13,6,1,4,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,6,1,4,12] = [[3,6,13,0,2,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead321

theorem dead339 : SixAncestorDead [6,13,6,1,9,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,6,1,9,2] = [[3,6,13,0,4,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead322

theorem dead340 : SixAncestorDead [6,13,6,1,9,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,6,1,9,7] = [[3,6,13,0,4,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead323

theorem dead341 : SixAncestorDead [6,17,11,10,14,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,11,10,14,2] = [[3,8,15,14,16,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead324

theorem dead342 : SixAncestorDead [6,17,11,10,18,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,11,10,18,12] = [[3,8,15,14,18,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead325

theorem dead343 : SixAncestorDead [6,17,11,10,18,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,11,10,18,16] = [[3,8,15,14,18,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead326

theorem dead344 : SixAncestorDead [6,17,11,15,8,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,11,15,8,12] = [[3,8,15,17,3,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead327

theorem dead345 : SixAncestorDead [6,17,11,15,8,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,11,15,8,17] = [[3,8,15,17,3,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead328

theorem dead346 : SixAncestorDead [6,17,16,0,9,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,16,0,9,12] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead347 : SixAncestorDead [6,17,16,0,14,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,16,0,14,12] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead348 : SixAncestorDead [6,17,16,5,9,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,16,5,9,2] = [[3,8,18,2,4,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead329

theorem dead349 : SixAncestorDead [6,17,16,5,9,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,16,5,9,7] = [[3,8,18,2,4,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead330

theorem dead350 : SixAncestorDead [2,5,5,3,5,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,5,5,3,5,17] = [[1,2,12,11,2,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead331

theorem dead351 : SixAncestorDead [13,6,4,2,9,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,4,2,9,5] = [[6,13,1,11,4,2],[6,13,1,11,9,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead332
    · exact dead333

def lowFourthChunk10Rows : List (List Nat) := [
  [3,6,10,17,8,18],
  [3,6,13,0,2,6],
  [3,6,13,0,4,11],
  [3,6,13,0,4,13],
  [3,8,15,14,16,10],
  [3,8,15,14,18,15],
  [3,8,15,14,18,17],
  [3,8,15,17,3,16],
  [3,8,15,17,3,18],
  [3,8,18,2,4,11],
  [3,8,18,2,4,13],
  [1,2,12,11,2,8],
  [6,13,1,11,4,2],
  [6,13,1,11,9,2],
  [6,13,1,11,8,12],
  [6,13,1,11,8,17],
  [6,13,1,15,18,12],
  [6,13,1,15,18,16],
  [6,13,6,1,4,12],
  [6,13,6,1,9,2],
  [6,13,6,1,9,7],
  [6,17,11,10,14,2],
  [6,17,11,10,18,12],
  [6,17,11,10,18,16],
  [6,17,11,15,8,12],
  [6,17,11,15,8,17],
  [6,17,16,0,9,12],
  [6,17,16,0,14,12],
  [6,17,16,5,9,2],
  [6,17,16,5,9,7],
  [2,5,5,3,5,17],
  [13,6,4,2,9,5]
]

theorem low_fourth_chunk10_graph_dead :
    ∀ p : List Nat, p ∈ lowFourthChunk10Rows → SixAncestorDead p := by
  intro p hp
  simp only [lowFourthChunk10Rows,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dead320
  · exact dead321
  · exact dead322
  · exact dead323
  · exact dead324
  · exact dead325
  · exact dead326
  · exact dead327
  · exact dead328
  · exact dead329
  · exact dead330
  · exact dead331
  · exact dead332
  · exact dead333
  · exact dead334
  · exact dead335
  · exact dead336
  · exact dead337
  · exact dead338
  · exact dead339
  · exact dead340
  · exact dead341
  · exact dead342
  · exact dead343
  · exact dead344
  · exact dead345
  · exact dead346
  · exact dead347
  · exact dead348
  · exact dead349
  · exact dead350
  · exact dead351

#print axioms dead334
#print axioms dead335
#print axioms dead336
#print axioms dead337
#print axioms dead338
#print axioms dead339
#print axioms dead340
#print axioms dead341
#print axioms dead342
#print axioms dead343
#print axioms dead344
#print axioms dead345
#print axioms dead346
#print axioms dead347
#print axioms dead348
#print axioms dead349
#print axioms dead350
#print axioms dead351
#print axioms low_fourth_chunk10_graph_dead

end Actual196SourceNineE8LowFourthCertificate
