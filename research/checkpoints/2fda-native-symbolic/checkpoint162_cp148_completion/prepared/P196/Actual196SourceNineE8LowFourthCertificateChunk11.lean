import P196.Actual196SourceNineE8HighFourthCertificate
import P196.Actual196SourceNineE8LowFourthCertificateChunk10

/-!
Source-only partition of the original low-fourth certificate.
This chunk retains original rows dead352 through dead373.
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

private theorem dead352 : SixAncestorDead [13,6,4,2,18,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,4,2,18,5] = [[6,13,1,11,8,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead334

private theorem dead353 : SixAncestorDead [13,6,4,2,18,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,4,2,18,14] = [[6,13,1,11,8,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead335

private theorem dead354 : SixAncestorDead [13,6,4,11,18,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,4,11,18,5] = [[6,13,1,15,18,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead336

private theorem dead355 : SixAncestorDead [13,6,4,11,18,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,4,11,18,14] = [[6,13,1,15,18,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead337

private theorem dead356 : SixAncestorDead [13,6,13,2,9,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,13,2,9,5] = [[6,13,6,1,4,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead338

private theorem dead357 : SixAncestorDead [13,6,13,2,18,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,13,2,18,5] = [[6,13,6,1,9,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead339

private theorem dead358 : SixAncestorDead [13,6,13,2,18,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,13,2,18,14] = [[6,13,6,1,9,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead340

private theorem dead359 : SixAncestorDead [13,6,13,11,18,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,13,11,18,5] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead360 : SixAncestorDead [13,6,13,11,18,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,13,11,18,14] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead361 : SixAncestorDead [13,15,4,2,9,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,4,2,9,5] = [[6,17,11,10,14,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead341

private theorem dead362 : SixAncestorDead [13,15,4,2,18,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,4,2,18,5] = [[6,17,11,10,18,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead342

private theorem dead363 : SixAncestorDead [13,15,4,2,18,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,4,2,18,14] = [[6,17,11,10,18,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead343

private theorem dead364 : SixAncestorDead [13,15,4,11,18,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,4,11,18,5] = [[6,17,11,15,8,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead344

private theorem dead365 : SixAncestorDead [13,15,4,11,18,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,4,11,18,14] = [[6,17,11,15,8,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead345

private theorem dead366 : SixAncestorDead [13,15,13,2,9,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,13,2,9,5] = [[6,17,16,0,9,12],[6,17,16,0,14,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead346
    · exact dead347

private theorem dead367 : SixAncestorDead [13,15,13,2,18,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,13,2,18,5] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead368 : SixAncestorDead [13,15,13,2,18,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,13,2,18,14] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead369 : SixAncestorDead [13,15,13,11,18,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,13,11,18,5] = [[6,17,16,5,9,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead348

private theorem dead370 : SixAncestorDead [13,15,13,11,18,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,13,11,18,14] = [[6,17,16,5,9,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead349

private theorem dead371 : SixAncestorDead [4,10,10,6,11,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [4,10,10,6,11,14] = [[2,5,5,3,5,17],[13,6,4,2,9,5],[13,6,4,2,18,5],[13,6,4,2,18,14],[13,6,4,11,18,5],[13,6,4,11,18,14],[13,6,13,2,9,5],[13,6,13,2,18,5],[13,6,13,2,18,14],[13,6,13,11,18,5],[13,6,13,11,18,14],[13,15,4,2,9,5],[13,15,4,2,18,5],[13,15,4,2,18,14],[13,15,4,11,18,5],[13,15,4,11,18,14],[13,15,13,2,9,5],[13,15,13,2,18,5],[13,15,13,2,18,14],[13,15,13,11,18,5],[13,15,13,11,18,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact dead350
    · exact dead351
    · exact dead352
    · exact dead353
    · exact dead354
    · exact dead355
    · exact dead356
    · exact dead357
    · exact dead358
    · exact dead359
    · exact dead360
    · exact dead361
    · exact dead362
    · exact dead363
    · exact dead364
    · exact dead365
    · exact dead366
    · exact dead367
    · exact dead368
    · exact dead369
    · exact dead370

private theorem dead372 : SixAncestorDead [9,1,1,14,3,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [9,1,1,14,3,10] = [[4,10,10,6,11,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead371

theorem dead373 : SixAncestorDead [18,2,3,8,8,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [18,2,3,8,8,0] = [[9,1,1,14,3,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead372

def lowFourthChunk11Rows : List (List Nat) := [
  [13,6,4,2,18,5],
  [13,6,4,2,18,14],
  [13,6,4,11,18,5],
  [13,6,4,11,18,14],
  [13,6,13,2,9,5],
  [13,6,13,2,18,5],
  [13,6,13,2,18,14],
  [13,6,13,11,18,5],
  [13,6,13,11,18,14],
  [13,15,4,2,9,5],
  [13,15,4,2,18,5],
  [13,15,4,2,18,14],
  [13,15,4,11,18,5],
  [13,15,4,11,18,14],
  [13,15,13,2,9,5],
  [13,15,13,2,18,5],
  [13,15,13,2,18,14],
  [13,15,13,11,18,5],
  [13,15,13,11,18,14],
  [4,10,10,6,11,14],
  [9,1,1,14,3,10],
  [18,2,3,8,8,0]
]

theorem low_fourth_chunk11_graph_dead :
    ∀ p : List Nat, p ∈ lowFourthChunk11Rows → SixAncestorDead p := by
  intro p hp
  simp only [lowFourthChunk11Rows,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dead352
  · exact dead353
  · exact dead354
  · exact dead355
  · exact dead356
  · exact dead357
  · exact dead358
  · exact dead359
  · exact dead360
  · exact dead361
  · exact dead362
  · exact dead363
  · exact dead364
  · exact dead365
  · exact dead366
  · exact dead367
  · exact dead368
  · exact dead369
  · exact dead370
  · exact dead371
  · exact dead372
  · exact dead373

#print axioms dead373
#print axioms low_fourth_chunk11_graph_dead

end Actual196SourceNineE8LowFourthCertificate
