import P196.Actual196AZeroTagTwoFourteenInterface

/-!
Two exact finite obstructions for the retained growing B history.
Gap four uses eleven coupled rows, with only the oldest head 10 fixed.
Gap five uses its six newest rows. The shared output columns are
11, then m zero columns, then two 11 columns. All eighty closed
certificates retain every possible next cell in the stated machine.
Each frontier has a separate literal definition; no large indexed
level matcher is normalized by a membership adapter.
These are conditional Next-path theorems. The actual-row lift is separate.
No compilation or performance result is claimed.
-/
namespace Actual196BSeventeenShortGapsFinite

open Actual196AZeroTagTwoFourteenClock

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

local instance certificateDecidable (rs : List Spec) (i wanted : Nat)
    (s : List Cell) (next : List (List Cell)) :
    Decidable (Certificate rs i wanted s next) := by
  unfold Certificate
  infer_instance

attribute [local irreducible] Certificate

def specFour : List Spec := [⟨1,[10]⟩,⟨0,[1,3,11]⟩,⟨0,[2,7,3]⟩,⟨0,[4,14,7]⟩,⟨0,[9,8,15]⟩,⟨1,[18,17,11]⟩,⟨1,[9,17,10]⟩,⟨1,[10,7,9]⟩,⟨0,[1,8,17]⟩,⟨0,[2,17,14]⟩,⟨0,[5,15,9]⟩]

def initialFour : List Cell := [⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩]

private def fourLevel0 : List (List Cell) := [initialFour]

private def fourLevel1 : List (List Cell) := [[⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩],[⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩]]

private def fourLevel2 : List (List Cell) := [[⟨9,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨11,1,1⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨18,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨11,1,1⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩]]

private def fourLevel3 : List (List Cell) := [[⟨7,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨6,0,0⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨7,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨15,1,1⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨16,1,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨6,0,0⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨16,1,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨15,1,1⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩]]

private def fourLevel4 : List (List Cell) := [[⟨2,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨18,1,1⟩,⟨15,1,1⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨11,1,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨18,1,1⟩,⟨15,1,1⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨4,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨4,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨4,0,0⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨5,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨6,0,0⟩,⟨12,1,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨5,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨9,1,1⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨5,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨13,1,1⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨5,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨15,1,1⟩,⟨12,1,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨5,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨18,1,1⟩,⟨15,1,1⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨5,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨7,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨13,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨13,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨4,0,0⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨14,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨6,0,0⟩,⟨12,1,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨14,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨9,1,1⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨13,1,1⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨15,1,1⟩,⟨12,1,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨18,1,1⟩,⟨15,1,1⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨16,1,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩]]

private def fourLevel5 : List (List Cell) := [[⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨12,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨8,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨3,0,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨17,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨3,0,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨3,0,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨4,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨4,0,0⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨5,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨13,1,1⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨13,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨4,0,0⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨14,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨13,1,1⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨9,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨3,0,0⟩,⟨12,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨9,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨3,0,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩]]

private def fourLevel6 : List (List Cell) := [[⟨8,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨1,0,0⟩,⟨5,0,0⟩,⟨13,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩],[⟨8,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨14,1,1⟩,⟨13,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩],[⟨8,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨5,0,0⟩,⟨13,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩],[⟨17,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨1,0,0⟩,⟨5,0,0⟩,⟨13,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩],[⟨17,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨14,1,1⟩,⟨13,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩],[⟨17,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨5,0,0⟩,⟨13,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩]]

private def fourLevel7 : List (List Cell) := []

private theorem fourRow1_0 :
    Certificate specFour 1 11
      [⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] fourLevel1 := by
  decide +kernel

private theorem fourStep1 (s : List Cell)
    (hs : s∈fourLevel0) :
    Certificate specFour 1 11 s fourLevel1 := by
  change s∈[initialFour] at hs
  have he : s=initialFour := List.mem_singleton.mp hs
  subst s
  exact fourRow1_0

private theorem fourRow2_0 :
    Certificate specFour 2 0
      [⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩] fourLevel2 := by
  decide +kernel

private theorem fourRow2_1 :
    Certificate specFour 2 0
      [⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩] fourLevel2 := by
  decide +kernel

private theorem fourStep2 (s : List Cell)
    (hs : s∈fourLevel1) :
    Certificate specFour 2 0 s fourLevel2 := by
  simp only [fourLevel1,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact fourRow2_0
  · exact fourRow2_1

private theorem fourRow3_0 :
    Certificate specFour 3 0
      [⟨9,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨11,1,1⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] fourLevel3 := by
  decide +kernel

private theorem fourRow3_1 :
    Certificate specFour 3 0
      [⟨18,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨11,1,1⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] fourLevel3 := by
  decide +kernel

private theorem fourStep3 (s : List Cell)
    (hs : s∈fourLevel2) :
    Certificate specFour 3 0 s fourLevel3 := by
  simp only [fourLevel2,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact fourRow3_0
  · exact fourRow3_1

private theorem fourRow4_0 :
    Certificate specFour 4 0
      [⟨7,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨6,0,0⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] fourLevel4 := by
  decide +kernel

private theorem fourRow4_1 :
    Certificate specFour 4 0
      [⟨7,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨15,1,1⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] fourLevel4 := by
  decide +kernel

private theorem fourRow4_2 :
    Certificate specFour 4 0
      [⟨16,1,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨6,0,0⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] fourLevel4 := by
  decide +kernel

private theorem fourRow4_3 :
    Certificate specFour 4 0
      [⟨16,1,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨15,1,1⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] fourLevel4 := by
  decide +kernel

private theorem fourStep4 (s : List Cell)
    (hs : s∈fourLevel3) :
    Certificate specFour 4 0 s fourLevel4 := by
  simp only [fourLevel3,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact fourRow4_0
  · exact fourRow4_1
  · exact fourRow4_2
  · exact fourRow4_3

private theorem fourRow5_0 :
    Certificate specFour 5 0
      [⟨2,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨18,1,1⟩,⟨15,1,1⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] fourLevel5 := by
  decide +kernel

private theorem fourRow5_1 :
    Certificate specFour 5 0
      [⟨11,1,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨18,1,1⟩,⟨15,1,1⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] fourLevel5 := by
  decide +kernel

private theorem fourRow5_2 :
    Certificate specFour 5 0
      [⟨4,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] fourLevel5 := by
  decide +kernel

private theorem fourRow5_3 :
    Certificate specFour 5 0
      [⟨4,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨4,0,0⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] fourLevel5 := by
  decide +kernel

private theorem fourRow5_4 :
    Certificate specFour 5 0
      [⟨5,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨6,0,0⟩,⟨12,1,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] fourLevel5 := by
  decide +kernel

private theorem fourRow5_5 :
    Certificate specFour 5 0
      [⟨5,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨9,1,1⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] fourLevel5 := by
  decide +kernel

private theorem fourRow5_6 :
    Certificate specFour 5 0
      [⟨5,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨13,1,1⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] fourLevel5 := by
  decide +kernel

private theorem fourRow5_7 :
    Certificate specFour 5 0
      [⟨5,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨15,1,1⟩,⟨12,1,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] fourLevel5 := by
  decide +kernel

private theorem fourRow5_8 :
    Certificate specFour 5 0
      [⟨5,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨18,1,1⟩,⟨15,1,1⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] fourLevel5 := by
  decide +kernel

private theorem fourRow5_9 :
    Certificate specFour 5 0
      [⟨5,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] fourLevel5 := by
  decide +kernel

private theorem fourRow5_10 :
    Certificate specFour 5 0
      [⟨7,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] fourLevel5 := by
  decide +kernel

private theorem fourRow5_11 :
    Certificate specFour 5 0
      [⟨13,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] fourLevel5 := by
  decide +kernel

private theorem fourRow5_12 :
    Certificate specFour 5 0
      [⟨13,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨4,0,0⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] fourLevel5 := by
  decide +kernel

private theorem fourRow5_13 :
    Certificate specFour 5 0
      [⟨14,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨6,0,0⟩,⟨12,1,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] fourLevel5 := by
  decide +kernel

private theorem fourRow5_14 :
    Certificate specFour 5 0
      [⟨14,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨9,1,1⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] fourLevel5 := by
  decide +kernel

private theorem fourRow5_15 :
    Certificate specFour 5 0
      [⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨13,1,1⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] fourLevel5 := by
  decide +kernel

private theorem fourRow5_16 :
    Certificate specFour 5 0
      [⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨15,1,1⟩,⟨12,1,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] fourLevel5 := by
  decide +kernel

private theorem fourRow5_17 :
    Certificate specFour 5 0
      [⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨18,1,1⟩,⟨15,1,1⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] fourLevel5 := by
  decide +kernel

private theorem fourRow5_18 :
    Certificate specFour 5 0
      [⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] fourLevel5 := by
  decide +kernel

private theorem fourRow5_19 :
    Certificate specFour 5 0
      [⟨16,1,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] fourLevel5 := by
  decide +kernel

private theorem fourStep5 (s : List Cell)
    (hs : s∈fourLevel4) :
    Certificate specFour 5 0 s fourLevel5 := by
  simp only [fourLevel4,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fourRow5_0
  · exact fourRow5_1
  · exact fourRow5_2
  · exact fourRow5_3
  · exact fourRow5_4
  · exact fourRow5_5
  · exact fourRow5_6
  · exact fourRow5_7
  · exact fourRow5_8
  · exact fourRow5_9
  · exact fourRow5_10
  · exact fourRow5_11
  · exact fourRow5_12
  · exact fourRow5_13
  · exact fourRow5_14
  · exact fourRow5_15
  · exact fourRow5_16
  · exact fourRow5_17
  · exact fourRow5_18
  · exact fourRow5_19

private theorem fourRow6_0 :
    Certificate specFour 6 11
      [⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨12,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] fourLevel6 := by
  decide +kernel

private theorem fourRow6_1 :
    Certificate specFour 6 11
      [⟨8,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨3,0,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] fourLevel6 := by
  decide +kernel

private theorem fourRow6_2 :
    Certificate specFour 6 11
      [⟨17,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨3,0,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] fourLevel6 := by
  decide +kernel

private theorem fourRow6_3 :
    Certificate specFour 6 11
      [⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨3,0,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] fourLevel6 := by
  decide +kernel

private theorem fourRow6_4 :
    Certificate specFour 6 11
      [⟨4,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨4,0,0⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] fourLevel6 := by
  decide +kernel

private theorem fourRow6_5 :
    Certificate specFour 6 11
      [⟨5,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨13,1,1⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] fourLevel6 := by
  decide +kernel

private theorem fourRow6_6 :
    Certificate specFour 6 11
      [⟨13,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨4,0,0⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] fourLevel6 := by
  decide +kernel

private theorem fourRow6_7 :
    Certificate specFour 6 11
      [⟨14,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨13,1,1⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] fourLevel6 := by
  decide +kernel

private theorem fourRow6_8 :
    Certificate specFour 6 11
      [⟨9,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨3,0,0⟩,⟨12,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] fourLevel6 := by
  decide +kernel

private theorem fourRow6_9 :
    Certificate specFour 6 11
      [⟨9,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨3,0,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] fourLevel6 := by
  decide +kernel

private theorem fourStep6 (s : List Cell)
    (hs : s∈fourLevel5) :
    Certificate specFour 6 11 s fourLevel6 := by
  simp only [fourLevel5,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fourRow6_0
  · exact fourRow6_1
  · exact fourRow6_2
  · exact fourRow6_3
  · exact fourRow6_4
  · exact fourRow6_5
  · exact fourRow6_6
  · exact fourRow6_7
  · exact fourRow6_8
  · exact fourRow6_9

private theorem fourRow7_0 :
    Certificate specFour 7 11
      [⟨8,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨1,0,0⟩,⟨5,0,0⟩,⟨13,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩] fourLevel7 := by
  decide +kernel

private theorem fourRow7_1 :
    Certificate specFour 7 11
      [⟨8,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨14,1,1⟩,⟨13,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩] fourLevel7 := by
  decide +kernel

private theorem fourRow7_2 :
    Certificate specFour 7 11
      [⟨8,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨5,0,0⟩,⟨13,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩] fourLevel7 := by
  decide +kernel

private theorem fourRow7_3 :
    Certificate specFour 7 11
      [⟨17,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨1,0,0⟩,⟨5,0,0⟩,⟨13,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩] fourLevel7 := by
  decide +kernel

private theorem fourRow7_4 :
    Certificate specFour 7 11
      [⟨17,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨14,1,1⟩,⟨13,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩] fourLevel7 := by
  decide +kernel

private theorem fourRow7_5 :
    Certificate specFour 7 11
      [⟨17,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨5,0,0⟩,⟨13,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩] fourLevel7 := by
  decide +kernel

private theorem fourStep7 (s : List Cell)
    (hs : s∈fourLevel6) :
    Certificate specFour 7 11 s fourLevel7 := by
  simp only [fourLevel6,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact fourRow7_0
  · exact fourRow7_1
  · exact fourRow7_2
  · exact fourRow7_3
  · exact fourRow7_4
  · exact fourRow7_5

/-- Only the complete shared-cell path with the stated gap is excluded. -/
theorem four_gap_impossible (f : Nat → List Cell)
    (h0 : f 1=initialFour)
    (h1 : Next specFour 1 11 (f 1) (f 2))
    (hz : ∀ i, 2≤i → i≤5 → Next specFour i 0 (f i) (f (i+1)))
    (hr0 : Next specFour 6 11 (f 6) (f 7))
    (hr1 : Next specFour 7 11 (f 7) (f 8)) : False := by
  have hm0 : f 1∈fourLevel0 := by
    change f 1∈[initialFour]
    exact List.mem_singleton.mpr h0
  have hm1 := certificate_mem specFour 1 11 (f 1) (f 2) fourLevel1
    (fourStep1 (f 1) hm0) h1
  have hm2 := certificate_mem specFour 2 0 (f 2) (f 3) fourLevel2
    (fourStep2 (f 2) hm1) (hz 2 (by decide) (by decide))
  have hm3 := certificate_mem specFour 3 0 (f 3) (f 4) fourLevel3
    (fourStep3 (f 3) hm2) (hz 3 (by decide) (by decide))
  have hm4 := certificate_mem specFour 4 0 (f 4) (f 5) fourLevel4
    (fourStep4 (f 4) hm3) (hz 4 (by decide) (by decide))
  have hm5 := certificate_mem specFour 5 0 (f 5) (f 6) fourLevel5
    (fourStep5 (f 5) hm4) (hz 5 (by decide) (by decide))
  have hm6 := certificate_mem specFour 6 11 (f 6) (f 7) fourLevel6
    (fourStep6 (f 6) hm5) hr0
  have hm7 := certificate_mem specFour 7 11 (f 7) (f 8) fourLevel7
    (fourStep7 (f 7) hm6) hr1
  change f 8∈[] at hm7
  cases hm7

def specFive : List Spec := [⟨1,[18,17,11]⟩,⟨1,[9,17,10]⟩,⟨1,[10,7,9]⟩,⟨0,[1,8,17]⟩,⟨0,[2,17,14]⟩,⟨0,[5,15,9]⟩]

def initialFive : List Cell := [⟨18,1,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩]

private def fiveLevel0 : List (List Cell) := [initialFive]

private def fiveLevel1 : List (List Cell) := [[⟨17,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩]]

private def fiveLevel2 : List (List Cell) := [[⟨11,1,1⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩]]

private def fiveLevel3 : List (List Cell) := [[⟨6,0,0⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨15,1,1⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩]]

private def fiveLevel4 : List (List Cell) := [[⟨0,0,0⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨4,0,0⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨6,0,0⟩,⟨12,1,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨9,0,0⟩,⟨15,1,1⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨13,1,1⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨15,1,1⟩,⟨12,1,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨18,1,1⟩,⟨15,1,1⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨9,1,1⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩]]

private def fiveLevel5 : List (List Cell) := [[⟨3,0,0⟩,⟨3,0,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨12,1,1⟩,⟨3,0,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨4,0,0⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨13,1,1⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨3,0,0⟩,⟨12,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨12,1,1⟩,⟨12,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩]]

private def fiveLevel6 : List (List Cell) := [[⟨3,0,0⟩,⟨6,0,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨7,0,0⟩,⟨10,1,1⟩,⟨4,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨12,1,1⟩,⟨6,0,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨16,1,1⟩,⟨10,1,1⟩,⟨4,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨2,0,0⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨6,0,0⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨8,0,0⟩,⟨12,1,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨11,1,1⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨15,1,1⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨17,1,1⟩,⟨12,1,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨9,1,0⟩,⟨3,0,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨6,0,0⟩,⟨9,1,0⟩,⟨2,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨15,1,1⟩,⟨9,1,0⟩,⟨2,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩]]

private def fiveLevel7 : List (List Cell) := [[⟨1,0,0⟩,⟨8,0,0⟩,⟨9,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩],[⟨9,0,1⟩,⟨17,1,1⟩,⟨9,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩],[⟨10,1,1⟩,⟨8,0,0⟩,⟨9,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩]]

private def fiveLevel8 : List (List Cell) := []

private theorem fiveRow1_0 :
    Certificate specFive 1 11
      [⟨18,1,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] fiveLevel1 := by
  decide +kernel

private theorem fiveStep1 (s : List Cell)
    (hs : s∈fiveLevel0) :
    Certificate specFive 1 11 s fiveLevel1 := by
  change s∈[initialFive] at hs
  have he : s=initialFive := List.mem_singleton.mp hs
  subst s
  exact fiveRow1_0

private theorem fiveRow2_0 :
    Certificate specFive 2 0
      [⟨17,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩] fiveLevel2 := by
  decide +kernel

private theorem fiveStep2 (s : List Cell)
    (hs : s∈fiveLevel1) :
    Certificate specFive 2 0 s fiveLevel2 := by
  simp only [fiveLevel1,List.mem_singleton] at hs
  subst s
  exact fiveRow2_0

private theorem fiveRow3_0 :
    Certificate specFive 3 0
      [⟨11,1,1⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] fiveLevel3 := by
  decide +kernel

private theorem fiveStep3 (s : List Cell)
    (hs : s∈fiveLevel2) :
    Certificate specFive 3 0 s fiveLevel3 := by
  simp only [fiveLevel2,List.mem_singleton] at hs
  subst s
  exact fiveRow3_0

private theorem fiveRow4_0 :
    Certificate specFive 4 0
      [⟨6,0,0⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] fiveLevel4 := by
  decide +kernel

private theorem fiveRow4_1 :
    Certificate specFive 4 0
      [⟨15,1,1⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] fiveLevel4 := by
  decide +kernel

private theorem fiveStep4 (s : List Cell)
    (hs : s∈fiveLevel3) :
    Certificate specFive 4 0 s fiveLevel4 := by
  simp only [fiveLevel3,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact fiveRow4_0
  · exact fiveRow4_1

private theorem fiveRow5_0 :
    Certificate specFive 5 0
      [⟨0,0,0⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] fiveLevel5 := by
  decide +kernel

private theorem fiveRow5_1 :
    Certificate specFive 5 0
      [⟨4,0,0⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] fiveLevel5 := by
  decide +kernel

private theorem fiveRow5_2 :
    Certificate specFive 5 0
      [⟨6,0,0⟩,⟨12,1,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] fiveLevel5 := by
  decide +kernel

private theorem fiveRow5_3 :
    Certificate specFive 5 0
      [⟨9,0,0⟩,⟨15,1,1⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] fiveLevel5 := by
  decide +kernel

private theorem fiveRow5_4 :
    Certificate specFive 5 0
      [⟨13,1,1⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] fiveLevel5 := by
  decide +kernel

private theorem fiveRow5_5 :
    Certificate specFive 5 0
      [⟨15,1,1⟩,⟨12,1,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] fiveLevel5 := by
  decide +kernel

private theorem fiveRow5_6 :
    Certificate specFive 5 0
      [⟨18,1,1⟩,⟨15,1,1⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] fiveLevel5 := by
  decide +kernel

private theorem fiveRow5_7 :
    Certificate specFive 5 0
      [⟨9,1,1⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] fiveLevel5 := by
  decide +kernel

private theorem fiveStep5 (s : List Cell)
    (hs : s∈fiveLevel4) :
    Certificate specFive 5 0 s fiveLevel5 := by
  simp only [fiveLevel4,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fiveRow5_0
  · exact fiveRow5_1
  · exact fiveRow5_2
  · exact fiveRow5_3
  · exact fiveRow5_4
  · exact fiveRow5_5
  · exact fiveRow5_6
  · exact fiveRow5_7

private theorem fiveRow6_0 :
    Certificate specFive 6 0
      [⟨3,0,0⟩,⟨3,0,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] fiveLevel6 := by
  decide +kernel

private theorem fiveRow6_1 :
    Certificate specFive 6 0
      [⟨12,1,1⟩,⟨3,0,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] fiveLevel6 := by
  decide +kernel

private theorem fiveRow6_2 :
    Certificate specFive 6 0
      [⟨4,0,0⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] fiveLevel6 := by
  decide +kernel

private theorem fiveRow6_3 :
    Certificate specFive 6 0
      [⟨13,1,1⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] fiveLevel6 := by
  decide +kernel

private theorem fiveRow6_4 :
    Certificate specFive 6 0
      [⟨3,0,0⟩,⟨12,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] fiveLevel6 := by
  decide +kernel

private theorem fiveRow6_5 :
    Certificate specFive 6 0
      [⟨12,1,1⟩,⟨12,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] fiveLevel6 := by
  decide +kernel

private theorem fiveStep6 (s : List Cell)
    (hs : s∈fiveLevel5) :
    Certificate specFive 6 0 s fiveLevel6 := by
  simp only [fiveLevel5,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact fiveRow6_0
  · exact fiveRow6_1
  · exact fiveRow6_2
  · exact fiveRow6_3
  · exact fiveRow6_4
  · exact fiveRow6_5

private theorem fiveRow7_0 :
    Certificate specFive 7 11
      [⟨3,0,0⟩,⟨6,0,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] fiveLevel7 := by
  decide +kernel

private theorem fiveRow7_1 :
    Certificate specFive 7 11
      [⟨7,0,0⟩,⟨10,1,1⟩,⟨4,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] fiveLevel7 := by
  decide +kernel

private theorem fiveRow7_2 :
    Certificate specFive 7 11
      [⟨12,1,1⟩,⟨6,0,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] fiveLevel7 := by
  decide +kernel

private theorem fiveRow7_3 :
    Certificate specFive 7 11
      [⟨16,1,1⟩,⟨10,1,1⟩,⟨4,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] fiveLevel7 := by
  decide +kernel

private theorem fiveRow7_4 :
    Certificate specFive 7 11
      [⟨2,0,0⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] fiveLevel7 := by
  decide +kernel

private theorem fiveRow7_5 :
    Certificate specFive 7 11
      [⟨6,0,0⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] fiveLevel7 := by
  decide +kernel

private theorem fiveRow7_6 :
    Certificate specFive 7 11
      [⟨8,0,0⟩,⟨12,1,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] fiveLevel7 := by
  decide +kernel

private theorem fiveRow7_7 :
    Certificate specFive 7 11
      [⟨11,1,1⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] fiveLevel7 := by
  decide +kernel

private theorem fiveRow7_8 :
    Certificate specFive 7 11
      [⟨15,1,1⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] fiveLevel7 := by
  decide +kernel

private theorem fiveRow7_9 :
    Certificate specFive 7 11
      [⟨17,1,1⟩,⟨12,1,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] fiveLevel7 := by
  decide +kernel

private theorem fiveRow7_10 :
    Certificate specFive 7 11
      [⟨9,1,0⟩,⟨3,0,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] fiveLevel7 := by
  decide +kernel

private theorem fiveRow7_11 :
    Certificate specFive 7 11
      [⟨6,0,0⟩,⟨9,1,0⟩,⟨2,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩] fiveLevel7 := by
  decide +kernel

private theorem fiveRow7_12 :
    Certificate specFive 7 11
      [⟨15,1,1⟩,⟨9,1,0⟩,⟨2,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩] fiveLevel7 := by
  decide +kernel

private theorem fiveStep7 (s : List Cell)
    (hs : s∈fiveLevel6) :
    Certificate specFive 7 11 s fiveLevel7 := by
  simp only [fiveLevel6,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fiveRow7_0
  · exact fiveRow7_1
  · exact fiveRow7_2
  · exact fiveRow7_3
  · exact fiveRow7_4
  · exact fiveRow7_5
  · exact fiveRow7_6
  · exact fiveRow7_7
  · exact fiveRow7_8
  · exact fiveRow7_9
  · exact fiveRow7_10
  · exact fiveRow7_11
  · exact fiveRow7_12

private theorem fiveRow8_0 :
    Certificate specFive 8 11
      [⟨1,0,0⟩,⟨8,0,0⟩,⟨9,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩] fiveLevel8 := by
  decide +kernel

private theorem fiveRow8_1 :
    Certificate specFive 8 11
      [⟨9,0,1⟩,⟨17,1,1⟩,⟨9,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩] fiveLevel8 := by
  decide +kernel

private theorem fiveRow8_2 :
    Certificate specFive 8 11
      [⟨10,1,1⟩,⟨8,0,0⟩,⟨9,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩] fiveLevel8 := by
  decide +kernel

private theorem fiveStep8 (s : List Cell)
    (hs : s∈fiveLevel7) :
    Certificate specFive 8 11 s fiveLevel8 := by
  simp only [fiveLevel7,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact fiveRow8_0
  · exact fiveRow8_1
  · exact fiveRow8_2

/-- Only the complete shared-cell path with the stated gap is excluded. -/
theorem five_gap_impossible (f : Nat → List Cell)
    (h0 : f 1=initialFive)
    (h1 : Next specFive 1 11 (f 1) (f 2))
    (hz : ∀ i, 2≤i → i≤6 → Next specFive i 0 (f i) (f (i+1)))
    (hr0 : Next specFive 7 11 (f 7) (f 8))
    (hr1 : Next specFive 8 11 (f 8) (f 9)) : False := by
  have hm0 : f 1∈fiveLevel0 := by
    change f 1∈[initialFive]
    exact List.mem_singleton.mpr h0
  have hm1 := certificate_mem specFive 1 11 (f 1) (f 2) fiveLevel1
    (fiveStep1 (f 1) hm0) h1
  have hm2 := certificate_mem specFive 2 0 (f 2) (f 3) fiveLevel2
    (fiveStep2 (f 2) hm1) (hz 2 (by decide) (by decide))
  have hm3 := certificate_mem specFive 3 0 (f 3) (f 4) fiveLevel3
    (fiveStep3 (f 3) hm2) (hz 3 (by decide) (by decide))
  have hm4 := certificate_mem specFive 4 0 (f 4) (f 5) fiveLevel4
    (fiveStep4 (f 4) hm3) (hz 4 (by decide) (by decide))
  have hm5 := certificate_mem specFive 5 0 (f 5) (f 6) fiveLevel5
    (fiveStep5 (f 5) hm4) (hz 5 (by decide) (by decide))
  have hm6 := certificate_mem specFive 6 0 (f 6) (f 7) fiveLevel6
    (fiveStep6 (f 6) hm5) (hz 6 (by decide) (by decide))
  have hm7 := certificate_mem specFive 7 11 (f 7) (f 8) fiveLevel7
    (fiveStep7 (f 7) hm6) hr0
  have hm8 := certificate_mem specFive 8 11 (f 8) (f 9) fiveLevel8
    (fiveStep8 (f 8) hm7) hr1
  change f 9∈[] at hm8
  cases hm8

#print axioms four_gap_impossible
#print axioms five_gap_impossible

end Actual196BSeventeenShortGapsFinite
