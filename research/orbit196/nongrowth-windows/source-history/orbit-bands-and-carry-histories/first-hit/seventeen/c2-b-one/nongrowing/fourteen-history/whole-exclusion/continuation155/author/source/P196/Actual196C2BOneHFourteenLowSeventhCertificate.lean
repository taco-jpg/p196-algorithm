import P196.Actual196SourceNineE8ThirdTwelveCertificate
import P196.Actual196C2BOneFixedLowerSevenCertificate

/-!
New saved seven-column rows for the remaining H14 predecessor.
The accepted SevenAncestorDead framework is reused with zero helper credit.
The original complete predecessor relation retains both incoming modes.
The saved graph has 23 rows. Nineteen row equalities and reflections are new.
Four overlapping rows are obtained from the accepted public H14 certificate
by eight direct predecessor-membership applications. No old table equality
or old reflection proof is compiled again; the reused rows have zero credit.
-/
namespace Actual196C2BOneHFourteenLowSeventhCertificate

open SevenColumn
open Actual196SourceNineE8TwoThreeFifthCertificate
open Actual196SourceNineE8ThirdTwelveCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem accepted_dead_predecessor {p s : List Nat}
    (hp : SevenAncestorDead p) (hs : s ∈ prefixPredecessors p) :
    SevenAncestorDead s := by
  cases hp with
  | step _hreflection hprevious => exact hprevious s hs

private theorem reused_four_second : SevenAncestorDead [9,14,11,5,4,9,14] := by
  exact accepted_dead_predecessor
    (Actual196C2BOneFixedLowerSevenCertificate.fixed_lower_fourteen_seventh_roots_dead
      4 (by decide) (by decide)) (by decide +kernel)

private theorem reused_four_third : SevenAncestorDead [4,17,5,2,12,9,6] := by
  exact accepted_dead_predecessor reused_four_second (by decide +kernel)

private theorem reused_four_fourth : SevenAncestorDead [2,8,12,10,15,14,2] := by
  exact accepted_dead_predecessor reused_four_third (by decide +kernel)

private theorem reused_four_terminal : SevenAncestorDead [1,4,6,5,7,17,0] := by
  exact accepted_dead_predecessor reused_four_fourth (by decide +kernel)

private theorem reused_five_second : SevenAncestorDead [9,14,11,5,4,9,15] := by
  exact accepted_dead_predecessor
    (Actual196C2BOneFixedLowerSevenCertificate.fixed_lower_fourteen_seventh_roots_dead
      5 (by decide) (by decide)) (by decide +kernel)

private theorem reused_five_third : SevenAncestorDead [4,17,5,2,12,9,7] := by
  exact accepted_dead_predecessor reused_five_second (by decide +kernel)

private theorem reused_five_fourth : SevenAncestorDead [2,8,12,10,15,14,3] := by
  exact accepted_dead_predecessor reused_five_third (by decide +kernel)

private theorem reused_five_terminal : SevenAncestorDead [1,4,6,5,7,17,1] := by
  exact accepted_dead_predecessor reused_five_fourth (by decide +kernel)

private theorem dead000 : SevenAncestorDead [1,4,6,5,7,15,15] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,4,6,5,7,15,15] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead001 : SevenAncestorDead [1,4,6,5,7,17,0] := by
  exact reused_four_terminal

private theorem dead002 : SevenAncestorDead [1,4,6,5,7,17,1] := by
  exact reused_five_terminal

private theorem dead003 : SevenAncestorDead [1,4,6,5,7,17,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,4,6,5,7,17,4] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead004 : SevenAncestorDead [1,4,6,5,7,17,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,4,6,5,7,17,9] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead005 : SevenAncestorDead [2,8,12,10,15,11,11] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,8,12,10,15,11,11] = [[1,4,6,5,7,15,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact dead000

private theorem dead006 : SevenAncestorDead [2,8,12,10,15,14,1] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,8,12,10,15,14,1] = [[1,4,6,5,7,17,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact dead001

private theorem dead007 : SevenAncestorDead [2,8,12,10,15,14,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,8,12,10,15,14,4] = [[1,4,6,5,7,17,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact dead002

private theorem dead008 : SevenAncestorDead [2,8,12,10,15,14,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,8,12,10,15,14,9] = [[1,4,6,5,7,17,4],[1,4,6,5,7,17,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead003
    · exact dead004

private theorem dead009 : SevenAncestorDead [2,8,12,10,15,11,12] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,8,12,10,15,11,12] = [[1,4,6,5,7,15,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact dead000

private theorem dead010 : SevenAncestorDead [2,8,12,10,15,14,2] := by
  exact reused_four_fourth

private theorem dead011 : SevenAncestorDead [4,17,5,2,12,4,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [4,17,5,2,12,4,4] = [[2,8,12,10,15,11,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact dead005

private theorem dead012 : SevenAncestorDead [4,17,5,2,12,9,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [4,17,5,2,12,9,4] = [[2,8,12,10,15,14,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact dead006

private theorem dead013 : SevenAncestorDead [4,17,5,2,12,9,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [4,17,5,2,12,9,9] = [[2,8,12,10,15,14,4],[2,8,12,10,15,14,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead007
    · exact dead008

private theorem dead014 : SevenAncestorDead [4,17,5,2,12,4,5] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [4,17,5,2,12,4,5] = [[2,8,12,10,15,11,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact dead009

private theorem dead015 : SevenAncestorDead [4,17,5,2,12,9,5] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [4,17,5,2,12,9,5] = [[2,8,12,10,15,14,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact dead010

private theorem dead016 : SevenAncestorDead [4,17,5,2,12,4,6] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [4,17,5,2,12,4,6] = [[2,8,12,10,15,11,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact dead009

private theorem dead017 : SevenAncestorDead [4,17,5,2,12,9,6] := by
  exact reused_four_third

private theorem dead018 : SevenAncestorDead [9,14,11,5,4,9,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [9,14,11,5,4,9,9] = [[4,17,5,2,12,4,4],[4,17,5,2,12,9,4],[4,17,5,2,12,9,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact dead011
    · exact dead012
    · exact dead013

private theorem dead019 : SevenAncestorDead [9,14,11,5,4,9,10] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [9,14,11,5,4,9,10] = [[4,17,5,2,12,4,5],[4,17,5,2,12,9,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead014
    · exact dead012

private theorem dead020 : SevenAncestorDead [9,14,11,5,4,9,11] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [9,14,11,5,4,9,11] = [[4,17,5,2,12,4,5],[4,17,5,2,12,9,5]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead014
    · exact dead015

private theorem dead021 : SevenAncestorDead [9,14,11,5,4,9,12] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [9,14,11,5,4,9,12] = [[4,17,5,2,12,4,6],[4,17,5,2,12,9,5]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead016
    · exact dead015

private theorem dead022 : SevenAncestorDead [9,14,11,5,4,9,13] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [9,14,11,5,4,9,13] = [[4,17,5,2,12,4,6],[4,17,5,2,12,9,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead016
    · exact dead017

theorem nine_fourteen_eleven_five_four_nine_low_seventh_dead
    (v : Nat) (hlo : 9≤v) (hhi : v≤13) :
    SevenAncestorDead [9,14,11,5,4,9,v] := by
  have hcases : v=9 ∨ v=10 ∨ v=11 ∨ v=12 ∨ v=13 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact dead018
  · exact dead019
  · exact dead020
  · exact dead021
  · exact dead022

#print axioms nine_fourteen_eleven_five_four_nine_low_seventh_dead

end Actual196C2BOneHFourteenLowSeventhCertificate
