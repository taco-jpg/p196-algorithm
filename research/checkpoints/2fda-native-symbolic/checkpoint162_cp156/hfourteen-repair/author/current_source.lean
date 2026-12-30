import P196.Actual196SourceNineE8HighFourthCertificate

/-!
Saved six-column predecessor rows restrict the actual H=[10,4,7,7,9,14]
entrance. This certificate retains the remaining source [9,14,11,5,4,9].
The twenty selected rows are literal projections of saved data222d35d4;
no inverse enumeration was repeated during this source preparation.
SixAncestorDead and its reflection rule are reused unchanged from932f6260.
The three rows below [5,2,3,13,14,6] are zero-credit six-column support
for the earlier five-column exclusion in pending2a829, not a new claim
that the pending module or any unresolved dual-tail provider was accepted.
All finite predecessor equalities await their first Lean kernel check.
-/
namespace Actual196C2BOneHFourteenPredecessorCertificate

open SevenColumn Actual196SourceNineE8HighFourthCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def rejectedRoots : List (List Nat) :=
  [[5,2,3,13,14,6],[9,14,2,5,4,9],[9,14,2,14,4,9],[9,14,11,14,4,9]]

private theorem dead00 : SixAncestorDead [1,4,5,2,17,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,4,5,2,17,17] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead01 : SixAncestorDead [1,4,5,4,0,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,4,5,4,0,4] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead02 : SixAncestorDead [1,4,5,4,0,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,4,5,4,0,7] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead03 : SixAncestorDead [1,4,5,4,0,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,4,5,4,0,8] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead04 : SixAncestorDead [1,4,6,6,10,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,4,6,6,10,5] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead05 : SixAncestorDead [1,5,10,12,18,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,5,10,12,18,0] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead06 : SixAncestorDead [2,11,1,6,17,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,11,1,6,17,2] = [[1,5,10,12,18,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_singleton] at hs
    subst s
    exact dead05

private theorem dead07 : SixAncestorDead [2,8,10,5,15,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,8,10,5,15,16] = [[1,4,5,2,17,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_singleton] at hs
    subst s
    exact dead00

private theorem dead08 : SixAncestorDead [2,8,10,8,0,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,8,10,8,0,14] = [[1,4,5,4,0,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_singleton] at hs
    subst s
    exact dead02

private theorem dead09 : SixAncestorDead [2,8,10,8,0,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,8,10,8,0,17] = [[1,4,5,4,0,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_singleton] at hs
    subst s
    exact dead03

private theorem dead10 : SixAncestorDead [2,8,10,8,0,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,8,10,8,0,9] = [[1,4,5,4,0,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_singleton] at hs
    subst s
    exact dead01

private theorem dead11 : SixAncestorDead [2,8,12,13,0,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,8,12,13,0,12] = [[1,4,6,6,10,5]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_singleton] at hs
    subst s
    exact dead04

private theorem dead12 : SixAncestorDead [4,17,0,12,11,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [4,17,0,12,11,14] = [[2,8,10,5,15,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_singleton] at hs
    subst s
    exact dead07

private theorem dead13 : SixAncestorDead [4,17,0,17,1,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [4,17,0,17,1,14] = [[2,8,10,8,0,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_singleton] at hs
    subst s
    exact dead09

private theorem dead14 : SixAncestorDead [4,17,0,17,1,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [4,17,0,17,1,9] = [[2,8,10,8,0,9],[2,8,10,8,0,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead10
    · exact dead08

private theorem dead15 : SixAncestorDead [4,17,5,7,2,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [4,17,5,7,2,4] = [[2,8,12,13,0,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_singleton] at hs
    subst s
    exact dead11

private theorem dead16 : SixAncestorDead [5,2,3,13,14,6] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,2,3,13,14,6] = [[2,11,1,6,17,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_singleton] at hs
    subst s
    exact dead06

private theorem dead17 : SixAncestorDead [9,14,11,14,4,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [9,14,11,14,4,9] = [[4,17,5,7,2,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_singleton] at hs
    subst s
    exact dead15

private theorem dead18 : SixAncestorDead [9,14,2,14,4,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [9,14,2,14,4,9] = [[4,17,0,17,1,9],[4,17,0,17,1,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead14
    · exact dead13

private theorem dead19 : SixAncestorDead [9,14,2,5,4,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [9,14,2,5,4,9] = [[4,17,0,12,11,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_singleton] at hs
    subst s
    exact dead12

theorem fixed_lower_fourteen_certificate :
    (∀ p, p ∈ rejectedRoots → SixAncestorDead p) ∧
    prefixPredecessors [10,4,7,7,9,14] =
      [[5,2,3,13,14,6],[9,14,2,5,4,9],[9,14,2,14,4,9],[9,14,11,5,4,9],[9,14,11,14,4,9]] := by
  constructor
  · intro p hp
    simp only [rejectedRoots,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact dead16
    · exact dead19
    · exact dead18
    · exact dead17
  · decide +kernel

#print axioms fixed_lower_fourteen_certificate

end Actual196C2BOneHFourteenPredecessorCertificate
