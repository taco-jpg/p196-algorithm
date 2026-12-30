import P196.Actual196SourceNineE8TwoThreeFifthCertificate

/-!
Finite certificates for exactly eleven correlated third-twelve roots.
The whole twenty-root family is NOT claimed closed: nine roots remain open.
These120 distinct rows and109 complete ordered predecessor occurrences were
extracted from the already retained bounded seven-column preparation.
All rows break width-seven reflection and every predecessor has smaller rank.
The original inverse relation, accepted reflection predicate, and finite
proof-object pattern are reused with zero independent helper novelty.
No accepted row decision is copied or rerun.
-/
namespace Actual196SourceNineE8ThirdTwelveCertificate

open SevenColumn
open Actual196SourceNineE8TwoThreeFifthCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

inductive SevenAncestorDead : List Nat → Prop
  | step {p : List Nat}
      (reflection : BreaksSevenReflection p)
      (previous : ∀ s : List Nat, s ∈ prefixPredecessors p → SevenAncestorDead s) :
      SevenAncestorDead p

private theorem dead000 : SevenAncestorDead [18,2,12,17,8,0,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [18,2,12,17,8,0,9] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead001 : SevenAncestorDead [18,2,12,17,8,0,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [18,2,12,17,8,0,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead002 : SevenAncestorDead [18,11,12,8,8,0,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [18,11,12,8,8,0,9] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead003 : SevenAncestorDead [18,11,12,8,8,0,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [18,11,12,8,8,0,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead004 : SevenAncestorDead [4,10,12,13,18,14,6] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [4,10,12,13,18,14,6] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead005 : SevenAncestorDead [4,10,12,13,18,14,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [4,10,12,13,18,14,8] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead006 : SevenAncestorDead [4,10,12,13,18,16,13] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [4,10,12,13,18,16,13] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead007 : SevenAncestorDead [4,12,17,13,13,16,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [4,12,17,13,13,16,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead008 : SevenAncestorDead [2,5,6,5,16,17,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,5,6,5,16,17,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead009 : SevenAncestorDead [1,2,13,2,7,17,2] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,2,13,2,7,17,2] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead010 : SevenAncestorDead [6,13,2,12,18,3,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,12,18,3,9] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead011 : SevenAncestorDead [6,13,2,12,18,3,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,12,18,3,14] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead012 : SevenAncestorDead [6,17,12,16,18,3,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,16,18,3,9] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead013 : SevenAncestorDead [6,17,12,16,18,3,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,16,18,3,14] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead014 : SevenAncestorDead [1,3,4,7,16,18,10] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,3,4,7,16,18,10] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead015 : SevenAncestorDead [1,13,6,5,8,5,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,13,6,5,8,5,9] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead016 : SevenAncestorDead [1,13,5,2,18,7,13] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,13,5,2,18,7,13] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead017 : SevenAncestorDead [1,13,5,4,0,18,10] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,13,5,4,0,18,10] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead018 : SevenAncestorDead [1,13,5,4,0,18,11] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,13,5,4,0,18,11] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead019 : SevenAncestorDead [1,13,5,4,0,18,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,13,5,4,0,18,14] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead020 : SevenAncestorDead [1,13,5,4,2,1,1] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,13,5,4,2,1,1] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead021 : SevenAncestorDead [1,13,6,5,8,5,12] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,13,6,5,8,5,12] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead022 : SevenAncestorDead [1,13,6,5,8,5,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,13,6,5,8,5,14] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead023 : SevenAncestorDead [1,13,6,5,8,5,13] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,13,6,5,8,5,13] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead024 : SevenAncestorDead [1,13,6,5,9,8,3] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,13,6,5,9,8,3] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead025 : SevenAncestorDead [1,13,6,6,10,15,10] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,13,6,6,10,15,10] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead026 : SevenAncestorDead [1,13,6,6,11,18,0] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,13,6,6,11,18,0] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead027 : SevenAncestorDead [1,13,6,6,11,18,1] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,13,6,6,11,18,1] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead028 : SevenAncestorDead [1,13,6,6,11,18,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,13,6,6,11,18,4] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead029 : SevenAncestorDead [1,13,6,6,11,18,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,13,6,6,11,18,9] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead030 : SevenAncestorDead [1,14,7,12,15,7,15] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,14,7,12,15,7,15] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead031 : SevenAncestorDead [1,14,7,12,15,7,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,14,7,12,15,7,17] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead032 : SevenAncestorDead [1,14,7,12,16,10,5] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,14,7,12,16,10,5] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead033 : SevenAncestorDead [1,14,7,13,17,17,12] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,14,7,13,17,17,12] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead034 : SevenAncestorDead [1,14,8,15,5,5,15] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,14,8,15,5,5,15] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead035 : SevenAncestorDead [1,14,8,15,6,8,5] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,14,8,15,6,8,5] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead036 : SevenAncestorDead [1,14,8,15,6,8,7] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,14,8,15,6,8,7] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead037 : SevenAncestorDead [1,14,8,16,7,15,11] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,14,8,16,7,15,11] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead038 : SevenAncestorDead [1,14,8,16,7,15,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,14,8,16,7,15,14] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead039 : SevenAncestorDead [1,14,8,16,7,15,12] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,14,8,16,7,15,12] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead040 : SevenAncestorDead [1,14,8,16,8,18,2] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,14,8,16,8,18,2] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead041 : SevenAncestorDead [9,1,6,8,18,9,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [9,1,6,8,18,9,14] = [[4,10,12,13,18,14,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead004

private theorem dead042 : SevenAncestorDead [9,1,6,8,18,9,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [9,1,6,8,18,9,18] = [[4,10,12,13,18,14,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead005

private theorem dead043 : SevenAncestorDead [9,1,6,8,18,14,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [9,1,6,8,18,14,8] = [[4,10,12,13,18,16,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead006

private theorem dead044 : SevenAncestorDead [9,5,16,8,8,14,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [9,5,16,8,8,14,18] = [[4,12,17,13,13,16,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead007

private theorem dead045 : SevenAncestorDead [2,5,6,5,15,14,6] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,5,6,5,15,14,6] = [[1,2,13,2,7,17,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead009

private theorem dead046 : SevenAncestorDead [13,6,6,5,17,8,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,5,17,8,9] = [[6,13,2,12,18,3,9],[6,13,2,12,18,3,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead010
    · exact dead011

private theorem dead047 : SevenAncestorDead [13,15,6,14,17,8,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,14,17,8,9] = [[6,17,12,16,18,3,9],[6,17,12,16,18,3,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead012
    · exact dead013

private theorem dead048 : SevenAncestorDead [2,6,8,15,13,18,1] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,6,8,15,13,18,1] = [[1,3,4,7,16,18,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead014

private theorem dead049 : SevenAncestorDead [3,6,11,5,16,16,6] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,11,5,16,16,6] = [[1,13,5,2,18,7,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead016

private theorem dead050 : SevenAncestorDead [3,6,11,8,1,17,1] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,11,8,1,17,1] = [[1,13,5,4,0,18,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead017

private theorem dead051 : SevenAncestorDead [3,6,11,8,1,17,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,11,8,1,17,4] = [[1,13,5,4,0,18,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead018

private theorem dead052 : SevenAncestorDead [3,6,11,8,1,17,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,11,8,1,17,9] = [[1,13,5,4,0,18,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead019

private theorem dead053 : SevenAncestorDead [3,6,11,8,4,2,2] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,11,8,4,2,2] = [[1,13,5,4,2,1,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead020

private theorem dead054 : SevenAncestorDead [3,6,13,10,16,11,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,10,16,11,4] = [[1,13,6,5,8,5,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead021

private theorem dead055 : SevenAncestorDead [3,6,13,10,16,11,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,10,16,11,9] = [[1,13,6,5,8,5,9],[1,13,6,5,8,5,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead015
    · exact dead022

private theorem dead056 : SevenAncestorDead [3,6,13,10,16,11,6] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,10,16,11,6] = [[1,13,6,5,8,5,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead023

private theorem dead057 : SevenAncestorDead [3,6,13,10,18,16,6] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,10,18,16,6] = [[1,13,6,5,9,8,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead024

private theorem dead058 : SevenAncestorDead [3,6,13,13,1,12,1] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,13,1,12,1] = [[1,13,6,6,10,15,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead025

private theorem dead059 : SevenAncestorDead [3,6,13,13,3,17,1] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,13,3,17,1] = [[1,13,6,6,11,18,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead026

private theorem dead060 : SevenAncestorDead [3,6,13,13,3,17,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,13,3,17,4] = [[1,13,6,6,11,18,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead027

private theorem dead061 : SevenAncestorDead [3,6,13,13,3,17,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,13,3,17,9] = [[1,13,6,6,11,18,4],[1,13,6,6,11,18,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead028
    · exact dead029

private theorem dead062 : SevenAncestorDead [3,8,16,5,11,16,11] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,8,16,5,11,16,11] = [[1,14,7,12,15,7,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead030

private theorem dead063 : SevenAncestorDead [3,8,16,5,11,16,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,8,16,5,11,16,14] = [[1,14,7,12,15,7,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead031

private theorem dead064 : SevenAncestorDead [3,8,16,5,14,1,12] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,8,16,5,14,1,12] = [[1,14,7,12,16,10,5]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead032

private theorem dead065 : SevenAncestorDead [3,8,16,7,16,16,6] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,8,16,7,16,16,6] = [[1,14,7,13,17,17,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead033

private theorem dead066 : SevenAncestorDead [3,8,18,10,11,11,11] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,8,18,10,11,11,11] = [[1,14,8,15,5,5,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead034

private theorem dead067 : SevenAncestorDead [3,8,18,10,13,16,11] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,8,18,10,13,16,11] = [[1,14,8,15,6,8,5]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead035

private theorem dead068 : SevenAncestorDead [3,8,18,10,13,16,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,8,18,10,13,16,14] = [[1,14,8,15,6,8,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead036

private theorem dead069 : SevenAncestorDead [3,8,18,12,16,11,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,8,18,12,16,11,4] = [[1,14,8,16,7,15,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead037

private theorem dead070 : SevenAncestorDead [3,8,18,12,16,11,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,8,18,12,16,11,9] = [[1,14,8,16,7,15,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead038

private theorem dead071 : SevenAncestorDead [3,8,18,12,16,11,6] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,8,18,12,16,11,6] = [[1,14,8,16,7,15,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead039

private theorem dead072 : SevenAncestorDead [3,8,18,12,18,16,6] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,8,18,12,18,16,6] = [[1,14,8,16,8,18,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead040

private theorem dead073 : SevenAncestorDead [18,2,12,17,17,0,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [18,2,12,17,17,0,9] = [[9,1,6,8,18,9,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead041

private theorem dead074 : SevenAncestorDead [18,2,12,17,17,0,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [18,2,12,17,17,0,18] = [[9,1,6,8,18,9,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead042

private theorem dead075 : SevenAncestorDead [18,2,12,17,17,9,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [18,2,12,17,17,9,18] = [[9,1,6,8,18,14,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead043

private theorem dead076 : SevenAncestorDead [18,11,12,17,17,9,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [18,11,12,17,17,9,18] = [[9,5,16,8,8,14,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead044

private theorem dead077 : SevenAncestorDead [4,10,12,11,11,9,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [4,10,12,11,11,9,14] = [[2,5,6,5,15,14,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead045

private theorem dead078 : SevenAncestorDead [4,12,17,11,8,17,3] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [4,12,17,11,8,17,3] = [[2,6,8,15,13,18,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead048

private theorem dead079 : SevenAncestorDead [6,13,2,12,13,13,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,12,13,13,14] = [[3,6,11,5,16,16,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead049

private theorem dead080 : SevenAncestorDead [6,13,2,17,3,14,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,17,3,14,4] = [[3,6,11,8,1,17,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead050

private theorem dead081 : SevenAncestorDead [6,13,2,17,3,14,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,17,3,14,9] = [[3,6,11,8,1,17,4],[3,6,11,8,1,17,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead051
    · exact dead052

private theorem dead082 : SevenAncestorDead [6,13,2,17,8,4,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,17,8,4,4] = [[3,6,11,8,4,2,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead053

private theorem dead083 : SevenAncestorDead [6,13,7,2,14,3,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,2,14,3,9] = [[3,6,13,10,16,11,4],[3,6,13,10,16,11,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead054
    · exact dead055

private theorem dead084 : SevenAncestorDead [6,13,7,2,14,3,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,2,14,3,14] = [[3,6,13,10,16,11,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead056

private theorem dead085 : SevenAncestorDead [6,13,7,2,18,13,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,2,18,13,14] = [[3,6,13,10,18,16,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead057

private theorem dead086 : SevenAncestorDead [6,13,7,7,4,4,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,7,4,4,4] = [[3,6,13,13,1,12,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead058

private theorem dead087 : SevenAncestorDead [6,13,7,7,8,14,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,7,8,14,4] = [[3,6,13,13,3,17,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead059

private theorem dead088 : SevenAncestorDead [6,13,7,7,8,14,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,7,8,14,9] = [[3,6,13,13,3,17,4],[3,6,13,13,3,17,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead060
    · exact dead061

private theorem dead089 : SevenAncestorDead [6,17,12,12,3,14,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,12,3,14,4] = [[3,8,16,5,11,16,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead062

private theorem dead090 : SevenAncestorDead [6,17,12,12,3,14,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,12,3,14,9] = [[3,8,16,5,11,16,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead063

private theorem dead091 : SevenAncestorDead [6,17,12,12,8,4,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,12,8,4,4] = [[3,8,16,5,14,1,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead064

private theorem dead092 : SevenAncestorDead [6,17,12,16,13,13,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,16,13,13,14] = [[3,8,16,7,16,16,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead065

private theorem dead093 : SevenAncestorDead [6,17,17,2,4,4,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,2,4,4,4] = [[3,8,18,10,11,11,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead066

private theorem dead094 : SevenAncestorDead [6,17,17,2,8,14,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,2,8,14,4] = [[3,8,18,10,13,16,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead067

private theorem dead095 : SevenAncestorDead [6,17,17,2,8,14,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,2,8,14,9] = [[3,8,18,10,13,16,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead068

private theorem dead096 : SevenAncestorDead [6,17,17,6,14,3,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,6,14,3,9] = [[3,8,18,12,16,11,4],[3,8,18,12,16,11,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead069
    · exact dead070

private theorem dead097 : SevenAncestorDead [6,17,17,6,14,3,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,6,14,3,14] = [[3,8,18,12,16,11,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead071

private theorem dead098 : SevenAncestorDead [6,17,17,6,18,13,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,6,18,13,14] = [[3,8,18,12,18,16,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead072

private theorem dead099 : SevenAncestorDead [9,1,6,4,4,0,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [9,1,6,4,4,0,9] = [[4,10,12,11,11,9,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead077

private theorem dead100 : SevenAncestorDead [9,5,16,3,18,14,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [9,5,16,3,18,14,8] = [[4,12,17,11,8,17,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead078

private theorem dead101 : SevenAncestorDead [13,6,6,5,8,8,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,5,8,8,9] = [[6,13,2,12,13,13,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead079

private theorem dead102 : SevenAncestorDead [13,6,6,14,8,8,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,14,8,8,9] = [[6,13,2,17,3,14,4],[6,13,2,17,3,14,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead080
    · exact dead081

private theorem dead103 : SevenAncestorDead [13,6,6,14,17,8,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,14,17,8,9] = [[6,13,2,17,8,4,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead082

private theorem dead104 : SevenAncestorDead [13,6,15,5,8,8,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,5,8,8,9] = [[6,13,7,2,14,3,9],[6,13,7,2,14,3,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead083
    · exact dead084

private theorem dead105 : SevenAncestorDead [13,6,15,5,17,8,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,5,17,8,9] = [[6,13,7,2,18,13,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead085

private theorem dead106 : SevenAncestorDead [13,6,15,14,8,8,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,14,8,8,9] = [[6,13,7,7,4,4,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead086

private theorem dead107 : SevenAncestorDead [13,6,15,14,17,8,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,14,17,8,9] = [[6,13,7,7,8,14,4],[6,13,7,7,8,14,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead087
    · exact dead088

private theorem dead108 : SevenAncestorDead [13,15,6,5,8,8,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,5,8,8,9] = [[6,17,12,12,3,14,4],[6,17,12,12,3,14,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead089
    · exact dead090

private theorem dead109 : SevenAncestorDead [13,15,6,5,17,8,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,5,17,8,9] = [[6,17,12,12,8,4,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead091

private theorem dead110 : SevenAncestorDead [13,15,6,14,8,8,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,14,8,8,9] = [[6,17,12,16,13,13,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead092

private theorem dead111 : SevenAncestorDead [13,15,15,5,8,8,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,5,8,8,9] = [[6,17,17,2,4,4,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead093

private theorem dead112 : SevenAncestorDead [13,15,15,5,17,8,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,5,17,8,9] = [[6,17,17,2,8,14,4],[6,17,17,2,8,14,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead094
    · exact dead095

private theorem dead113 : SevenAncestorDead [13,15,15,14,8,8,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,14,8,8,9] = [[6,17,17,6,14,3,9],[6,17,17,6,14,3,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead096
    · exact dead097

private theorem dead114 : SevenAncestorDead [13,15,15,14,17,8,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,14,17,8,9] = [[6,17,17,6,18,13,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead098

private theorem dead115 : SevenAncestorDead [18,2,12,8,8,0,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [18,2,12,8,8,0,18] = [[9,1,6,4,4,0,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead099

private theorem dead116 : SevenAncestorDead [18,11,12,8,17,9,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [18,11,12,8,17,9,18] = [[9,5,16,3,18,14,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead100

private theorem dead117 : SevenAncestorDead [4,10,12,11,13,16,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [4,10,12,11,13,16,18] = [[2,5,6,5,16,17,18],[13,6,6,5,8,8,9],[13,6,6,5,17,8,9],[13,6,6,14,8,8,9],[13,6,6,14,17,8,9],[13,6,15,5,8,8,9],[13,6,15,5,17,8,9],[13,6,15,14,8,8,9],[13,6,15,14,17,8,9],[13,15,6,5,8,8,9],[13,15,6,5,17,8,9],[13,15,6,14,8,8,9],[13,15,6,14,17,8,9],[13,15,15,5,8,8,9],[13,15,15,5,17,8,9],[13,15,15,14,8,8,9],[13,15,15,14,17,8,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact dead008
    · exact dead101
    · exact dead046
    · exact dead102
    · exact dead103
    · exact dead104
    · exact dead105
    · exact dead106
    · exact dead107
    · exact dead108
    · exact dead109
    · exact dead110
    · exact dead047
    · exact dead111
    · exact dead112
    · exact dead113
    · exact dead114

private theorem dead118 : SevenAncestorDead [9,1,6,4,8,14,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [9,1,6,4,8,14,18] = [[4,10,12,11,13,16,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead117

private theorem dead119 : SevenAncestorDead [18,2,12,8,17,9,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [18,2,12,8,17,9,18] = [[9,1,6,4,8,14,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead118

def badThirdTwelveSevenRoots : List (List Nat) := [[18,2,12,8,8,0,18],[18,2,12,8,17,9,18],[18,2,12,17,8,0,9],[18,2,12,17,8,0,18],[18,2,12,17,17,0,9],[18,2,12,17,17,0,18],[18,2,12,17,17,9,18],[18,11,12,8,8,0,9],[18,11,12,8,8,0,18],[18,11,12,8,17,9,18],[18,11,12,17,17,9,18]]

theorem third_twelve_bad_seven_certificate :
    ∀ p : List Nat, p ∈ badThirdTwelveSevenRoots → SevenAncestorDead p := by
  intro p hp
  simp only [badThirdTwelveSevenRoots,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dead115
  · exact dead119
  · exact dead000
  · exact dead001
  · exact dead073
  · exact dead074
  · exact dead075
  · exact dead002
  · exact dead003
  · exact dead116
  · exact dead076

#print axioms third_twelve_bad_seven_certificate

end Actual196SourceNineE8ThirdTwelveCertificate
