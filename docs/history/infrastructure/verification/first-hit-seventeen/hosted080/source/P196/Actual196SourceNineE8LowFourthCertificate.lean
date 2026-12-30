import P196.Actual196SourceNineE8HighFourthCertificate

/-!
Exact finite predecessor certificate for the complete low-fourth E8 root.
The shared six-column reflection predicate and inductive proof object are
imported unchanged from the pending high-fourth certificate.
The 374 exact rows and 399 ordered predecessor occurrences are retained.
Every edge strictly increases the original BFS depth, so rank12-depth
strictly decreases. No six-column word overlaps the 333 high-fourth rows.
Each new complete predecessor equality is checked separately by the kernel;
no semantic predecessor theorem or accepted provider is reproduced.
This is source-only preparation until all original native stages pass.
-/
namespace Actual196SourceNineE8LowFourthCertificate

open SevenColumn
open Actual196SourceNineE8HighFourthCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem dead000 : SixAncestorDead [1,10,0,0,0,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,0,0,0,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead001 : SixAncestorDead [1,10,0,0,2,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,0,0,2,0] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead002 : SixAncestorDead [1,10,0,0,2,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,0,0,2,1] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead003 : SixAncestorDead [1,10,1,2,10,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,1,2,10,15] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead004 : SixAncestorDead [1,10,1,2,10,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,1,2,10,16] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead005 : SixAncestorDead [1,10,1,2,11,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,1,2,11,17] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead006 : SixAncestorDead [1,10,1,2,11,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,1,2,11,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead007 : SixAncestorDead [1,10,1,3,14,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,1,3,14,7] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead008 : SixAncestorDead [1,10,1,3,14,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,1,3,14,8] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead009 : SixAncestorDead [1,11,3,12,7,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,11,3,12,7,15] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead010 : SixAncestorDead [1,11,3,12,7,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,11,3,12,7,16] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead011 : SixAncestorDead [1,11,3,12,8,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,11,3,12,8,17] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead012 : SixAncestorDead [1,11,3,12,8,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,11,3,12,8,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead013 : SixAncestorDead [1,11,3,13,11,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,11,3,13,11,7] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead014 : SixAncestorDead [1,11,3,13,11,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,11,3,13,11,8] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead015 : SixAncestorDead [1,10,0,0,0,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,0,0,0,17] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead016 : SixAncestorDead [1,10,1,2,10,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,1,2,10,14] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead017 : SixAncestorDead [1,11,3,12,7,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,11,3,12,7,9] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead018 : SixAncestorDead [1,11,3,12,7,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,11,3,12,7,14] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead019 : SixAncestorDead [1,10,0,0,2,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,0,0,2,2] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead020 : SixAncestorDead [3,0,1,0,1,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,1,0,1,16] = [[1,10,0,0,0,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead000

private theorem dead021 : SixAncestorDead [3,0,1,0,1,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,1,0,1,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead022 : SixAncestorDead [3,0,1,0,4,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,1,0,4,1] = [[1,10,0,0,2,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead001

private theorem dead023 : SixAncestorDead [3,0,1,0,4,3] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,1,0,4,3] = [[1,10,0,0,2,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead002

private theorem dead024 : SixAncestorDead [3,0,3,5,1,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,5,1,11] = [[1,10,1,2,10,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead003

private theorem dead025 : SixAncestorDead [3,0,3,5,1,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,5,1,13] = [[1,10,1,2,10,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead004

private theorem dead026 : SixAncestorDead [3,0,3,5,3,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,5,3,16] = [[1,10,1,2,11,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead005

private theorem dead027 : SixAncestorDead [3,0,3,5,3,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,5,3,18] = [[1,10,1,2,11,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead006

private theorem dead028 : SixAncestorDead [3,0,3,7,8,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,7,8,16] = [[1,10,1,3,14,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead007

private theorem dead029 : SixAncestorDead [3,0,3,7,8,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,7,8,18] = [[1,10,1,3,14,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead008

private theorem dead030 : SixAncestorDead [3,2,8,4,16,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,2,8,4,16,10] = [[1,11,3,12,7,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead009

private theorem dead031 : SixAncestorDead [3,2,8,4,16,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,2,8,4,16,12] = [[1,11,3,12,7,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead010

private theorem dead032 : SixAncestorDead [3,2,8,4,18,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,2,8,4,18,15] = [[1,11,3,12,8,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead011

private theorem dead033 : SixAncestorDead [3,2,8,4,18,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,2,8,4,18,17] = [[1,11,3,12,8,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead012

private theorem dead034 : SixAncestorDead [3,2,8,7,3,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,2,8,7,3,16] = [[1,11,3,13,11,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead013

private theorem dead035 : SixAncestorDead [3,2,8,7,3,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,2,8,7,3,18] = [[1,11,3,13,11,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead014

private theorem dead036 : SixAncestorDead [3,0,1,0,1,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,1,0,1,15] = [[1,10,0,0,0,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead015

private theorem dead037 : SixAncestorDead [3,0,1,0,1,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,1,0,1,17] = [[1,10,0,0,0,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead000

private theorem dead038 : SixAncestorDead [3,0,1,0,4,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,1,0,4,0] = [[1,10,0,0,2,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead001

private theorem dead039 : SixAncestorDead [3,0,1,0,4,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,1,0,4,2] = [[1,10,0,0,2,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead002

private theorem dead040 : SixAncestorDead [3,0,3,5,1,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,5,1,10] = [[1,10,1,2,10,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead016

private theorem dead041 : SixAncestorDead [3,0,3,5,1,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,5,1,12] = [[1,10,1,2,10,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead003

private theorem dead042 : SixAncestorDead [3,0,3,5,3,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,5,3,15] = [[1,10,1,2,11,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead005

private theorem dead043 : SixAncestorDead [3,0,3,5,3,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,5,3,17] = [[1,10,1,2,11,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead006

private theorem dead044 : SixAncestorDead [3,0,3,7,8,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,7,8,15] = [[1,10,1,3,14,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead007

private theorem dead045 : SixAncestorDead [3,0,3,7,8,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,7,8,17] = [[1,10,1,3,14,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead008

private theorem dead046 : SixAncestorDead [3,2,8,4,16,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,2,8,4,16,9] = [[1,11,3,12,7,9],[1,11,3,12,7,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead017
    · exact dead018

private theorem dead047 : SixAncestorDead [3,2,8,4,18,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,2,8,4,18,14] = [[1,11,3,12,8,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead011

private theorem dead048 : SixAncestorDead [3,2,8,7,3,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,2,8,7,3,15] = [[1,11,3,13,11,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead013

private theorem dead049 : SixAncestorDead [3,2,8,7,3,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,2,8,7,3,17] = [[1,11,3,13,11,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead014

private theorem dead050 : SixAncestorDead [3,0,1,0,4,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,1,0,4,4] = [[1,10,0,0,2,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead019

private theorem dead051 : SixAncestorDead [3,0,3,5,1,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,3,5,1,14] = [[1,10,1,2,10,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead004

private theorem dead052 : SixAncestorDead [3,2,8,4,16,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,2,8,4,16,11] = [[1,11,3,12,7,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead009

private theorem dead053 : SixAncestorDead [3,2,8,4,16,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,2,8,4,16,13] = [[1,11,3,12,7,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead010

private theorem dead054 : SixAncestorDead [3,2,8,4,18,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,2,8,4,18,16] = [[1,11,3,12,8,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead012

private theorem dead055 : SixAncestorDead [3,2,8,4,18,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,2,8,4,18,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead056 : SixAncestorDead [6,0,2,0,3,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,2,0,3,12] = [[3,0,1,0,1,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead020

private theorem dead057 : SixAncestorDead [6,0,2,0,3,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,2,0,3,17] = [[3,0,1,0,1,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead021

private theorem dead058 : SixAncestorDead [6,0,2,0,8,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,2,0,8,2] = [[3,0,1,0,4,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead022

private theorem dead059 : SixAncestorDead [6,0,2,0,8,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,2,0,8,7] = [[3,0,1,0,4,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead023

private theorem dead060 : SixAncestorDead [6,0,6,10,3,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,10,3,2] = [[3,0,3,5,1,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead024

private theorem dead061 : SixAncestorDead [6,0,6,10,3,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,10,3,7] = [[3,0,3,5,1,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead025

private theorem dead062 : SixAncestorDead [6,0,6,10,7,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,10,7,12] = [[3,0,3,5,3,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead026

private theorem dead063 : SixAncestorDead [6,0,6,10,7,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,10,7,17] = [[3,0,3,5,3,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead027

private theorem dead064 : SixAncestorDead [6,0,6,9,18,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,9,18,2] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead065 : SixAncestorDead [6,0,6,14,17,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,14,17,12] = [[3,0,3,7,8,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead028

private theorem dead066 : SixAncestorDead [6,0,6,9,18,6] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,9,18,6] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead067 : SixAncestorDead [6,0,6,14,17,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,14,17,16] = [[3,0,3,7,8,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead029

private theorem dead068 : SixAncestorDead [6,4,16,9,13,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,9,13,2] = [[3,2,8,4,16,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead030

private theorem dead069 : SixAncestorDead [6,4,16,9,13,6] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,9,13,6] = [[3,2,8,4,16,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead031

private theorem dead070 : SixAncestorDead [6,4,16,9,17,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,9,17,12] = [[3,2,8,4,18,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead032

private theorem dead071 : SixAncestorDead [6,4,16,9,17,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,9,17,16] = [[3,2,8,4,18,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead033

private theorem dead072 : SixAncestorDead [6,4,16,14,7,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,14,7,12] = [[3,2,8,7,3,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead034

private theorem dead073 : SixAncestorDead [6,4,16,14,7,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,14,7,17] = [[3,2,8,7,3,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead035

private theorem dead074 : SixAncestorDead [6,0,2,0,3,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,2,0,3,11] = [[3,0,1,0,1,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead036

private theorem dead075 : SixAncestorDead [6,0,2,0,3,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,2,0,3,15] = [[3,0,1,0,1,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead037

private theorem dead076 : SixAncestorDead [6,0,2,0,8,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,2,0,8,1] = [[3,0,1,0,4,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead038

private theorem dead077 : SixAncestorDead [6,0,2,0,8,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,2,0,8,5] = [[3,0,1,0,4,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead039

private theorem dead078 : SixAncestorDead [6,0,6,10,3,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,10,3,1] = [[3,0,3,5,1,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead040

private theorem dead079 : SixAncestorDead [6,0,6,10,3,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,10,3,5] = [[3,0,3,5,1,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead041

private theorem dead080 : SixAncestorDead [6,0,6,10,7,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,10,7,11] = [[3,0,3,5,3,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead042

private theorem dead081 : SixAncestorDead [6,0,6,10,7,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,10,7,15] = [[3,0,3,5,3,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead043

private theorem dead082 : SixAncestorDead [6,0,6,9,18,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,9,18,0] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead083 : SixAncestorDead [6,0,6,14,17,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,14,17,10] = [[3,0,3,7,8,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead044

private theorem dead084 : SixAncestorDead [6,0,6,9,18,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,9,18,5] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead085 : SixAncestorDead [6,0,6,14,17,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,14,17,15] = [[3,0,3,7,8,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead045

private theorem dead086 : SixAncestorDead [6,4,16,9,13,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,9,13,0] = [[3,2,8,4,16,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead046

private theorem dead087 : SixAncestorDead [6,4,16,9,13,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,9,13,5] = [[3,2,8,4,16,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead031

private theorem dead088 : SixAncestorDead [6,4,16,9,17,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,9,17,10] = [[3,2,8,4,18,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead047

private theorem dead089 : SixAncestorDead [6,4,16,9,17,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,9,17,15] = [[3,2,8,4,18,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead033

private theorem dead090 : SixAncestorDead [6,4,16,14,7,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,14,7,11] = [[3,2,8,7,3,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead048

private theorem dead091 : SixAncestorDead [6,4,16,14,7,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,14,7,15] = [[3,2,8,7,3,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead049

private theorem dead092 : SixAncestorDead [6,0,2,0,3,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,2,0,3,13] = [[3,0,1,0,1,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead020

private theorem dead093 : SixAncestorDead [6,0,2,0,3,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,2,0,3,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead094 : SixAncestorDead [6,0,2,0,8,3] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,2,0,8,3] = [[3,0,1,0,4,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead022

private theorem dead095 : SixAncestorDead [6,0,2,0,8,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,2,0,8,8] = [[3,0,1,0,4,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead050

private theorem dead096 : SixAncestorDead [6,0,6,10,3,3] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,10,3,3] = [[3,0,3,5,1,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead024

private theorem dead097 : SixAncestorDead [6,0,6,10,3,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,10,3,8] = [[3,0,3,5,1,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead051

private theorem dead098 : SixAncestorDead [6,0,6,10,7,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,10,7,13] = [[3,0,3,5,3,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead026

private theorem dead099 : SixAncestorDead [6,0,6,10,7,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,10,7,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead100 : SixAncestorDead [6,0,6,9,18,3] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,9,18,3] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead101 : SixAncestorDead [6,0,6,14,17,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,14,17,13] = [[3,0,3,7,8,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead028

private theorem dead102 : SixAncestorDead [6,0,6,9,18,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,9,18,7] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead103 : SixAncestorDead [6,0,6,14,17,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,14,17,17] = [[3,0,3,7,8,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead029

private theorem dead104 : SixAncestorDead [6,4,16,9,13,3] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,9,13,3] = [[3,2,8,4,16,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead052

private theorem dead105 : SixAncestorDead [6,4,16,9,13,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,9,13,7] = [[3,2,8,4,16,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead053

private theorem dead106 : SixAncestorDead [6,4,16,9,17,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,9,17,13] = [[3,2,8,4,18,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead054

private theorem dead107 : SixAncestorDead [6,4,16,9,17,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,9,17,17] = [[3,2,8,4,18,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead055

private theorem dead108 : SixAncestorDead [6,4,16,14,7,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,14,7,13] = [[3,2,8,7,3,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead034

private theorem dead109 : SixAncestorDead [6,4,16,14,7,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,14,7,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead110 : SixAncestorDead [1,10,7,18,2,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,7,18,2,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead111 : SixAncestorDead [1,11,10,8,0,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,11,10,8,0,9] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead112 : SixAncestorDead [1,11,10,8,0,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,11,10,8,0,14] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead113 : SixAncestorDead [1,11,10,8,0,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,11,10,8,0,17] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead114 : SixAncestorDead [1,11,10,8,0,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,11,10,8,0,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead115 : SixAncestorDead [1,11,11,10,10,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,11,11,10,10,15] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead116 : SixAncestorDead [1,11,11,11,13,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,11,11,11,13,5] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead117 : SixAncestorDead [12,0,4,0,7,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,4,0,7,5] = [[6,0,2,0,3,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead056

private theorem dead118 : SixAncestorDead [12,0,4,0,7,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,4,0,7,14] = [[6,0,2,0,3,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead057

private theorem dead119 : SixAncestorDead [12,0,4,0,16,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,4,0,16,5] = [[6,0,2,0,8,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead058

private theorem dead120 : SixAncestorDead [12,0,4,0,16,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,4,0,16,14] = [[6,0,2,0,8,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead059

private theorem dead121 : SixAncestorDead [12,0,13,0,7,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,0,7,5] = [[6,0,6,10,3,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead060

private theorem dead122 : SixAncestorDead [12,0,13,0,7,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,0,7,14] = [[6,0,6,10,3,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead061

private theorem dead123 : SixAncestorDead [12,0,13,0,16,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,0,16,5] = [[6,0,6,10,7,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead062

private theorem dead124 : SixAncestorDead [12,0,13,0,16,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,0,16,14] = [[6,0,6,10,7,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead063

private theorem dead125 : SixAncestorDead [12,0,13,9,16,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,9,16,5] = [[6,0,6,9,18,2],[6,0,6,14,17,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead064
    · exact dead065

private theorem dead126 : SixAncestorDead [12,0,13,9,16,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,9,16,14] = [[6,0,6,9,18,6],[6,0,6,14,17,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead066
    · exact dead067

private theorem dead127 : SixAncestorDead [12,9,13,0,7,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,0,7,5] = [[6,4,16,9,13,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead068

private theorem dead128 : SixAncestorDead [12,9,13,0,7,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,0,7,14] = [[6,4,16,9,13,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead069

private theorem dead129 : SixAncestorDead [12,9,13,0,16,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,0,16,5] = [[6,4,16,9,17,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead070

private theorem dead130 : SixAncestorDead [12,9,13,0,16,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,0,16,14] = [[6,4,16,9,17,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead071

private theorem dead131 : SixAncestorDead [12,9,13,9,16,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,9,16,5] = [[6,4,16,14,7,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead072

private theorem dead132 : SixAncestorDead [12,9,13,9,16,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,9,16,14] = [[6,4,16,14,7,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead073

private theorem dead133 : SixAncestorDead [1,11,11,11,13,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,11,11,11,13,4] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead134 : SixAncestorDead [1,11,11,11,13,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,11,11,11,13,9] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead135 : SixAncestorDead [12,0,4,0,7,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,4,0,7,2] = [[6,0,2,0,3,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead074

private theorem dead136 : SixAncestorDead [12,0,4,0,7,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,4,0,7,11] = [[6,0,2,0,3,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead075

private theorem dead137 : SixAncestorDead [12,0,4,0,16,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,4,0,16,2] = [[6,0,2,0,8,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead076

private theorem dead138 : SixAncestorDead [12,0,4,0,16,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,4,0,16,11] = [[6,0,2,0,8,5]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead077

private theorem dead139 : SixAncestorDead [12,0,13,0,7,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,0,7,2] = [[6,0,6,10,3,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead078

private theorem dead140 : SixAncestorDead [12,0,13,0,7,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,0,7,11] = [[6,0,6,10,3,5]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead079

private theorem dead141 : SixAncestorDead [12,0,13,0,16,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,0,16,2] = [[6,0,6,10,7,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead080

private theorem dead142 : SixAncestorDead [12,0,13,0,16,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,0,16,11] = [[6,0,6,10,7,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead081

private theorem dead143 : SixAncestorDead [12,0,13,9,16,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,9,16,2] = [[6,0,6,9,18,0],[6,0,6,14,17,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead082
    · exact dead083

private theorem dead144 : SixAncestorDead [12,0,13,9,16,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,9,16,11] = [[6,0,6,9,18,5],[6,0,6,14,17,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead084
    · exact dead085

private theorem dead145 : SixAncestorDead [12,9,13,0,7,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,0,7,2] = [[6,4,16,9,13,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead086

private theorem dead146 : SixAncestorDead [12,9,13,0,7,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,0,7,11] = [[6,4,16,9,13,5]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead087

private theorem dead147 : SixAncestorDead [12,9,13,0,16,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,0,16,2] = [[6,4,16,9,17,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead088

private theorem dead148 : SixAncestorDead [12,9,13,0,16,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,0,16,11] = [[6,4,16,9,17,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead089

private theorem dead149 : SixAncestorDead [12,9,13,9,16,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,9,16,2] = [[6,4,16,14,7,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead090

private theorem dead150 : SixAncestorDead [12,9,13,9,16,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,9,16,11] = [[6,4,16,14,7,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead091

private theorem dead151 : SixAncestorDead [1,11,11,11,13,6] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,11,11,11,13,6] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead152 : SixAncestorDead [12,0,4,0,7,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,4,0,7,7] = [[6,0,2,0,3,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead092

private theorem dead153 : SixAncestorDead [12,0,4,0,7,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,4,0,7,16] = [[6,0,2,0,3,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead093

private theorem dead154 : SixAncestorDead [12,0,4,0,16,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,4,0,16,7] = [[6,0,2,0,8,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead094

private theorem dead155 : SixAncestorDead [12,0,4,0,16,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,4,0,16,16] = [[6,0,2,0,8,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead095

private theorem dead156 : SixAncestorDead [12,0,13,0,7,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,0,7,7] = [[6,0,6,10,3,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead096

private theorem dead157 : SixAncestorDead [12,0,13,0,7,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,0,7,16] = [[6,0,6,10,3,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead097

private theorem dead158 : SixAncestorDead [12,0,13,0,16,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,0,16,7] = [[6,0,6,10,7,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead098

private theorem dead159 : SixAncestorDead [12,0,13,0,16,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,0,16,16] = [[6,0,6,10,7,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead099

private theorem dead160 : SixAncestorDead [12,0,13,9,16,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,9,16,7] = [[6,0,6,9,18,3],[6,0,6,14,17,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead100
    · exact dead101

private theorem dead161 : SixAncestorDead [12,0,13,9,16,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,0,13,9,16,16] = [[6,0,6,9,18,7],[6,0,6,14,17,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead102
    · exact dead103

private theorem dead162 : SixAncestorDead [12,9,13,0,7,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,0,7,7] = [[6,4,16,9,13,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead104

private theorem dead163 : SixAncestorDead [12,9,13,0,7,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,0,7,16] = [[6,4,16,9,13,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead105

private theorem dead164 : SixAncestorDead [12,9,13,0,16,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,0,16,7] = [[6,4,16,9,17,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead106

private theorem dead165 : SixAncestorDead [12,9,13,0,16,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,0,16,16] = [[6,4,16,9,17,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead107

private theorem dead166 : SixAncestorDead [12,9,13,9,16,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,9,16,7] = [[6,4,16,14,7,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead108

private theorem dead167 : SixAncestorDead [12,9,13,9,16,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,9,13,9,16,16] = [[6,4,16,14,7,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead109

private theorem dead168 : SixAncestorDead [1,10,7,18,6,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,7,18,6,8] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead169 : SixAncestorDead [1,10,7,18,6,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,7,18,6,9] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead170 : SixAncestorDead [1,11,10,8,4,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,11,10,8,4,8] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead171 : SixAncestorDead [1,11,10,8,4,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,11,10,8,4,9] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead172 : SixAncestorDead [1,10,4,8,9,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,4,8,9,15] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead173 : SixAncestorDead [1,10,4,8,14,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,4,8,14,14] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead174 : SixAncestorDead [1,10,9,8,4,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,9,8,4,15] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead175 : SixAncestorDead [1,10,8,3,7,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,8,3,7,10] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead176 : SixAncestorDead [1,10,4,8,9,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,4,8,9,16] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead177 : SixAncestorDead [1,10,4,8,14,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,4,8,14,16] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead178 : SixAncestorDead [1,10,9,8,4,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,9,8,4,16] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead179 : SixAncestorDead [1,10,8,3,7,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,8,3,7,11] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead180 : SixAncestorDead [1,10,4,8,15,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,4,8,15,17] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead181 : SixAncestorDead [1,10,9,8,5,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,9,8,5,17] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead182 : SixAncestorDead [1,10,6,18,10,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,6,18,10,7] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead183 : SixAncestorDead [1,10,8,3,8,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,8,3,8,12] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead184 : SixAncestorDead [1,10,4,8,15,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,4,8,15,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead185 : SixAncestorDead [1,10,6,18,10,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,6,18,10,8] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead186 : SixAncestorDead [1,10,8,3,8,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,8,3,8,13] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead187 : SixAncestorDead [1,10,4,8,15,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,4,8,15,0] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead188 : SixAncestorDead [1,10,9,8,5,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,9,8,5,0] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead189 : SixAncestorDead [1,10,6,18,9,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,6,18,9,10] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead190 : SixAncestorDead [1,10,8,3,7,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,8,3,7,15] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead191 : SixAncestorDead [1,10,4,8,15,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,4,8,15,1] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead192 : SixAncestorDead [1,10,9,8,5,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,9,8,5,1] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead193 : SixAncestorDead [1,10,6,18,9,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,6,18,9,11] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead194 : SixAncestorDead [1,10,8,3,7,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,8,3,7,16] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead195 : SixAncestorDead [1,10,4,8,16,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,4,8,16,2] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead196 : SixAncestorDead [1,10,9,8,6,3] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,9,8,6,3] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead197 : SixAncestorDead [1,10,6,18,10,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,6,18,10,13] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead198 : SixAncestorDead [1,10,8,3,8,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,8,3,8,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead199 : SixAncestorDead [1,10,4,8,16,3] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,4,8,16,3] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead200 : SixAncestorDead [1,10,9,8,6,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,9,8,6,4] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead201 : SixAncestorDead [1,10,6,18,10,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,6,18,10,14] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead202 : SixAncestorDead [1,10,8,3,7,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,10,8,3,7,17] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead203 : SixAncestorDead [3,0,16,16,6,17] := by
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

private theorem dead204 : SixAncestorDead [3,0,16,18,11,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,16,18,11,14] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead205 : SixAncestorDead [3,0,16,18,11,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,16,18,11,16] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead206 : SixAncestorDead [3,3,1,17,1,9] := by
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

private theorem dead207 : SixAncestorDead [3,3,1,17,1,14] := by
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

private theorem dead208 : SixAncestorDead [3,3,1,17,1,17] := by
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

private theorem dead209 : SixAncestorDead [3,3,4,2,2,12] := by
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

private theorem dead210 : SixAncestorDead [3,3,4,4,7,12] := by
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

private theorem dead211 : SixAncestorDead [3,3,4,4,7,9] := by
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

private theorem dead212 : SixAncestorDead [3,3,4,4,7,14] := by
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

private theorem dead213 : SixAncestorDead [3,0,16,16,13,16] := by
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

private theorem dead214 : SixAncestorDead [3,0,16,16,13,18] := by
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

private theorem dead215 : SixAncestorDead [3,3,1,17,8,16] := by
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

private theorem dead216 : SixAncestorDead [3,3,1,17,8,18] := by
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

private theorem dead217 : SixAncestorDead [3,0,9,17,9,10] := by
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

private theorem dead218 : SixAncestorDead [3,0,17,6,15,0] := by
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

private theorem dead219 : SixAncestorDead [3,0,9,17,9,13] := by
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

private theorem dead220 : SixAncestorDead [3,0,17,6,15,2] := by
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

private theorem dead221 : SixAncestorDead [3,0,9,17,11,15] := by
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

private theorem dead222 : SixAncestorDead [3,0,14,17,1,16] := by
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

private theorem dead223 : SixAncestorDead [3,0,17,6,17,5] := by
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

private theorem dead224 : SixAncestorDead [3,0,9,17,11,18] := by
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

private theorem dead225 : SixAncestorDead [3,0,14,17,1,18] := by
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

private theorem dead226 : SixAncestorDead [3,0,17,6,17,7] := by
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

private theorem dead227 : SixAncestorDead [3,0,9,17,10,1] := by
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

private theorem dead228 : SixAncestorDead [3,0,14,17,0,2] := by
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

private theorem dead229 : SixAncestorDead [3,0,17,6,15,11] := by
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

private theorem dead230 : SixAncestorDead [3,0,9,17,10,3] := by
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

private theorem dead231 : SixAncestorDead [3,0,14,17,0,4] := by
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

private theorem dead232 : SixAncestorDead [3,0,17,6,15,13] := by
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

private theorem dead233 : SixAncestorDead [3,0,9,17,12,6] := by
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

private theorem dead234 : SixAncestorDead [3,0,14,17,2,7] := by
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

private theorem dead235 : SixAncestorDead [3,0,17,6,17,16] := by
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

private theorem dead236 : SixAncestorDead [3,0,9,17,12,8] := by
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

private theorem dead237 : SixAncestorDead [3,0,14,17,2,9] := by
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

private theorem dead238 : SixAncestorDead [3,0,17,6,17,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,0,17,6,17,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead239 : SixAncestorDead [3,0,17,6,15,14] := by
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

private theorem dead240 : SixAncestorDead [6,1,13,13,14,14] := by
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

private theorem dead241 : SixAncestorDead [6,1,13,18,4,9] := by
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

private theorem dead242 : SixAncestorDead [6,1,13,18,4,14] := by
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

private theorem dead243 : SixAncestorDead [6,1,18,3,15,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,1,18,3,15,4] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead244 : SixAncestorDead [6,1,18,3,15,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,1,18,3,15,9] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead245 : SixAncestorDead [6,1,18,8,5,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,1,18,8,5,4] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead246 : SixAncestorDead [6,6,3,14,4,9] := by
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

private theorem dead247 : SixAncestorDead [6,6,3,14,4,14] := by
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

private theorem dead248 : SixAncestorDead [6,6,3,18,14,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,6,3,18,14,14] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead249 : SixAncestorDead [6,6,8,4,5,4] := by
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

private theorem dead250 : SixAncestorDead [6,6,8,8,15,4] := by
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

private theorem dead251 : SixAncestorDead [6,6,8,8,15,9] := by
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

private theorem dead252 : SixAncestorDead [6,1,13,14,8,13] := by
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

private theorem dead253 : SixAncestorDead [6,1,13,14,8,18] := by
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

private theorem dead254 : SixAncestorDead [6,6,3,14,18,13] := by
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

private theorem dead255 : SixAncestorDead [6,6,3,14,18,17] := by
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

private theorem dead256 : SixAncestorDead [6,6,3,14,18,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,6,3,14,18,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead257 : SixAncestorDead [6,1,9,15,0,2] := by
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

private theorem dead258 : SixAncestorDead [6,1,14,14,10,2] := by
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

private theorem dead259 : SixAncestorDead [6,1,9,15,0,7] := by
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

private theorem dead260 : SixAncestorDead [6,1,14,14,10,6] := by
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

private theorem dead261 : SixAncestorDead [6,1,9,15,4,12] := by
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

private theorem dead262 : SixAncestorDead [6,1,14,14,14,12] := by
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

private theorem dead263 : SixAncestorDead [6,1,9,15,4,17] := by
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

private theorem dead264 : SixAncestorDead [6,1,14,14,14,16] := by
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

private theorem dead265 : SixAncestorDead [6,1,9,15,1,4] := by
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

private theorem dead266 : SixAncestorDead [6,1,14,14,11,3] := by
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

private theorem dead267 : SixAncestorDead [6,1,9,15,1,8] := by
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

private theorem dead268 : SixAncestorDead [6,1,14,14,11,8] := by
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

private theorem dead269 : SixAncestorDead [6,1,9,15,5,14] := by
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

private theorem dead270 : SixAncestorDead [6,1,14,14,15,13] := by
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

private theorem dead271 : SixAncestorDead [6,1,9,15,5,18] := by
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

private theorem dead272 : SixAncestorDead [6,1,14,14,15,18] := by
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

private theorem dead273 : SixAncestorDead [6,1,14,14,11,4] := by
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

private theorem dead274 : SixAncestorDead [6,1,14,14,11,9] := by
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

private theorem dead275 : SixAncestorDead [1,13,4,17,10,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,13,4,17,10,5] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead276 : SixAncestorDead [1,13,4,17,11,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,13,4,17,11,10] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead277 : SixAncestorDead [12,3,7,8,10,9] := by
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

private theorem dead278 : SixAncestorDead [12,3,7,17,10,9] := by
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

private theorem dead279 : SixAncestorDead [12,3,16,8,10,9] := by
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

private theorem dead280 : SixAncestorDead [12,3,16,17,10,9] := by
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

private theorem dead281 : SixAncestorDead [12,12,7,8,10,9] := by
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

private theorem dead282 : SixAncestorDead [12,12,7,17,10,9] := by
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

private theorem dead283 : SixAncestorDead [12,12,16,8,10,9] := by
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

private theorem dead284 : SixAncestorDead [12,12,16,17,10,9] := by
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

private theorem dead285 : SixAncestorDead [1,13,4,17,11,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,13,4,17,11,7] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead286 : SixAncestorDead [1,13,4,17,11,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,13,4,17,11,8] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead287 : SixAncestorDead [1,13,4,18,13,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,13,4,18,13,17] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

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

private theorem dead292 : SixAncestorDead [1,13,4,18,13,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,13,4,18,13,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead293 : SixAncestorDead [12,3,7,9,18,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,3,7,9,18,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead294 : SixAncestorDead [12,12,7,9,18,18] := by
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

private theorem dead295 : SixAncestorDead [1,13,6,0,1,3] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,13,6,0,1,3] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead296 : SixAncestorDead [12,3,9,10,1,5] := by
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

private theorem dead297 : SixAncestorDead [12,3,9,10,1,14] := by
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

private theorem dead298 : SixAncestorDead [12,3,9,10,10,5] := by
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

private theorem dead299 : SixAncestorDead [12,3,9,10,10,14] := by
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

private theorem dead300 : SixAncestorDead [1,13,6,0,2,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,13,6,0,2,5] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead301 : SixAncestorDead [12,3,9,10,3,8] := by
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

private theorem dead302 : SixAncestorDead [12,3,9,10,3,17] := by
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

private theorem dead303 : SixAncestorDead [12,3,9,10,12,8] := by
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

private theorem dead304 : SixAncestorDead [12,3,9,10,12,17] := by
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

private theorem dead305 : SixAncestorDead [1,13,6,0,2,6] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,13,6,0,2,6] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead306 : SixAncestorDead [12,3,9,10,3,9] := by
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

private theorem dead307 : SixAncestorDead [1,14,7,7,8,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,14,7,7,8,5] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead308 : SixAncestorDead [1,14,7,7,9,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,14,7,7,9,7] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead309 : SixAncestorDead [1,14,7,7,9,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,14,7,7,9,8] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead310 : SixAncestorDead [1,14,7,8,11,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,14,7,8,11,17] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead311 : SixAncestorDead [1,14,7,8,11,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,14,7,8,11,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead312 : SixAncestorDead [1,14,8,11,1,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,14,8,11,1,15] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead313 : SixAncestorDead [1,14,8,11,1,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,14,8,11,1,16] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead314 : SixAncestorDead [3,6,10,15,1,11] := by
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

private theorem dead315 : SixAncestorDead [3,6,10,15,4,1] := by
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

private theorem dead316 : SixAncestorDead [3,6,10,15,9,0] := by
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

private theorem dead317 : SixAncestorDead [3,6,10,15,3,16] := by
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

private theorem dead318 : SixAncestorDead [3,6,10,15,3,18] := by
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

private theorem dead319 : SixAncestorDead [3,6,10,17,8,16] := by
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

private theorem dead334 : SixAncestorDead [6,13,1,11,8,12] := by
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

private theorem dead335 : SixAncestorDead [6,13,1,11,8,17] := by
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

private theorem dead336 : SixAncestorDead [6,13,1,15,18,12] := by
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

private theorem dead337 : SixAncestorDead [6,13,1,15,18,16] := by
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

private theorem dead338 : SixAncestorDead [6,13,6,1,4,12] := by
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

private theorem dead339 : SixAncestorDead [6,13,6,1,9,2] := by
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

private theorem dead340 : SixAncestorDead [6,13,6,1,9,7] := by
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

private theorem dead341 : SixAncestorDead [6,17,11,10,14,2] := by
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

private theorem dead342 : SixAncestorDead [6,17,11,10,18,12] := by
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

private theorem dead343 : SixAncestorDead [6,17,11,10,18,16] := by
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

private theorem dead344 : SixAncestorDead [6,17,11,15,8,12] := by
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

private theorem dead345 : SixAncestorDead [6,17,11,15,8,17] := by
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

private theorem dead346 : SixAncestorDead [6,17,16,0,9,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,16,0,9,12] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead347 : SixAncestorDead [6,17,16,0,14,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,16,0,14,12] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead348 : SixAncestorDead [6,17,16,5,9,2] := by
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

private theorem dead349 : SixAncestorDead [6,17,16,5,9,7] := by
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

private theorem dead350 : SixAncestorDead [2,5,5,3,5,17] := by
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

private theorem dead351 : SixAncestorDead [13,6,4,2,9,5] := by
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

private theorem dead373 : SixAncestorDead [18,2,3,8,8,0] := by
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

def lowFourthRows : List (List Nat) :=
  [[1,10,0,0,0,18],
   [1,10,0,0,2,0],
   [1,10,0,0,2,1],
   [1,10,1,2,10,15],
   [1,10,1,2,10,16],
   [1,10,1,2,11,17],
   [1,10,1,2,11,18],
   [1,10,1,3,14,7],
   [1,10,1,3,14,8],
   [1,11,3,12,7,15],
   [1,11,3,12,7,16],
   [1,11,3,12,8,17],
   [1,11,3,12,8,18],
   [1,11,3,13,11,7],
   [1,11,3,13,11,8],
   [1,10,0,0,0,17],
   [1,10,1,2,10,14],
   [1,11,3,12,7,9],
   [1,11,3,12,7,14],
   [1,10,0,0,2,2],
   [3,0,1,0,1,16],
   [3,0,1,0,1,18],
   [3,0,1,0,4,1],
   [3,0,1,0,4,3],
   [3,0,3,5,1,11],
   [3,0,3,5,1,13],
   [3,0,3,5,3,16],
   [3,0,3,5,3,18],
   [3,0,3,7,8,16],
   [3,0,3,7,8,18],
   [3,2,8,4,16,10],
   [3,2,8,4,16,12],
   [3,2,8,4,18,15],
   [3,2,8,4,18,17],
   [3,2,8,7,3,16],
   [3,2,8,7,3,18],
   [3,0,1,0,1,15],
   [3,0,1,0,1,17],
   [3,0,1,0,4,0],
   [3,0,1,0,4,2],
   [3,0,3,5,1,10],
   [3,0,3,5,1,12],
   [3,0,3,5,3,15],
   [3,0,3,5,3,17],
   [3,0,3,7,8,15],
   [3,0,3,7,8,17],
   [3,2,8,4,16,9],
   [3,2,8,4,18,14],
   [3,2,8,7,3,15],
   [3,2,8,7,3,17],
   [3,0,1,0,4,4],
   [3,0,3,5,1,14],
   [3,2,8,4,16,11],
   [3,2,8,4,16,13],
   [3,2,8,4,18,16],
   [3,2,8,4,18,18],
   [6,0,2,0,3,12],
   [6,0,2,0,3,17],
   [6,0,2,0,8,2],
   [6,0,2,0,8,7],
   [6,0,6,10,3,2],
   [6,0,6,10,3,7],
   [6,0,6,10,7,12],
   [6,0,6,10,7,17],
   [6,0,6,9,18,2],
   [6,0,6,14,17,12],
   [6,0,6,9,18,6],
   [6,0,6,14,17,16],
   [6,4,16,9,13,2],
   [6,4,16,9,13,6],
   [6,4,16,9,17,12],
   [6,4,16,9,17,16],
   [6,4,16,14,7,12],
   [6,4,16,14,7,17],
   [6,0,2,0,3,11],
   [6,0,2,0,3,15],
   [6,0,2,0,8,1],
   [6,0,2,0,8,5],
   [6,0,6,10,3,1],
   [6,0,6,10,3,5],
   [6,0,6,10,7,11],
   [6,0,6,10,7,15],
   [6,0,6,9,18,0],
   [6,0,6,14,17,10],
   [6,0,6,9,18,5],
   [6,0,6,14,17,15],
   [6,4,16,9,13,0],
   [6,4,16,9,13,5],
   [6,4,16,9,17,10],
   [6,4,16,9,17,15],
   [6,4,16,14,7,11],
   [6,4,16,14,7,15],
   [6,0,2,0,3,13],
   [6,0,2,0,3,18],
   [6,0,2,0,8,3],
   [6,0,2,0,8,8],
   [6,0,6,10,3,3],
   [6,0,6,10,3,8],
   [6,0,6,10,7,13],
   [6,0,6,10,7,18],
   [6,0,6,9,18,3],
   [6,0,6,14,17,13],
   [6,0,6,9,18,7],
   [6,0,6,14,17,17],
   [6,4,16,9,13,3],
   [6,4,16,9,13,7],
   [6,4,16,9,17,13],
   [6,4,16,9,17,17],
   [6,4,16,14,7,13],
   [6,4,16,14,7,18],
   [1,10,7,18,2,18],
   [1,11,10,8,0,9],
   [1,11,10,8,0,14],
   [1,11,10,8,0,17],
   [1,11,10,8,0,18],
   [1,11,11,10,10,15],
   [1,11,11,11,13,5],
   [12,0,4,0,7,5],
   [12,0,4,0,7,14],
   [12,0,4,0,16,5],
   [12,0,4,0,16,14],
   [12,0,13,0,7,5],
   [12,0,13,0,7,14],
   [12,0,13,0,16,5],
   [12,0,13,0,16,14],
   [12,0,13,9,16,5],
   [12,0,13,9,16,14],
   [12,9,13,0,7,5],
   [12,9,13,0,7,14],
   [12,9,13,0,16,5],
   [12,9,13,0,16,14],
   [12,9,13,9,16,5],
   [12,9,13,9,16,14],
   [1,11,11,11,13,4],
   [1,11,11,11,13,9],
   [12,0,4,0,7,2],
   [12,0,4,0,7,11],
   [12,0,4,0,16,2],
   [12,0,4,0,16,11],
   [12,0,13,0,7,2],
   [12,0,13,0,7,11],
   [12,0,13,0,16,2],
   [12,0,13,0,16,11],
   [12,0,13,9,16,2],
   [12,0,13,9,16,11],
   [12,9,13,0,7,2],
   [12,9,13,0,7,11],
   [12,9,13,0,16,2],
   [12,9,13,0,16,11],
   [12,9,13,9,16,2],
   [12,9,13,9,16,11],
   [1,11,11,11,13,6],
   [12,0,4,0,7,7],
   [12,0,4,0,7,16],
   [12,0,4,0,16,7],
   [12,0,4,0,16,16],
   [12,0,13,0,7,7],
   [12,0,13,0,7,16],
   [12,0,13,0,16,7],
   [12,0,13,0,16,16],
   [12,0,13,9,16,7],
   [12,0,13,9,16,16],
   [12,9,13,0,7,7],
   [12,9,13,0,7,16],
   [12,9,13,0,16,7],
   [12,9,13,0,16,16],
   [12,9,13,9,16,7],
   [12,9,13,9,16,16],
   [1,10,7,18,6,8],
   [1,10,7,18,6,9],
   [1,11,10,8,4,8],
   [1,11,10,8,4,9],
   [1,10,4,8,9,15],
   [1,10,4,8,14,14],
   [1,10,9,8,4,15],
   [1,10,8,3,7,10],
   [1,10,4,8,9,16],
   [1,10,4,8,14,16],
   [1,10,9,8,4,16],
   [1,10,8,3,7,11],
   [1,10,4,8,15,17],
   [1,10,9,8,5,17],
   [1,10,6,18,10,7],
   [1,10,8,3,8,12],
   [1,10,4,8,15,18],
   [1,10,6,18,10,8],
   [1,10,8,3,8,13],
   [1,10,4,8,15,0],
   [1,10,9,8,5,0],
   [1,10,6,18,9,10],
   [1,10,8,3,7,15],
   [1,10,4,8,15,1],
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
   [3,0,17,6,17,5],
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
   [6,6,3,14,18,17],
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
   [1,13,4,18,13,17],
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
   [3,6,10,17,8,16],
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
   [13,6,4,2,9,5],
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
   [18,2,3,8,8,0]]

theorem low_fourth_graph_dead :
    ∀ p : List Nat, p ∈ lowFourthRows → SixAncestorDead p := by
  intro p hp
  simp only [lowFourthRows,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dead000
  · exact dead001
  · exact dead002
  · exact dead003
  · exact dead004
  · exact dead005
  · exact dead006
  · exact dead007
  · exact dead008
  · exact dead009
  · exact dead010
  · exact dead011
  · exact dead012
  · exact dead013
  · exact dead014
  · exact dead015
  · exact dead016
  · exact dead017
  · exact dead018
  · exact dead019
  · exact dead020
  · exact dead021
  · exact dead022
  · exact dead023
  · exact dead024
  · exact dead025
  · exact dead026
  · exact dead027
  · exact dead028
  · exact dead029
  · exact dead030
  · exact dead031
  · exact dead032
  · exact dead033
  · exact dead034
  · exact dead035
  · exact dead036
  · exact dead037
  · exact dead038
  · exact dead039
  · exact dead040
  · exact dead041
  · exact dead042
  · exact dead043
  · exact dead044
  · exact dead045
  · exact dead046
  · exact dead047
  · exact dead048
  · exact dead049
  · exact dead050
  · exact dead051
  · exact dead052
  · exact dead053
  · exact dead054
  · exact dead055
  · exact dead056
  · exact dead057
  · exact dead058
  · exact dead059
  · exact dead060
  · exact dead061
  · exact dead062
  · exact dead063
  · exact dead064
  · exact dead065
  · exact dead066
  · exact dead067
  · exact dead068
  · exact dead069
  · exact dead070
  · exact dead071
  · exact dead072
  · exact dead073
  · exact dead074
  · exact dead075
  · exact dead076
  · exact dead077
  · exact dead078
  · exact dead079
  · exact dead080
  · exact dead081
  · exact dead082
  · exact dead083
  · exact dead084
  · exact dead085
  · exact dead086
  · exact dead087
  · exact dead088
  · exact dead089
  · exact dead090
  · exact dead091
  · exact dead092
  · exact dead093
  · exact dead094
  · exact dead095
  · exact dead096
  · exact dead097
  · exact dead098
  · exact dead099
  · exact dead100
  · exact dead101
  · exact dead102
  · exact dead103
  · exact dead104
  · exact dead105
  · exact dead106
  · exact dead107
  · exact dead108
  · exact dead109
  · exact dead110
  · exact dead111
  · exact dead112
  · exact dead113
  · exact dead114
  · exact dead115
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
  · exact dead168
  · exact dead169
  · exact dead170
  · exact dead171
  · exact dead172
  · exact dead173
  · exact dead174
  · exact dead175
  · exact dead176
  · exact dead177
  · exact dead178
  · exact dead179
  · exact dead180
  · exact dead181
  · exact dead182
  · exact dead183
  · exact dead184
  · exact dead185
  · exact dead186
  · exact dead187
  · exact dead188
  · exact dead189
  · exact dead190
  · exact dead191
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

theorem low_fourth_ancestor_certificate : SixAncestorDead [18,2,3,8,8,0] := by
  exact dead373

#print axioms low_fourth_graph_dead
#print axioms low_fourth_ancestor_certificate

end Actual196SourceNineE8LowFourthCertificate
