import P196.Actual196C2BOneTerminalAOneSavedRows01
import P196.Actual196C2BOneTerminalAOneSavedRows00
import P196.Actual196C2BOneTerminalAOneSavedRows06
import P196.Actual196C2BOneTerminalAOneSavedRows02
import P196.Actual196C2BOneTerminalAOneSavedRows07
import P196.Actual196C2BOneTerminalAOneSavedRows03
import P196.Actual196SourceNineE8HighFourthCertificate

/-!
Two new terminal a=1 roots have complete saved predecessor trees.
Every edge is supplied by a saved-row proof. The accepted SixAncestorDead
framework and actual ancestry induction are reused unchanged.
-/
namespace Actual196C2BOneTerminalAOneHighTailCertificate

open SevenColumn Actual196SourceNineE8HighFourthCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem dead000 : SixAncestorDead [1,6,11,4,9,6] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,6,11,4,9,6] = [] :=
      Actual196C2BOneTerminalAOneSavedRows01.rows_01.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead001 : SixAncestorDead [1,6,11,9,8,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,6,11,9,8,16] = [] :=
      Actual196C2BOneTerminalAOneSavedRows01.rows_01.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead002 : SixAncestorDead [2,13,2,9,18,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,13,2,9,18,12] = [[1,6,11,4,9,6],[1,6,11,9,8,16]] :=
      Actual196C2BOneTerminalAOneSavedRows00.rows_03.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact dead000
    · exact dead001

private theorem dead003 : SixAncestorDead [2,13,2,14,18,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,13,2,14,18,2] = [] :=
      Actual196C2BOneTerminalAOneSavedRows00.rows_03.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead004 : SixAncestorDead [5,6,6,9,17,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,6,6,9,17,5] = [[2,13,2,9,18,12],[2,13,2,14,18,2]] :=
      Actual196C2BOneTerminalAOneSavedRows00.rows_01.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact dead002
    · exact dead003

private theorem dead005 : SixAncestorDead [1,6,11,8,3,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,6,11,8,3,18] = [] :=
      Actual196C2BOneTerminalAOneSavedRows01.rows_01.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead006 : SixAncestorDead [2,13,2,17,7,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,13,2,17,7,17] = [[1,6,11,8,3,18]] :=
      Actual196C2BOneTerminalAOneSavedRows00.rows_03.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead005

private theorem dead007 : SixAncestorDead [1,15,2,8,10,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,15,2,8,10,10] = [] :=
      Actual196C2BOneTerminalAOneSavedRows06.rows_00.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead008 : SixAncestorDead [3,10,5,17,1,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,10,5,17,1,2] = [[1,15,2,8,10,10]] :=
      Actual196C2BOneTerminalAOneSavedRows02.rows_03.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead007

private theorem dead009 : SixAncestorDead [7,0,12,14,3,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,0,12,14,3,4] = [[3,10,5,17,1,2]] :=
      Actual196C2BOneTerminalAOneSavedRows01.rows_01.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead008

private theorem dead010 : SixAncestorDead [14,1,5,9,7,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,1,5,9,7,8] = [[7,0,12,14,3,4]] :=
      Actual196C2BOneTerminalAOneSavedRows00.rows_03.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead009

private theorem dead011 : SixAncestorDead [1,15,2,8,10,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,15,2,8,10,11] = [] :=
      Actual196C2BOneTerminalAOneSavedRows06.rows_00.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead012 : SixAncestorDead [3,10,5,17,1,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,10,5,17,1,4] = [[1,15,2,8,10,11]] :=
      Actual196C2BOneTerminalAOneSavedRows02.rows_03.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead011

private theorem dead013 : SixAncestorDead [7,0,12,14,3,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,0,12,14,3,8] = [[3,10,5,17,1,4]] :=
      Actual196C2BOneTerminalAOneSavedRows01.rows_01.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead012

private theorem dead014 : SixAncestorDead [14,1,5,9,7,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,1,5,9,7,17] = [[7,0,12,14,3,8]] :=
      Actual196C2BOneTerminalAOneSavedRows00.rows_03.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead013

private theorem dead015 : SixAncestorDead [7,0,12,18,13,3] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,0,12,18,13,3] = [] :=
      Actual196C2BOneTerminalAOneSavedRows01.rows_01.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead016 : SixAncestorDead [14,1,5,18,7,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,1,5,18,7,8] = [[7,0,12,18,13,3]] :=
      Actual196C2BOneTerminalAOneSavedRows00.rows_03.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead015

private theorem dead017 : SixAncestorDead [7,0,12,18,13,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,0,12,18,13,8] = [] :=
      Actual196C2BOneTerminalAOneSavedRows01.rows_01.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead018 : SixAncestorDead [14,1,5,18,7,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,1,5,18,7,17] = [[7,0,12,18,13,8]] :=
      Actual196C2BOneTerminalAOneSavedRows00.rows_03.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead017

private theorem dead019 : SixAncestorDead [7,0,12,18,17,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,0,12,18,17,13] = [] :=
      Actual196C2BOneTerminalAOneSavedRows01.rows_01.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead020 : SixAncestorDead [14,1,5,18,16,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,1,5,18,16,8] = [[7,0,12,18,17,13]] :=
      Actual196C2BOneTerminalAOneSavedRows00.rows_03.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead019

private theorem dead021 : SixAncestorDead [7,0,12,18,17,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,0,12,18,17,18] = [] :=
      Actual196C2BOneTerminalAOneSavedRows01.rows_01.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead022 : SixAncestorDead [14,1,5,18,16,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,1,5,18,16,17] = [[7,0,12,18,17,18]] :=
      Actual196C2BOneTerminalAOneSavedRows00.rows_03.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead021

private theorem dead023 : SixAncestorDead [1,15,3,12,2,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,15,3,12,2,18] = [] :=
      Actual196C2BOneTerminalAOneSavedRows06.rows_00.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead024 : SixAncestorDead [3,10,8,4,6,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,10,8,4,6,16] = [[1,15,3,12,2,18]] :=
      Actual196C2BOneTerminalAOneSavedRows02.rows_03.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead023

private theorem dead025 : SixAncestorDead [7,0,17,8,13,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,0,17,8,13,13] = [[3,10,8,4,6,16]] :=
      Actual196C2BOneTerminalAOneSavedRows01.rows_01.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead024

private theorem dead026 : SixAncestorDead [14,1,14,18,7,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,1,14,18,7,8] = [[7,0,17,8,13,13]] :=
      Actual196C2BOneTerminalAOneSavedRows00.rows_03.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead025

private theorem dead027 : SixAncestorDead [7,0,17,8,13,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,0,17,8,13,18] = [] :=
      Actual196C2BOneTerminalAOneSavedRows01.rows_01.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead028 : SixAncestorDead [14,1,14,18,7,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,1,14,18,7,17] = [[7,0,17,8,13,18]] :=
      Actual196C2BOneTerminalAOneSavedRows00.rows_03.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead027

private theorem dead029 : SixAncestorDead [1,15,3,12,4,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,15,3,12,4,0] = [] :=
      Actual196C2BOneTerminalAOneSavedRows06.rows_00.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead030 : SixAncestorDead [1,15,3,12,9,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,15,3,12,9,0] = [] :=
      Actual196C2BOneTerminalAOneSavedRows06.rows_00.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead031 : SixAncestorDead [3,10,8,4,9,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,10,8,4,9,1] = [[1,15,3,12,4,0],[1,15,3,12,9,0]] :=
      Actual196C2BOneTerminalAOneSavedRows02.rows_03.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact dead029
    · exact dead030

private theorem dead032 : SixAncestorDead [7,0,17,8,18,3] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,0,17,8,18,3] = [[3,10,8,4,9,1]] :=
      Actual196C2BOneTerminalAOneSavedRows01.rows_01.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead031

private theorem dead033 : SixAncestorDead [14,1,14,18,16,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,1,14,18,16,8] = [[7,0,17,8,18,3]] :=
      Actual196C2BOneTerminalAOneSavedRows00.rows_03.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead032

private theorem dead034 : SixAncestorDead [1,15,3,12,4,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,15,3,12,4,2] = [] :=
      Actual196C2BOneTerminalAOneSavedRows06.rows_01.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead035 : SixAncestorDead [1,15,3,12,9,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,15,3,12,9,1] = [] :=
      Actual196C2BOneTerminalAOneSavedRows06.rows_01.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead036 : SixAncestorDead [3,10,8,4,9,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,10,8,4,9,4] = [[1,15,3,12,4,2],[1,15,3,12,9,1]] :=
      Actual196C2BOneTerminalAOneSavedRows02.rows_03.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact dead034
    · exact dead035

private theorem dead037 : SixAncestorDead [7,0,17,8,18,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,0,17,8,18,8] = [[3,10,8,4,9,4]] :=
      Actual196C2BOneTerminalAOneSavedRows01.rows_02.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead036

private theorem dead038 : SixAncestorDead [14,1,14,18,16,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,1,14,18,16,17] = [[7,0,17,8,18,8]] :=
      Actual196C2BOneTerminalAOneSavedRows00.rows_03.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead037

private theorem dead039 : SixAncestorDead [1,16,4,17,2,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,16,4,17,2,13] = [] :=
      Actual196C2BOneTerminalAOneSavedRows06.rows_00.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead040 : SixAncestorDead [3,12,10,14,6,6] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,12,10,14,6,6] = [[1,16,4,17,2,13]] :=
      Actual196C2BOneTerminalAOneSavedRows02.rows_03.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead039

private theorem dead041 : SixAncestorDead [7,5,2,9,13,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,5,2,9,13,13] = [[3,12,10,14,6,6]] :=
      Actual196C2BOneTerminalAOneSavedRows01.rows_02.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead040

private theorem dead042 : SixAncestorDead [1,16,4,18,7,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,16,4,18,7,10] = [] :=
      Actual196C2BOneTerminalAOneSavedRows06.rows_00.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead043 : SixAncestorDead [3,12,10,16,16,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,12,10,16,16,1] = [[1,16,4,18,7,10]] :=
      Actual196C2BOneTerminalAOneSavedRows02.rows_03.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead042

private theorem dead044 : SixAncestorDead [7,5,2,14,13,3] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,5,2,14,13,3] = [[3,12,10,16,16,1]] :=
      Actual196C2BOneTerminalAOneSavedRows01.rows_02.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead043

private theorem dead045 : SixAncestorDead [14,10,5,9,7,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,10,5,9,7,8] = [[7,5,2,9,13,13],[7,5,2,14,13,3]] :=
      Actual196C2BOneTerminalAOneSavedRows00.rows_03.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact dead041
    · exact dead044

private theorem dead046 : SixAncestorDead [1,16,4,17,2,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,16,4,17,2,9] = [] :=
      Actual196C2BOneTerminalAOneSavedRows06.rows_01.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead047 : SixAncestorDead [1,16,4,17,2,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,16,4,17,2,14] = [] :=
      Actual196C2BOneTerminalAOneSavedRows06.rows_01.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead048 : SixAncestorDead [3,12,10,14,6,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,12,10,14,6,9] = [[1,16,4,17,2,9],[1,16,4,17,2,14]] :=
      Actual196C2BOneTerminalAOneSavedRows02.rows_03.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact dead046
    · exact dead047

private theorem dead049 : SixAncestorDead [7,5,2,9,13,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,5,2,9,13,18] = [[3,12,10,14,6,9]] :=
      Actual196C2BOneTerminalAOneSavedRows01.rows_02.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead048

private theorem dead050 : SixAncestorDead [1,16,4,18,7,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,16,4,18,7,11] = [] :=
      Actual196C2BOneTerminalAOneSavedRows06.rows_00.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead051 : SixAncestorDead [3,12,10,16,16,3] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,12,10,16,16,3] = [[1,16,4,18,7,11]] :=
      Actual196C2BOneTerminalAOneSavedRows02.rows_03.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead050

private theorem dead052 : SixAncestorDead [7,5,2,14,13,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,5,2,14,13,8] = [[3,12,10,16,16,3]] :=
      Actual196C2BOneTerminalAOneSavedRows01.rows_02.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead051

private theorem dead053 : SixAncestorDead [14,10,5,9,7,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,10,5,9,7,17] = [[7,5,2,9,13,18],[7,5,2,14,13,8]] :=
      Actual196C2BOneTerminalAOneSavedRows00.rows_03.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact dead049
    · exact dead052

private theorem dead054 : SixAncestorDead [14,10,5,18,7,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,10,5,18,7,8] = [] :=
      Actual196C2BOneTerminalAOneSavedRows00.rows_03.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead055 : SixAncestorDead [14,10,5,18,7,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,10,5,18,7,17] = [] :=
      Actual196C2BOneTerminalAOneSavedRows00.rows_03.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead056 : SixAncestorDead [14,10,5,18,16,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,10,5,18,16,8] = [] :=
      Actual196C2BOneTerminalAOneSavedRows00.rows_03.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead057 : SixAncestorDead [14,10,5,18,16,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,10,5,18,16,17] = [] :=
      Actual196C2BOneTerminalAOneSavedRows00.rows_03.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead058 : SixAncestorDead [1,16,6,2,0,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,16,6,2,0,18] = [] :=
      Actual196C2BOneTerminalAOneSavedRows06.rows_01.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead059 : SixAncestorDead [3,12,13,4,1,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,12,13,4,1,17] = [[1,16,6,2,0,18]] :=
      Actual196C2BOneTerminalAOneSavedRows02.rows_03.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead058

private theorem dead060 : SixAncestorDead [1,16,6,4,10,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,16,6,4,10,13] = [] :=
      Actual196C2BOneTerminalAOneSavedRows06.rows_00.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead061 : SixAncestorDead [3,12,13,9,1,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,12,13,9,1,7] = [[1,16,6,4,10,13]] :=
      Actual196C2BOneTerminalAOneSavedRows02.rows_03.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead060

private theorem dead062 : SixAncestorDead [7,5,7,9,3,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,5,7,9,3,14] = [[3,12,13,4,1,17],[3,12,13,9,1,7]] :=
      Actual196C2BOneTerminalAOneSavedRows01.rows_02.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact dead059
    · exact dead061

private theorem dead063 : SixAncestorDead [14,10,14,18,7,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,10,14,18,7,8] = [[7,5,7,9,3,14]] :=
      Actual196C2BOneTerminalAOneSavedRows00.rows_03.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead062

private theorem dead064 : SixAncestorDead [1,16,6,4,10,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,16,6,4,10,14] = [] :=
      Actual196C2BOneTerminalAOneSavedRows06.rows_01.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead065 : SixAncestorDead [3,12,13,9,1,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,12,13,9,1,9] = [[1,16,6,4,10,14]] :=
      Actual196C2BOneTerminalAOneSavedRows02.rows_03.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead064

private theorem dead066 : SixAncestorDead [7,5,7,9,3,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,5,7,9,3,18] = [[3,12,13,9,1,9]] :=
      Actual196C2BOneTerminalAOneSavedRows01.rows_02.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead065

private theorem dead067 : SixAncestorDead [14,10,14,18,7,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,10,14,18,7,17] = [[7,5,7,9,3,18]] :=
      Actual196C2BOneTerminalAOneSavedRows00.rows_03.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead066

private theorem dead068 : SixAncestorDead [1,16,6,2,2,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,16,6,2,2,1] = [] :=
      Actual196C2BOneTerminalAOneSavedRows06.rows_00.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead069 : SixAncestorDead [3,12,13,4,4,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,12,13,4,4,2] = [[1,16,6,2,2,1]] :=
      Actual196C2BOneTerminalAOneSavedRows02.rows_03.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead068

private theorem dead070 : SixAncestorDead [1,16,6,4,11,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,16,6,4,11,15] = [] :=
      Actual196C2BOneTerminalAOneSavedRows06.rows_01.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead071 : SixAncestorDead [3,12,13,9,3,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,12,13,9,3,12] = [[1,16,6,4,11,15]] :=
      Actual196C2BOneTerminalAOneSavedRows02.rows_03.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead070

private theorem dead072 : SixAncestorDead [7,5,7,9,8,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,5,7,9,8,4] = [[3,12,13,4,4,2],[3,12,13,9,3,12]] :=
      Actual196C2BOneTerminalAOneSavedRows01.rows_02.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact dead069
    · exact dead071

private theorem dead073 : SixAncestorDead [14,10,14,18,16,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,10,14,18,16,8] = [[7,5,7,9,8,4]] :=
      Actual196C2BOneTerminalAOneSavedRows00.rows_03.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead072

private theorem dead074 : SixAncestorDead [1,16,6,2,2,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,16,6,2,2,2] = [] :=
      Actual196C2BOneTerminalAOneSavedRows06.rows_01.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead075 : SixAncestorDead [6,9,2,0,2,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,9,2,0,2,0] = [] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_00.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead076 : SixAncestorDead [12,18,4,0,4,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,18,4,0,4,0] = [[6,9,2,0,2,0]] :=
      Actual196C2BOneTerminalAOneSavedRows06.rows_01.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead075

private theorem dead077 : SixAncestorDead [6,9,2,0,6,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,9,2,0,6,10] = [] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_00.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead078 : SixAncestorDead [12,18,4,0,13,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,18,4,0,13,0] = [[6,9,2,0,6,10]] :=
      Actual196C2BOneTerminalAOneSavedRows06.rows_01.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead077

private theorem dead079 : SixAncestorDead [6,9,2,0,6,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,9,2,0,6,9] = [] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_00.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead080 : SixAncestorDead [6,9,2,0,6,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,9,2,0,6,14] = [] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_00.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead081 : SixAncestorDead [12,18,4,0,13,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,18,4,0,13,9] = [[6,9,2,0,6,9],[6,9,2,0,6,14]] :=
      Actual196C2BOneTerminalAOneSavedRows06.rows_00.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact dead079
    · exact dead080

private theorem dead082 : SixAncestorDead [1,12,6,2,5,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,12,6,2,5,7] = [] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_00.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead083 : SixAncestorDead [3,4,13,4,10,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,4,13,4,10,14] = [[1,12,6,2,5,7]] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_00.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead082

private theorem dead084 : SixAncestorDead [6,9,6,10,1,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,9,6,10,1,10] = [[3,4,13,4,10,14]] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_00.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead083

private theorem dead085 : SixAncestorDead [12,18,13,0,4,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,18,13,0,4,0] = [[6,9,6,10,1,10]] :=
      Actual196C2BOneTerminalAOneSavedRows06.rows_01.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead084

private theorem dead086 : SixAncestorDead [6,9,6,10,6,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,9,6,10,6,0] = [] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_00.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead087 : SixAncestorDead [12,18,13,0,13,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,18,13,0,13,0] = [[6,9,6,10,6,0]] :=
      Actual196C2BOneTerminalAOneSavedRows06.rows_01.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead086

private theorem dead088 : SixAncestorDead [1,12,6,2,6,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,12,6,2,6,10] = [] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_00.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead089 : SixAncestorDead [3,4,13,4,13,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,4,13,4,13,1] = [[1,12,6,2,6,10]] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_00.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead088

private theorem dead090 : SixAncestorDead [6,9,6,10,6,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,9,6,10,6,4] = [[3,4,13,4,13,1]] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_00.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead089

private theorem dead091 : SixAncestorDead [12,18,13,0,13,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,18,13,0,13,9] = [[6,9,6,10,6,4]] :=
      Actual196C2BOneTerminalAOneSavedRows06.rows_00.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead090

private theorem dead092 : SixAncestorDead [1,12,6,2,4,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,12,6,2,4,2] = [] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_00.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead093 : SixAncestorDead [3,4,13,4,8,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,4,13,4,8,4] = [[1,12,6,2,4,2]] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_00.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead092

private theorem dead094 : SixAncestorDead [1,12,6,4,13,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,12,6,4,13,14] = [] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_00.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead095 : SixAncestorDead [3,4,13,9,7,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,4,13,9,7,9] = [[1,12,6,4,13,14]] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_00.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead094

private theorem dead096 : SixAncestorDead [1,12,6,4,13,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,12,6,4,13,16] = [] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_00.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead097 : SixAncestorDead [3,4,13,9,7,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,4,13,9,7,14] = [[1,12,6,4,13,16]] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_00.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead096

private theorem dead098 : SixAncestorDead [3,15,15,0,9,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,15,15,0,9,9] = [] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_01.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead099 : SixAncestorDead [3,15,15,0,9,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,15,15,0,9,14] = [] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_01.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead100 : SixAncestorDead [3,15,15,0,14,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,15,15,0,14,14] = [] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_01.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead101 : SixAncestorDead [7,11,11,2,9,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,11,11,2,9,9] = [[3,15,15,0,9,9],[3,15,15,0,9,14],[3,15,15,0,14,14]] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_00.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact dead098
    · exact dead099
    · exact dead100

private theorem dead102 : SixAncestorDead [3,15,15,0,9,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,15,15,0,9,17] = [] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_01.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead103 : SixAncestorDead [3,15,15,0,14,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,15,15,0,14,16] = [] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_01.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead104 : SixAncestorDead [7,11,11,2,9,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,11,11,2,9,14] = [[3,15,15,0,9,17],[3,15,15,0,14,16]] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_00.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact dead102
    · exact dead103

private theorem dead105 : SixAncestorDead [3,15,15,0,17,6] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,15,15,0,17,6] = [] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_01.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead106 : SixAncestorDead [7,11,11,2,14,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,11,11,2,14,14] = [[3,15,15,0,17,6]] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_01.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead105

private theorem dead107 : SixAncestorDead [15,3,3,6,9,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,3,3,6,9,9] = [[7,11,11,2,9,9],[7,11,11,2,9,14],[7,11,11,2,14,14]] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_00.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact dead101
    · exact dead104
    · exact dead106

private theorem dead108 : SixAncestorDead [1,17,18,2,8,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,17,18,2,8,10] = [] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_01.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead109 : SixAncestorDead [3,15,17,5,17,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,15,17,5,17,1] = [[1,17,18,2,8,10]] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_01.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead108

private theorem dead110 : SixAncestorDead [7,11,15,12,14,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,11,15,12,14,4] = [[3,15,17,5,17,1]] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_01.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead109

private theorem dead111 : SixAncestorDead [1,17,18,2,8,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,17,18,2,8,12] = [] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_02.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead112 : SixAncestorDead [3,15,17,5,17,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,15,17,5,17,4] = [[1,17,18,2,8,12]] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_01.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead111

private theorem dead113 : SixAncestorDead [1,17,18,2,8,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,17,18,2,8,9] = [] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_02.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead114 : SixAncestorDead [1,17,18,2,8,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,17,18,2,8,14] = [] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_02.2.2
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead115 : SixAncestorDead [3,15,17,5,17,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,15,17,5,17,9] = [[1,17,18,2,8,9],[1,17,18,2,8,14]] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_01.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact dead113
    · exact dead114

private theorem dead116 : SixAncestorDead [7,11,15,12,14,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,11,15,12,14,9] = [[3,15,17,5,17,4],[3,15,17,5,17,9]] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_01.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact dead112
    · exact dead115

private theorem dead117 : SixAncestorDead [15,3,12,6,9,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,3,12,6,9,9] = [[7,11,15,12,14,4],[7,11,15,12,14,9]] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_00.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact dead110
    · exact dead116

private theorem dead118 : SixAncestorDead [3,18,0,1,12,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,18,0,1,12,4] = [] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_01.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead119 : SixAncestorDead [3,18,0,1,12,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,18,0,1,12,9] = [] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_01.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead120 : SixAncestorDead [7,16,1,3,4,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,16,1,3,4,9] = [[3,18,0,1,12,4],[3,18,0,1,12,9]] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_01.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact dead118
    · exact dead119

private theorem dead121 : SixAncestorDead [3,18,0,1,12,6] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,18,0,1,12,6] = [] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_01.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead122 : SixAncestorDead [7,16,1,3,4,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,16,1,3,4,14] = [[3,18,0,1,12,6]] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_01.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead121

private theorem dead123 : SixAncestorDead [15,12,3,6,9,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,12,3,6,9,9] = [[7,16,1,3,4,9],[7,16,1,3,4,14]] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_00.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact dead120
    · exact dead122

private theorem dead124 : SixAncestorDead [3,18,2,6,12,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,18,2,6,12,1] = [] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_01.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead125 : SixAncestorDead [7,16,5,13,4,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,16,5,13,4,4] = [[3,18,2,6,12,1]] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_01.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead124

private theorem dead126 : SixAncestorDead [3,18,2,6,9,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,18,2,6,9,12] = [] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_01.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead127 : SixAncestorDead [3,18,2,6,14,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,18,2,6,14,11] = [] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_01.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead128 : SixAncestorDead [7,16,5,13,9,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,16,5,13,9,4] = [[3,18,2,6,9,12],[3,18,2,6,14,11]] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_01.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact dead126
    · exact dead127

private theorem dead129 : SixAncestorDead [3,18,2,6,9,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,18,2,6,9,9] = [] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_01.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead130 : SixAncestorDead [3,18,2,6,9,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,18,2,6,9,14] = [] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_01.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead131 : SixAncestorDead [3,18,2,6,14,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,18,2,6,14,14] = [] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_01.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead132 : SixAncestorDead [7,16,5,13,9,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,16,5,13,9,9] = [[3,18,2,6,9,9],[3,18,2,6,9,14],[3,18,2,6,14,14]] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_01.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact dead129
    · exact dead130
    · exact dead131

private theorem dead133 : SixAncestorDead [15,12,12,6,9,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [15,12,12,6,9,9] = [[7,16,5,13,4,4],[7,16,5,13,9,4],[7,16,5,13,9,9]] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_00.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact dead125
    · exact dead128
    · exact dead132

private theorem dead134 : SixAncestorDead [6,9,6,9,16,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,9,6,9,16,9] = [[3,4,13,4,8,4],[3,4,13,9,7,9],[3,4,13,9,7,14],[15,3,3,6,9,9],[15,3,12,6,9,9],[15,12,3,6,9,9],[15,12,12,6,9,9]] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_00.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact dead093
    · exact dead095
    · exact dead097
    · exact dead107
    · exact dead117
    · exact dead123
    · exact dead133

private theorem dead135 : SixAncestorDead [12,18,13,9,13,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,18,13,9,13,0] = [[6,9,6,9,16,9]] :=
      Actual196C2BOneTerminalAOneSavedRows06.rows_01.2.2.2.2.2.2.2.2.2.2.2.2
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead134

private theorem dead136 : SixAncestorDead [1,12,6,2,4,3] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,12,6,2,4,3] = [] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_01.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead137 : SixAncestorDead [3,4,13,4,8,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,4,13,4,8,7] = [[1,12,6,2,4,3]] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_00.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead136

private theorem dead138 : SixAncestorDead [1,12,6,4,13,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,12,6,4,13,18] = [] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_01.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead139 : SixAncestorDead [3,4,13,9,7,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,4,13,9,7,17] = [[1,12,6,4,13,18]] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_00.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead138

private theorem dead140 : SixAncestorDead [6,9,6,9,16,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,9,6,9,16,14] = [[3,4,13,4,8,7],[3,4,13,9,7,17]] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_00.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact dead137
    · exact dead139

private theorem dead141 : SixAncestorDead [1,12,6,3,9,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,12,6,3,9,0] = [] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_01.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead142 : SixAncestorDead [3,4,13,6,18,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,4,13,6,18,1] = [[1,12,6,3,9,0]] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_00.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead141

private theorem dead143 : SixAncestorDead [6,9,6,14,16,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,9,6,14,16,4] = [[3,4,13,6,18,1]] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_00.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead142

private theorem dead144 : SixAncestorDead [1,12,6,3,9,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,12,6,3,9,2] = [] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_01.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead145 : SixAncestorDead [3,4,13,6,18,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,4,13,6,18,4] = [[1,12,6,3,9,2]] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_00.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead144

private theorem dead146 : SixAncestorDead [1,12,6,3,9,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,12,6,3,9,4] = [] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_01.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead147 : SixAncestorDead [3,4,13,6,18,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,4,13,6,18,9] = [[1,12,6,3,9,4]] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_00.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead146

private theorem dead148 : SixAncestorDead [6,9,6,14,16,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,9,6,14,16,9] = [[3,4,13,6,18,4],[3,4,13,6,18,9]] :=
      Actual196C2BOneTerminalAOneSavedRows07.rows_00.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact dead145
    · exact dead147

private theorem dead149 : SixAncestorDead [12,18,13,9,13,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [12,18,13,9,13,9] = [[6,9,6,9,16,14],[6,9,6,14,16,4],[6,9,6,14,16,9]] :=
      Actual196C2BOneTerminalAOneSavedRows06.rows_00.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact dead140
    · exact dead143
    · exact dead148

private theorem dead150 : SixAncestorDead [3,12,13,4,4,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,12,13,4,4,4] = [[1,16,6,2,2,2],[12,18,4,0,4,0],[12,18,4,0,13,0],[12,18,4,0,13,9],[12,18,13,0,4,0],[12,18,13,0,13,0],[12,18,13,0,13,9],[12,18,13,9,13,0],[12,18,13,9,13,9]] :=
      Actual196C2BOneTerminalAOneSavedRows03.rows_00.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact dead074
    · exact dead076
    · exact dead078
    · exact dead081
    · exact dead085
    · exact dead087
    · exact dead091
    · exact dead135
    · exact dead149

private theorem dead151 : SixAncestorDead [1,16,6,4,11,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,16,6,4,11,16] = [] :=
      Actual196C2BOneTerminalAOneSavedRows06.rows_00.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead152 : SixAncestorDead [3,12,13,9,3,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,12,13,9,3,14] = [[1,16,6,4,11,16]] :=
      Actual196C2BOneTerminalAOneSavedRows03.rows_00.2
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead151

private theorem dead153 : SixAncestorDead [7,5,7,9,8,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,5,7,9,8,8] = [[3,12,13,4,4,4],[3,12,13,9,3,14]] :=
      Actual196C2BOneTerminalAOneSavedRows01.rows_02.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact dead150
    · exact dead152

private theorem dead154 : SixAncestorDead [14,10,14,18,16,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,10,14,18,16,17] = [[7,5,7,9,8,8]] :=
      Actual196C2BOneTerminalAOneSavedRows00.rows_03.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead153

private theorem dead155 : SixAncestorDead [5,6,6,14,16,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,6,6,14,16,15] = [[2,13,2,17,7,17],[14,1,5,9,7,8],[14,1,5,9,7,17],[14,1,5,18,7,8],[14,1,5,18,7,17],[14,1,5,18,16,8],[14,1,5,18,16,17],[14,1,14,18,7,8],[14,1,14,18,7,17],[14,1,14,18,16,8],[14,1,14,18,16,17],[14,10,5,9,7,8],[14,10,5,9,7,17],[14,10,5,18,7,8],[14,10,5,18,7,17],[14,10,5,18,16,8],[14,10,5,18,16,17],[14,10,14,18,7,8],[14,10,14,18,7,17],[14,10,14,18,16,8],[14,10,14,18,16,17]] :=
      Actual196C2BOneTerminalAOneSavedRows00.rows_01.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact dead006
    · exact dead010
    · exact dead014
    · exact dead016
    · exact dead018
    · exact dead020
    · exact dead022
    · exact dead026
    · exact dead028
    · exact dead033
    · exact dead038
    · exact dead045
    · exact dead053
    · exact dead054
    · exact dead055
    · exact dead056
    · exact dead057
    · exact dead063
    · exact dead067
    · exact dead073
    · exact dead154

private theorem dead156 : SixAncestorDead [10,12,13,9,14,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [10,12,13,9,14,11] = [[5,6,6,9,17,5],[5,6,6,14,16,15]] :=
      Actual196C2BOneTerminalAOneSavedRows00.rows_00.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact dead004
    · exact dead155

private theorem dead157 : SixAncestorDead [10,12,13,9,14,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [10,12,13,9,14,12] = [[5,6,6,9,17,5],[5,6,6,14,16,15]] :=
      Actual196C2BOneTerminalAOneSavedRows00.rows_00.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact dead004
    · exact dead155

theorem terminal_aone_all_one_dead (v : Nat) (hv : v<2) :
    SixAncestorDead [10,12,13,9,14,11+v] := by
  have hvcases : v=0 ∨ v=1 := by omega
  rcases hvcases with rfl | rfl
  · exact dead156
  · exact dead157

#print axioms Actual196C2BOneTerminalAOneHighTailCertificate.terminal_aone_all_one_dead

end Actual196C2BOneTerminalAOneHighTailCertificate
