import P196.Actual196C2BOneTerminalAOneSavedRows00
import P196.Actual196C2BOneTerminalAOneSavedRows01
import P196.Actual196SourceNineE8HighFourthCertificate

/-!
Four terminal a=1 roots have a complete twelve-node predecessor graph.
The saved row theorems supply every edge. The accepted SixAncestorDead
framework supplies the constructor; no new inverse or induction framework
is introduced. All other sixteen starting roots remain unexcluded.
-/
namespace Actual196C2BOneTerminalAOneCertificate

open SevenColumn Actual196SourceNineE8HighFourthCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem dead000 : SixAncestorDead [1,6,11,7,0,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,6,11,7,0,5] = [] :=
      Actual196C2BOneTerminalAOneSavedRows01.rows_00.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead001 : SixAncestorDead [2,13,2,15,0,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,13,2,15,0,10] = [[1,6,11,7,0,5]] :=
      Actual196C2BOneTerminalAOneSavedRows00.rows_01.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead000

private theorem dead002 : SixAncestorDead [5,6,6,10,2,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,6,6,10,2,1] = [[2,13,2,15,0,10]] :=
      Actual196C2BOneTerminalAOneSavedRows00.rows_00.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead001

private theorem dead003 : SixAncestorDead [10,12,13,0,5,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [10,12,13,0,5,2] = [[5,6,6,10,2,1]] :=
      Actual196C2BOneTerminalAOneSavedRows00.rows_00.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead002

private theorem dead004 : SixAncestorDead [10,12,13,0,5,3] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [10,12,13,0,5,3] = [[5,6,6,10,2,1]] :=
      Actual196C2BOneTerminalAOneSavedRows00.rows_00.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead002

private theorem dead005 : SixAncestorDead [1,6,11,7,0,6] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,6,11,7,0,6] = [] :=
      Actual196C2BOneTerminalAOneSavedRows01.rows_00.2.2.2.1
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead006 : SixAncestorDead [2,13,2,15,0,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,13,2,15,0,12] = [[1,6,11,7,0,6]] :=
      Actual196C2BOneTerminalAOneSavedRows00.rows_01.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead005

private theorem dead007 : SixAncestorDead [5,6,6,10,2,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,6,6,10,2,5] = [[2,13,2,15,0,12]] :=
      Actual196C2BOneTerminalAOneSavedRows00.rows_00.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead006

private theorem dead008 : SixAncestorDead [10,12,13,0,5,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [10,12,13,0,5,11] = [[5,6,6,10,2,5]] :=
      Actual196C2BOneTerminalAOneSavedRows00.rows_00.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead007

private theorem dead009 : SixAncestorDead [2,13,2,15,0,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,13,2,15,0,13] = [[1,6,11,7,0,6]] :=
      Actual196C2BOneTerminalAOneSavedRows00.rows_01.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead005

private theorem dead010 : SixAncestorDead [5,6,6,10,2,6] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,6,6,10,2,6] = [[2,13,2,15,0,13]] :=
      Actual196C2BOneTerminalAOneSavedRows00.rows_00.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead009

private theorem dead011 : SixAncestorDead [10,12,13,0,5,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [10,12,13,0,5,12] = [[5,6,6,10,2,6]] :=
      Actual196C2BOneTerminalAOneSavedRows00.rows_00.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s
    exact dead010

theorem terminal_aone_bone_nzero_dead (k v : Nat) (hk : k<2) (hv : v<2) :
    SixAncestorDead [10,12,13,0,5,2+v+9*k] := by
  have hkcases : k=0 ∨ k=1 := by omega
  have hvcases : v=0 ∨ v=1 := by omega
  rcases hkcases with rfl | rfl <;> rcases hvcases with rfl | rfl
  · exact dead003
  · exact dead004
  · exact dead008
  · exact dead011

#print axioms Actual196C2BOneTerminalAOneCertificate.terminal_aone_bone_nzero_dead

end Actual196C2BOneTerminalAOneCertificate
