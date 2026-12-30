import Lean
import P196.Actual196NineTwelveCommonSourceCertificate

/-!
SOURCE_ONLY_NATIVE_PENDING.
Five previously uncomputed rows are recorded exactly. The new guard excludes
all eight [18,3+9a,7+9b,5+9c,1+9b,1] ancestry roots. Seventeen new finite
nodes use saved rows; the already proved dead017 parent is referenced through
its exact private identifier, never copied or recompiled. Only one of the
five new rows is needed for this guard; the other four retain the exact
recorded exploratory results. No original first-hit entrance is asserted.
-/
namespace Actual196CommonHeadEighteenCertificate

open SevenColumn Actual196SourceNineE8HighFourthCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "headEighteenPrevious%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196NineTwelveCommonSourceCertificate
    (`Actual196NineTwelveCommonSourceCertificate ++ n.getId)))

theorem new_frontier_rows :
    prefixPredecessors [2,6,11,15,3,0]=[] ∧
    prefixPredecessors [2,5,8,2,16,0]=[] ∧
    prefixPredecessors [2,5,9,5,5,18]=[[1,2,9,12,12,8],[1,2,14,12,2,9]] ∧
    prefixPredecessors [2,6,10,12,13,0]=[[1,3,5,6,6,10]] ∧
    prefixPredecessors [2,6,11,15,1,14]=[[1,3,5,17,10,6]] := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

private theorem dead000 : SixAncestorDead [2,6,11,15,3,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev := new_frontier_rows.1
    rw [hprev] at hs
    cases hs

private theorem dead001 : SixAncestorDead [4,13,1,6,5,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [4,13,1,6,5,0]=[] := by
      decide +kernel
    rw [hprev] at hs
    cases hs

private theorem dead002 : SixAncestorDead [9,1,13,16,10,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [9,1,13,16,10,0]=[] := by
      decide +kernel
    rw [hprev] at hs
    cases hs

private theorem dead003 : SixAncestorDead [9,1,18,2,5,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [9,1,18,2,5,0]=[] := by
      decide +kernel
    rw [hprev] at hs
    cases hs

private theorem dead004 : SixAncestorDead [9,1,18,6,15,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [9,1,18,6,15,0]=[] := by
      decide +kernel
    rw [hprev] at hs
    cases hs

private theorem dead005 : SixAncestorDead [9,6,3,17,0,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [9,6,3,17,0,0]=[] := by
      decide +kernel
    rw [hprev] at hs
    cases hs

private theorem dead006 : SixAncestorDead [9,6,8,7,5,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [9,6,8,7,5,0]=[] := by
      decide +kernel
    rw [hprev] at hs
    cases hs

private theorem dead007 : SixAncestorDead [18,12,16,14,10,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [18,12,16,14,10,1]=[[9,6,8,7,5,0]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead006

private theorem dead008 : SixAncestorDead [18,12,7,14,1,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [18,12,7,14,1,1]=[[9,6,3,17,0,0]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead005

private theorem dead009 : SixAncestorDead [18,3,16,14,10,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [18,3,16,14,10,1]=[[9,1,18,6,15,0]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead004

private theorem dead010 : SixAncestorDead [18,3,16,5,10,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [18,3,16,5,10,1]=[[9,1,18,2,5,0]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead003

private theorem dead011 : SixAncestorDead [18,3,7,14,1,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [18,3,7,14,1,1]=[[9,1,13,16,10,0]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead002

private theorem dead012 : SixAncestorDead [4,13,3,11,7,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [4,13,3,11,7,0]=[[2,6,11,15,3,0]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead000

private theorem dead013 : SixAncestorDead [9,6,3,12,10,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [9,6,3,12,10,0]=[[4,13,1,6,5,0]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead001

private theorem dead014 : SixAncestorDead [18,12,7,5,1,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [18,12,7,5,1,1]=[[9,6,3,12,10,0]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead013

private theorem dead015 : SixAncestorDead [9,6,8,2,15,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [9,6,8,2,15,0]=[[4,13,3,11,7,0]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead012

private theorem dead016 : SixAncestorDead [18,12,16,5,10,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [18,12,16,5,10,1]=[[9,6,8,2,15,0]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead015

theorem head_eighteen_correlated_dead
    (a b c : Nat) (ha : a<2) (hb : b<2) (hc : c<2) :
    SixAncestorDead [18,3+9*a,7+9*b,5+9*c,1+9*b,1] := by
  rcases (show a=0 ∨ a=1 by omega) with rfl | rfl <;>
    rcases (show b=0 ∨ b=1 by omega) with rfl | rfl <;>
    rcases (show c=0 ∨ c=1 by omega) with rfl | rfl
  · exact headEighteenPrevious% dead017
  · exact dead011
  · exact dead010
  · exact dead009
  · exact dead014
  · exact dead008
  · exact dead016
  · exact dead007

#print axioms new_frontier_rows
#print axioms head_eighteen_correlated_dead

end Actual196CommonHeadEighteenCertificate
