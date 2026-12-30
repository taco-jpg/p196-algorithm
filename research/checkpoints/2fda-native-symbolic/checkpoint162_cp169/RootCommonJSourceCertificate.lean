import P196.Actual196SourceNineE8HighFourthCertificate

/-!
SOURCE_ONLY_NATIVE_PENDING.
Exact saved rows from e769fd4cf2b9ee362b6400c1e74d11ffcb2bc744 certify
thirteen exclusions in the common-J growing-source family. All sixteen
nongrowing predecessors are also excluded. Three genuine growing-source
branches remain. No inverse row is externally recomputed here.
The existing SixAncestorDead framework receives no new helper credit.
-/
namespace Actual196NineTwelveCommonSourceCertificate

open SevenColumn Actual196SourceNineE8HighFourthCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem dead000 : SixAncestorDead [1,4,0,0,8,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [1,4,0,0,8,4]=[] := by
      decide +kernel
    rw [hprev] at hs
    cases hs

private theorem dead001 : SixAncestorDead [1,4,0,0,8,6] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [1,4,0,0,8,6]=[] := by
      decide +kernel
    rw [hprev] at hs
    cases hs

private theorem dead002 : SixAncestorDead [1,4,0,0,9,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [1,4,0,0,9,7]=[] := by
      decide +kernel
    rw [hprev] at hs
    cases hs

private theorem dead003 : SixAncestorDead [1,4,0,0,9,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [1,4,0,0,9,8]=[] := by
      decide +kernel
    rw [hprev] at hs
    cases hs

private theorem dead004 : SixAncestorDead [1,4,0,1,10,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [1,4,0,1,10,14]=[] := by
      decide +kernel
    rw [hprev] at hs
    cases hs

private theorem dead005 : SixAncestorDead [1,4,0,1,10,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [1,4,0,1,10,15]=[] := by
      decide +kernel
    rw [hprev] at hs
    cases hs

private theorem dead006 : SixAncestorDead [1,4,0,1,11,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [1,4,0,1,11,17]=[] := by
      decide +kernel
    rw [hprev] at hs
    cases hs

private theorem dead007 : SixAncestorDead [1,4,0,1,11,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [1,4,0,1,11,18]=[] := by
      decide +kernel
    rw [hprev] at hs
    cases hs

private theorem dead008 : SixAncestorDead [1,4,1,2,18,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [1,4,1,2,18,1]=[] := by
      decide +kernel
    rw [hprev] at hs
    cases hs

private theorem dead009 : SixAncestorDead [1,4,1,2,18,3] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [1,4,1,2,18,3]=[] := by
      decide +kernel
    rw [hprev] at hs
    cases hs

private theorem dead010 : SixAncestorDead [1,4,1,4,0,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [1,4,1,4,0,12]=[] := by
      decide +kernel
    rw [hprev] at hs
    cases hs

private theorem dead011 : SixAncestorDead [1,4,1,4,0,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [1,4,1,4,0,13]=[] := by
      decide +kernel
    rw [hprev] at hs
    cases hs

private theorem dead012 : SixAncestorDead [1,4,1,4,1,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [1,4,1,4,1,15]=[] := by
      decide +kernel
    rw [hprev] at hs
    cases hs

private theorem dead013 : SixAncestorDead [1,4,1,4,1,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [1,4,1,4,1,16]=[] := by
      decide +kernel
    rw [hprev] at hs
    cases hs

private theorem dead014 : SixAncestorDead [2,8,2,5,18,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [2,8,2,5,18,12]=[] := by
      decide +kernel
    rw [hprev] at hs
    cases hs

private theorem dead015 : SixAncestorDead [2,8,2,5,18,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [2,8,2,5,18,9]=[] := by
      decide +kernel
    rw [hprev] at hs
    cases hs

private theorem dead016 : SixAncestorDead [9,1,13,12,0,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [9,1,13,12,0,0]=[] := by
      decide +kernel
    rw [hprev] at hs
    cases hs

private theorem dead017 : SixAncestorDead [18,3,7,5,1,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [18,3,7,5,1,1]=[[9,1,13,12,0,0]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead016

private theorem dead018 : SixAncestorDead [2,8,0,0,16,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [2,8,0,0,16,12]=[[1,4,0,0,8,6]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead001

private theorem dead019 : SixAncestorDead [2,8,0,0,16,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [2,8,0,0,16,9]=[[1,4,0,0,8,4]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead000

private theorem dead020 : SixAncestorDead [2,8,0,0,18,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [2,8,0,0,18,14]=[[1,4,0,0,9,7]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead002

private theorem dead021 : SixAncestorDead [2,8,0,0,18,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [2,8,0,0,18,17]=[[1,4,0,0,9,8]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead003

private theorem dead022 : SixAncestorDead [2,8,0,3,1,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [2,8,0,3,1,10]=[[1,4,0,1,10,14]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead004

private theorem dead023 : SixAncestorDead [2,8,0,3,1,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [2,8,0,3,1,12]=[[1,4,0,1,10,15]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead005

private theorem dead024 : SixAncestorDead [2,8,0,3,3,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [2,8,0,3,3,15]=[[1,4,0,1,11,17]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead006

private theorem dead025 : SixAncestorDead [2,8,0,3,3,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [2,8,0,3,3,17]=[[1,4,0,1,11,18]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead007

private theorem dead026 : SixAncestorDead [2,8,2,5,16,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [2,8,2,5,16,4]=[[1,4,1,2,18,1]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead008

private theorem dead027 : SixAncestorDead [2,8,2,5,16,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [2,8,2,5,16,7]=[[1,4,1,2,18,3]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead009

private theorem dead028 : SixAncestorDead [2,8,2,8,1,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [2,8,2,8,1,5]=[[1,4,1,4,0,12]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead010

private theorem dead029 : SixAncestorDead [2,8,2,8,1,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [2,8,2,8,1,7]=[[1,4,1,4,0,13]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead011

private theorem dead030 : SixAncestorDead [2,8,2,8,3,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [2,8,2,8,3,10]=[[1,4,1,4,1,15]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead012

private theorem dead031 : SixAncestorDead [2,8,2,8,3,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [2,8,2,8,3,12]=[[1,4,1,4,1,16]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead013

private theorem dead032 : SixAncestorDead [4,16,4,11,17,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [4,16,4,11,17,0]=[[2,8,2,5,18,9]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead015

private theorem dead033 : SixAncestorDead [4,16,4,11,17,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [4,16,4,11,17,5]=[[2,8,2,5,18,12]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead014

private theorem dead034 : SixAncestorDead [4,16,0,1,13,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [4,16,0,1,13,0]=[[2,8,0,0,16,9]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead019

private theorem dead035 : SixAncestorDead [4,16,0,1,13,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [4,16,0,1,13,5]=[[2,8,0,0,16,12]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead018

private theorem dead036 : SixAncestorDead [4,16,0,1,17,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [4,16,0,1,17,10]=[[2,8,0,0,18,14]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead020

private theorem dead037 : SixAncestorDead [4,16,0,1,17,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [4,16,0,1,17,15]=[[2,8,0,0,18,17]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead021

private theorem dead038 : SixAncestorDead [4,16,0,6,3,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [4,16,0,6,3,1]=[[2,8,0,3,1,10]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead022

private theorem dead039 : SixAncestorDead [4,16,0,6,3,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [4,16,0,6,3,5]=[[2,8,0,3,1,12]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead023

private theorem dead040 : SixAncestorDead [4,16,0,6,7,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [4,16,0,6,7,11]=[[2,8,0,3,3,15]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead024

private theorem dead041 : SixAncestorDead [4,16,0,6,7,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [4,16,0,6,7,15]=[[2,8,0,3,3,17]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead025

private theorem dead042 : SixAncestorDead [4,16,4,11,12,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [4,16,4,11,12,10]=[[2,8,2,5,16,4]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead026

private theorem dead043 : SixAncestorDead [4,16,4,11,12,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [4,16,4,11,12,15]=[[2,8,2,5,16,7]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead027

private theorem dead044 : SixAncestorDead [4,16,4,16,2,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [4,16,4,16,2,11]=[[2,8,2,8,1,5]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead028

private theorem dead045 : SixAncestorDead [4,16,4,16,2,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [4,16,4,16,2,15]=[[2,8,2,8,1,7]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead029

private theorem dead046 : SixAncestorDead [4,16,4,16,7,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [4,16,4,16,7,1]=[[2,8,2,8,3,10]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead030

private theorem dead047 : SixAncestorDead [4,16,4,16,7,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [4,16,4,16,7,5]=[[2,8,2,8,3,12]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead031

private theorem dead048 : SixAncestorDead [9,12,10,3,15,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [9,12,10,3,15,11]=[[4,16,4,11,17,5]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead033

private theorem dead049 : SixAncestorDead [9,12,10,3,15,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [9,12,10,3,15,2]=[[4,16,4,11,17,0]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead032

private theorem dead050 : SixAncestorDead [9,12,1,12,15,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [9,12,1,12,15,11]=[[4,16,0,6,7,15]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead041

private theorem dead051 : SixAncestorDead [9,12,1,12,15,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [9,12,1,12,15,2]=[[4,16,0,6,7,11]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead040

private theorem dead052 : SixAncestorDead [9,12,1,12,6,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [9,12,1,12,6,11]=[[4,16,0,6,3,5]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead039

private theorem dead053 : SixAncestorDead [9,12,1,12,6,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [9,12,1,12,6,2]=[[4,16,0,6,3,1]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead038

private theorem dead054 : SixAncestorDead [9,12,1,3,15,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [9,12,1,3,15,11]=[[4,16,0,1,17,15]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead037

private theorem dead055 : SixAncestorDead [9,12,1,3,15,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [9,12,1,3,15,2]=[[4,16,0,1,17,10]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead036

private theorem dead056 : SixAncestorDead [9,12,1,3,6,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [9,12,1,3,6,11]=[[4,16,0,1,13,5]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead035

private theorem dead057 : SixAncestorDead [9,12,1,3,6,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [9,12,1,3,6,2]=[[4,16,0,1,13,0]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead034

private theorem dead058 : SixAncestorDead [9,12,10,12,15,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [9,12,10,12,15,11]=[[4,16,4,16,7,5]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead047

private theorem dead059 : SixAncestorDead [9,12,10,3,6,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [9,12,10,3,6,11]=[[4,16,4,11,12,15]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead043

private theorem dead060 : SixAncestorDead [9,12,10,3,6,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [9,12,10,3,6,2]=[[4,16,4,11,12,10]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead042

theorem common_source_bad_bits_dead
    (a b c d : Nat) (ha : a<2) (hb : b<2) (hc : c<2) (hd : d<2)
    (hbad : a=0 ∨ b=0 ∨ (c=1 ∧ d=1)) :
    SixAncestorDead [9,12,1+9*a,3+9*b,6+9*c,2+9*d] := by
  rcases (show a=0 ∨ a=1 by omega) with rfl | rfl <;>
  rcases (show b=0 ∨ b=1 by omega) with rfl | rfl <;>
  rcases (show c=0 ∨ c=1 by omega) with rfl | rfl <;>
  rcases (show d=0 ∨ d=1 by omega) with rfl | rfl
  · exact dead057
  · exact dead056
  · exact dead055
  · exact dead054
  · exact dead053
  · exact dead052
  · exact dead051
  · exact dead050
  · exact dead060
  · exact dead059
  · exact dead049
  · exact dead048
  · have hfalse : False := by omega
    exact False.elim hfalse
  · have hfalse : False := by omega
    exact False.elim hfalse
  · have hfalse : False := by omega
    exact False.elim hfalse
  · exact dead058

theorem common_source_nongrowing_parents_dead
    (a b c d : Nat) (ha : a<2) (hb : b<2) (hc : c<2) (hd : d<2) :
    ∀ s, s ∈ noOverflowPred [9,12,1+9*a,3+9*b,6+9*c,2+9*d] 0 0 →
      SixAncestorDead s := by
  rcases (show a=0 ∨ a=1 by omega) with rfl | rfl <;>
  rcases (show b=0 ∨ b=1 by omega) with rfl | rfl <;>
  rcases (show c=0 ∨ c=1 by omega) with rfl | rfl <;>
  rcases (show d=0 ∨ d=1 by omega) with rfl | rfl
  · intro s hs
    have hprev : noOverflowPred [9,12,1,3,6,2] 0 0=[[4,16,0,1,13,0]] := by
      decide +kernel
    change s ∈ noOverflowPred [9,12,1,3,6,2] 0 0 at hs
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead034
  · intro s hs
    have hprev : noOverflowPred [9,12,1,3,6,11] 0 0=[[4,16,0,1,13,5]] := by
      decide +kernel
    change s ∈ noOverflowPred [9,12,1,3,6,11] 0 0 at hs
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead035
  · intro s hs
    have hprev : noOverflowPred [9,12,1,3,15,2] 0 0=[[4,16,0,1,17,10]] := by
      decide +kernel
    change s ∈ noOverflowPred [9,12,1,3,15,2] 0 0 at hs
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead036
  · intro s hs
    have hprev : noOverflowPred [9,12,1,3,15,11] 0 0=[[4,16,0,1,17,15]] := by
      decide +kernel
    change s ∈ noOverflowPred [9,12,1,3,15,11] 0 0 at hs
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead037
  · intro s hs
    have hprev : noOverflowPred [9,12,1,12,6,2] 0 0=[[4,16,0,6,3,1]] := by
      decide +kernel
    change s ∈ noOverflowPred [9,12,1,12,6,2] 0 0 at hs
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead038
  · intro s hs
    have hprev : noOverflowPred [9,12,1,12,6,11] 0 0=[[4,16,0,6,3,5]] := by
      decide +kernel
    change s ∈ noOverflowPred [9,12,1,12,6,11] 0 0 at hs
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead039
  · intro s hs
    have hprev : noOverflowPred [9,12,1,12,15,2] 0 0=[[4,16,0,6,7,11]] := by
      decide +kernel
    change s ∈ noOverflowPred [9,12,1,12,15,2] 0 0 at hs
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead040
  · intro s hs
    have hprev : noOverflowPred [9,12,1,12,15,11] 0 0=[[4,16,0,6,7,15]] := by
      decide +kernel
    change s ∈ noOverflowPred [9,12,1,12,15,11] 0 0 at hs
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead041
  · intro s hs
    have hprev : noOverflowPred [9,12,10,3,6,2] 0 0=[[4,16,4,11,12,10]] := by
      decide +kernel
    change s ∈ noOverflowPred [9,12,10,3,6,2] 0 0 at hs
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead042
  · intro s hs
    have hprev : noOverflowPred [9,12,10,3,6,11] 0 0=[[4,16,4,11,12,15]] := by
      decide +kernel
    change s ∈ noOverflowPred [9,12,10,3,6,11] 0 0 at hs
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead043
  · intro s hs
    have hprev : noOverflowPred [9,12,10,3,15,2] 0 0=[[4,16,4,11,17,0]] := by
      decide +kernel
    change s ∈ noOverflowPred [9,12,10,3,15,2] 0 0 at hs
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead032
  · intro s hs
    have hprev : noOverflowPred [9,12,10,3,15,11] 0 0=[[4,16,4,11,17,5]] := by
      decide +kernel
    change s ∈ noOverflowPred [9,12,10,3,15,11] 0 0 at hs
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead033
  · intro s hs
    have hprev : noOverflowPred [9,12,10,12,6,2] 0 0=[[4,16,4,16,2,11]] := by
      decide +kernel
    change s ∈ noOverflowPred [9,12,10,12,6,2] 0 0 at hs
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead044
  · intro s hs
    have hprev : noOverflowPred [9,12,10,12,6,11] 0 0=[[4,16,4,16,2,15]] := by
      decide +kernel
    change s ∈ noOverflowPred [9,12,10,12,6,11] 0 0 at hs
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead045
  · intro s hs
    have hprev : noOverflowPred [9,12,10,12,15,2] 0 0=[[4,16,4,16,7,1]] := by
      decide +kernel
    change s ∈ noOverflowPred [9,12,10,12,15,2] 0 0 at hs
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead046
  · intro s hs
    have hprev : noOverflowPred [9,12,10,12,15,11] 0 0=[[4,16,4,16,7,5]] := by
      decide +kernel
    change s ∈ noOverflowPred [9,12,10,12,15,11] 0 0 at hs
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact dead047

#print axioms common_source_bad_bits_dead
#print axioms common_source_nongrowing_parents_dead

end Actual196NineTwelveCommonSourceCertificate
