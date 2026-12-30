import P196.Actual196SourceNineE8ThirdTwelveCertificate

/-!
The five new B1 nongrowing fixed-return seven-column roots use the exact
accepted seven-column proof-object and reflection predicate from
25d5e4dfc04d8ade0bdd049fbb782d35ff6187ad and8dacbe1ff13f767daf3aa0dd66f593a89a759b59.
Only the new67-row/85-edge saved finite certificate is proved here.
Both incoming modes, source-nine/head-ten boundary and final carry check
remain in the original prefixPredecessors relation. Maximum rank is5.
The previously published local framework draft081da73f was unentered;
its complete source remains preserved. No accepted framework proof repeats.
All new finite equalities remain pending kernel verification.
-/
namespace Actual196C2BOneFixedLowerSevenCertificate

open SevenColumn
open Actual196SourceNineE8TwoThreeFifthCertificate
open Actual196SourceNineE8ThirdTwelveCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem dead000 : SevenAncestorDead [9,14,11,14,4,9,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [9,14,11,14,4,9,18]=[] := by
      decide +kernel
    rw [htable] at hq
    exact False.elim (List.not_mem_nil hq)

private theorem dead001 : SevenAncestorDead [1,5,10,12,18,0,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [1,5,10,12,18,0,18]=[] := by
      decide +kernel
    rw [htable] at hq
    exact False.elim (List.not_mem_nil hq)

private theorem dead002 : SevenAncestorDead [2,8,10,8,0,9,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [2,8,10,8,0,9,18]=[] := by
      decide +kernel
    rw [htable] at hq
    exact False.elim (List.not_mem_nil hq)

private theorem dead003 : SevenAncestorDead [1,4,5,2,17,17,15] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [1,4,5,2,17,17,15]=[] := by
      decide +kernel
    rw [htable] at hq
    exact False.elim (List.not_mem_nil hq)

private theorem dead004 : SevenAncestorDead [1,4,5,4,0,7,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [1,4,5,4,0,7,9]=[] := by
      decide +kernel
    rw [htable] at hq
    exact False.elim (List.not_mem_nil hq)

private theorem dead005 : SevenAncestorDead [1,4,5,4,0,8,13] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [1,4,5,4,0,8,13]=[] := by
      decide +kernel
    rw [htable] at hq
    exact False.elim (List.not_mem_nil hq)

private theorem dead006 : SevenAncestorDead [1,4,6,5,7,15,16] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [1,4,6,5,7,15,16]=[] := by
      decide +kernel
    rw [htable] at hq
    exact False.elim (List.not_mem_nil hq)

private theorem dead007 : SevenAncestorDead [1,4,6,5,7,17,0] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [1,4,6,5,7,17,0]=[] := by
      decide +kernel
    rw [htable] at hq
    exact False.elim (List.not_mem_nil hq)

private theorem dead008 : SevenAncestorDead [1,4,6,6,10,5,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [1,4,6,6,10,5,14]=[] := by
      decide +kernel
    rw [htable] at hq
    exact False.elim (List.not_mem_nil hq)

private theorem dead009 : SevenAncestorDead [1,4,5,2,17,17,16] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [1,4,5,2,17,17,16]=[] := by
      decide +kernel
    rw [htable] at hq
    exact False.elim (List.not_mem_nil hq)

private theorem dead010 : SevenAncestorDead [1,4,5,4,0,8,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [1,4,5,4,0,8,14]=[] := by
      decide +kernel
    rw [htable] at hq
    exact False.elim (List.not_mem_nil hq)

private theorem dead011 : SevenAncestorDead [1,4,6,5,7,17,1] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [1,4,6,5,7,17,1]=[] := by
      decide +kernel
    rw [htable] at hq
    exact False.elim (List.not_mem_nil hq)

private theorem dead012 : SevenAncestorDead [2,11,1,6,17,2,16] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [2,11,1,6,17,2,16]=[[1,5,10,12,18,0,18]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead001

private theorem dead013 : SevenAncestorDead [2,11,1,6,17,2,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [2,11,1,6,17,2,17]=[[1,5,10,12,18,0,18]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead001

private theorem dead014 : SevenAncestorDead [2,8,10,5,15,16,12] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [2,8,10,5,15,16,12]=[[1,4,5,2,17,17,15]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead003

private theorem dead015 : SevenAncestorDead [2,8,10,8,0,14,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [2,8,10,8,0,14,18]=[[1,4,5,4,0,7,9]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead004

private theorem dead016 : SevenAncestorDead [2,8,10,8,0,17,7] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [2,8,10,8,0,17,7]=[[1,4,5,4,0,8,13]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead005

private theorem dead017 : SevenAncestorDead [2,8,12,10,15,11,13] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [2,8,12,10,15,11,13]=[[1,4,6,5,7,15,16]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead006

private theorem dead018 : SevenAncestorDead [2,8,12,10,15,14,2] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [2,8,12,10,15,14,2]=[[1,4,6,5,7,17,0]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead007

private theorem dead019 : SevenAncestorDead [2,8,12,13,0,12,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [2,8,12,13,0,12,8]=[[1,4,6,6,10,5,14]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead008

private theorem dead020 : SevenAncestorDead [2,8,10,5,15,16,13] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [2,8,10,5,15,16,13]=[[1,4,5,2,17,17,16]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead009

private theorem dead021 : SevenAncestorDead [2,8,10,8,0,17,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [2,8,10,8,0,17,8]=[[1,4,5,4,0,8,14]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead010

private theorem dead022 : SevenAncestorDead [2,8,12,10,15,14,3] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [2,8,12,10,15,14,3]=[[1,4,6,5,7,17,1]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead011

private theorem dead023 : SevenAncestorDead [2,8,12,10,15,11,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [2,8,12,10,15,11,14]=[[1,4,6,5,7,15,16]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead006

private theorem dead024 : SevenAncestorDead [5,2,3,13,14,6,12] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [5,2,3,13,14,6,12]=[[2,11,1,6,17,2,16]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead012

private theorem dead025 : SevenAncestorDead [5,2,3,13,14,6,13] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [5,2,3,13,14,6,13]=[[2,11,1,6,17,2,16]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead012

private theorem dead026 : SevenAncestorDead [5,2,3,13,14,6,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [5,2,3,13,14,6,14]=[[2,11,1,6,17,2,17]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead013

private theorem dead027 : SevenAncestorDead [4,17,0,12,11,14,6] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [4,17,0,12,11,14,6]=[[2,8,10,5,15,16,12]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead014

private theorem dead028 : SevenAncestorDead [4,17,0,17,1,9,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [4,17,0,17,1,9,17]=[[2,8,10,8,0,9,18],[2,8,10,8,0,14,18]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h0 | h1
    · subst q
      exact dead002
    · subst q
      exact dead015

private theorem dead029 : SevenAncestorDead [4,17,0,17,1,14,16] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [4,17,0,17,1,14,16]=[[2,8,10,8,0,17,7]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead016

private theorem dead030 : SevenAncestorDead [4,17,5,2,12,4,7] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [4,17,5,2,12,4,7]=[[2,8,12,10,15,11,13]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead017

private theorem dead031 : SevenAncestorDead [4,17,5,2,12,9,6] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [4,17,5,2,12,9,6]=[[2,8,12,10,15,14,2]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead018

private theorem dead032 : SevenAncestorDead [4,17,5,7,2,4,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [4,17,5,7,2,4,17]=[[2,8,12,13,0,12,8]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead019

private theorem dead033 : SevenAncestorDead [4,17,0,12,11,14,7] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [4,17,0,12,11,14,7]=[[2,8,10,5,15,16,13]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead020

private theorem dead034 : SevenAncestorDead [4,17,0,17,1,14,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [4,17,0,17,1,14,17]=[[2,8,10,8,0,17,8]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead021

private theorem dead035 : SevenAncestorDead [4,17,5,2,12,9,7] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [4,17,5,2,12,9,7]=[[2,8,12,10,15,14,3]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead022

private theorem dead036 : SevenAncestorDead [4,17,0,17,1,9,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [4,17,0,17,1,9,18]=[[2,8,10,8,0,14,18]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead015

private theorem dead037 : SevenAncestorDead [4,17,5,2,12,4,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [4,17,5,2,12,4,8]=[[2,8,12,10,15,11,13]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead017

private theorem dead038 : SevenAncestorDead [4,17,5,7,2,4,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [4,17,5,7,2,4,18]=[[2,8,12,13,0,12,8]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead019

private theorem dead039 : SevenAncestorDead [4,17,0,12,11,14,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [4,17,0,12,11,14,8]=[[2,8,10,5,15,16,13]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead020

private theorem dead040 : SevenAncestorDead [4,17,0,17,1,14,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [4,17,0,17,1,14,18]=[[2,8,10,8,0,17,8]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead021

private theorem dead041 : SevenAncestorDead [4,17,5,2,12,9,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [4,17,5,2,12,9,8]=[[2,8,12,10,15,14,3]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead022

private theorem dead042 : SevenAncestorDead [4,17,5,2,12,4,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [4,17,5,2,12,4,9]=[[2,8,12,10,15,11,14]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead023

private theorem dead043 : SevenAncestorDead [9,14,2,5,4,9,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [9,14,2,5,4,9,14]=[[4,17,0,12,11,14,6]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead027

private theorem dead044 : SevenAncestorDead [9,14,2,14,4,9,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [9,14,2,14,4,9,14]=[[4,17,0,17,1,9,17],[4,17,0,17,1,14,16]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h0 | h1
    · subst q
      exact dead028
    · subst q
      exact dead029

private theorem dead045 : SevenAncestorDead [9,14,11,5,4,9,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [9,14,11,5,4,9,14]=[[4,17,5,2,12,4,7],[4,17,5,2,12,9,6]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h0 | h1
    · subst q
      exact dead030
    · subst q
      exact dead031

private theorem dead046 : SevenAncestorDead [9,14,11,14,4,9,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [9,14,11,14,4,9,14]=[[4,17,5,7,2,4,17]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead032

private theorem dead047 : SevenAncestorDead [9,14,2,5,4,9,15] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [9,14,2,5,4,9,15]=[[4,17,0,12,11,14,7]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead033

private theorem dead048 : SevenAncestorDead [9,14,2,14,4,9,15] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [9,14,2,14,4,9,15]=[[4,17,0,17,1,9,17],[4,17,0,17,1,14,17]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h0 | h1
    · subst q
      exact dead028
    · subst q
      exact dead034

private theorem dead049 : SevenAncestorDead [9,14,11,5,4,9,15] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [9,14,11,5,4,9,15]=[[4,17,5,2,12,4,7],[4,17,5,2,12,9,7]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h0 | h1
    · subst q
      exact dead030
    · subst q
      exact dead035

private theorem dead050 : SevenAncestorDead [9,14,11,14,4,9,15] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [9,14,11,14,4,9,15]=[[4,17,5,7,2,4,17]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead032

private theorem dead051 : SevenAncestorDead [9,14,2,5,4,9,16] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [9,14,2,5,4,9,16]=[[4,17,0,12,11,14,7]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead033

private theorem dead052 : SevenAncestorDead [9,14,2,14,4,9,16] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [9,14,2,14,4,9,16]=[[4,17,0,17,1,9,18],[4,17,0,17,1,14,17]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h0 | h1
    · subst q
      exact dead036
    · subst q
      exact dead034

private theorem dead053 : SevenAncestorDead [9,14,11,5,4,9,16] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [9,14,11,5,4,9,16]=[[4,17,5,2,12,4,8],[4,17,5,2,12,9,7]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h0 | h1
    · subst q
      exact dead037
    · subst q
      exact dead035

private theorem dead054 : SevenAncestorDead [9,14,11,14,4,9,16] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [9,14,11,14,4,9,16]=[[4,17,5,7,2,4,18]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead038

private theorem dead055 : SevenAncestorDead [9,14,2,5,4,9,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [9,14,2,5,4,9,17]=[[4,17,0,12,11,14,8]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead039

private theorem dead056 : SevenAncestorDead [9,14,2,14,4,9,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [9,14,2,14,4,9,17]=[[4,17,0,17,1,9,18],[4,17,0,17,1,14,18]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h0 | h1
    · subst q
      exact dead036
    · subst q
      exact dead040

private theorem dead057 : SevenAncestorDead [9,14,11,5,4,9,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [9,14,11,5,4,9,17]=[[4,17,5,2,12,4,8],[4,17,5,2,12,9,8]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h0 | h1
    · subst q
      exact dead037
    · subst q
      exact dead041

private theorem dead058 : SevenAncestorDead [9,14,11,14,4,9,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [9,14,11,14,4,9,17]=[[4,17,5,7,2,4,18]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead038

private theorem dead059 : SevenAncestorDead [9,14,2,5,4,9,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [9,14,2,5,4,9,18]=[[4,17,0,12,11,14,8]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead039

private theorem dead060 : SevenAncestorDead [9,14,2,14,4,9,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [9,14,2,14,4,9,18]=[[4,17,0,17,1,14,18]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead040

private theorem dead061 : SevenAncestorDead [9,14,11,5,4,9,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [9,14,11,5,4,9,18]=[[4,17,5,2,12,4,9],[4,17,5,2,12,9,8]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h0 | h1
    · subst q
      exact dead042
    · subst q
      exact dead041

private theorem dead062 : SevenAncestorDead [10,4,7,7,9,14,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [10,4,7,7,9,14,4]=[[5,2,3,13,14,6,12],[9,14,2,5,4,9,14],[9,14,2,14,4,9,14],[9,14,11,5,4,9,14],[9,14,11,14,4,9,14]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h0 | h1 | h2 | h3 | h4
    · subst q
      exact dead024
    · subst q
      exact dead043
    · subst q
      exact dead044
    · subst q
      exact dead045
    · subst q
      exact dead046

private theorem dead063 : SevenAncestorDead [10,4,7,7,9,14,5] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [10,4,7,7,9,14,5]=[[5,2,3,13,14,6,12],[9,14,2,5,4,9,15],[9,14,2,14,4,9,15],[9,14,11,5,4,9,15],[9,14,11,14,4,9,15]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h0 | h1 | h2 | h3 | h4
    · subst q
      exact dead024
    · subst q
      exact dead047
    · subst q
      exact dead048
    · subst q
      exact dead049
    · subst q
      exact dead050

private theorem dead064 : SevenAncestorDead [10,4,7,7,9,14,6] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [10,4,7,7,9,14,6]=[[5,2,3,13,14,6,13],[9,14,2,5,4,9,16],[9,14,2,14,4,9,16],[9,14,11,5,4,9,16],[9,14,11,14,4,9,16]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h0 | h1 | h2 | h3 | h4
    · subst q
      exact dead025
    · subst q
      exact dead051
    · subst q
      exact dead052
    · subst q
      exact dead053
    · subst q
      exact dead054

private theorem dead065 : SevenAncestorDead [10,4,7,7,9,14,7] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [10,4,7,7,9,14,7]=[[5,2,3,13,14,6,13],[9,14,2,5,4,9,17],[9,14,2,14,4,9,17],[9,14,11,5,4,9,17],[9,14,11,14,4,9,17]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h0 | h1 | h2 | h3 | h4
    · subst q
      exact dead025
    · subst q
      exact dead055
    · subst q
      exact dead056
    · subst q
      exact dead057
    · subst q
      exact dead058

private theorem dead066 : SevenAncestorDead [10,4,7,7,9,14,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [10,4,7,7,9,14,8]=[[5,2,3,13,14,6,14],[9,14,2,5,4,9,18],[9,14,2,14,4,9,18],[9,14,11,5,4,9,18],[9,14,11,14,4,9,18]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h0 | h1 | h2 | h3 | h4
    · subst q
      exact dead026
    · subst q
      exact dead059
    · subst q
      exact dead060
    · subst q
      exact dead061
    · subst q
      exact dead000

theorem fixed_lower_fourteen_seventh_roots_dead
    (v : Nat) (hlo : 4≤v) (hhi : v≤8) :
    SevenAncestorDead [10,4,7,7,9,14,v] := by
  have hcases : v=4 ∨ v=5 ∨ v=6 ∨ v=7 ∨ v=8 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact dead062
  · exact dead063
  · exact dead064
  · exact dead065
  · exact dead066

#print axioms fixed_lower_fourteen_seventh_roots_dead

end Actual196C2BOneFixedLowerSevenCertificate
