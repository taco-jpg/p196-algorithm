import P196.Actual196SourceNineE8HighFourthCertificate

/-!
A complete six-column certificate for the guarded incoming-source family.
The existing SixAncestorDead framework is imported with zero helper novelty.
The old symbolic checkpoint d01c28a2 already retained the two source-nine
paths below the first root; that checkpoint was not a proof or an execution.
The 21 literal inverse identities preserve both incoming modes and the
head-ten/source-nine boundary of the unchanged prefixPredecessors.
Every row separates its first and sixth entries. The longest displayed
dependency path has three edges. All kernel decisions await native checking.
-/
namespace Actual196TenTwoThirteenSixCertificate

open SevenColumn Actual196SourceNineE8HighFourthCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem dead00 : SixAncestorDead [1,5,6,7,15,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,5,6,7,15,15] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead01 : SixAncestorDead [1,5,6,7,17,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,5,6,7,17,0] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead02 : SixAncestorDead [1,5,6,7,16,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,5,6,7,16,17] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead03 : SixAncestorDead [1,5,6,7,16,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,5,6,7,16,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead04 : SixAncestorDead [2,10,12,17,18,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,10,12,17,18,16] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead05 : SixAncestorDead [2,10,12,17,18,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,10,12,17,18,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead06 : SixAncestorDead [2,10,12,15,11,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,10,12,15,11,11] = [[1,5,6,7,15,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead00

private theorem dead07 : SixAncestorDead [2,10,12,15,14,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,10,12,15,14,1] = [[1,5,6,7,17,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead01

private theorem dead08 : SixAncestorDead [2,10,12,15,13,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,10,12,15,13,16] = [[1,5,6,7,16,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead02

private theorem dead09 : SixAncestorDead [2,10,12,15,13,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,10,12,15,13,18] = [[1,5,6,7,16,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead03

private theorem dead10 : SixAncestorDead [5,1,6,12,4,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,1,6,12,4,4] = [[2,10,12,15,11,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead06

private theorem dead11 : SixAncestorDead [5,1,6,12,9,3] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,1,6,12,9,3] = [[2,10,12,15,14,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead07

private theorem dead12 : SixAncestorDead [5,1,6,12,8,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,1,6,12,8,14] = [[2,10,12,15,13,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead08

private theorem dead13 : SixAncestorDead [5,1,6,12,8,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,1,6,12,8,18] = [[2,10,12,15,13,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead09

private theorem dead14 : SixAncestorDead [5,1,6,16,18,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,1,6,16,18,13] = [[2,10,12,17,18,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead04

private theorem dead15 : SixAncestorDead [5,1,6,16,18,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,1,6,16,18,18] = [[2,10,12,17,18,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead05

private theorem dead16 : SixAncestorDead [10,2,13,4,9,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [10,2,13,4,9,8] = [[5,1,6,12,4,4],[5,1,6,12,9,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with hs | hs
    · subst s
      exact dead10
    · subst s
      exact dead11

private theorem dead17 : SixAncestorDead [10,2,13,4,18,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [10,2,13,4,18,8] = [[5,1,6,12,8,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead12

private theorem dead18 : SixAncestorDead [10,2,13,4,18,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [10,2,13,4,18,17] = [[5,1,6,12,8,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead13

private theorem dead19 : SixAncestorDead [10,2,13,13,18,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [10,2,13,13,18,8] = [[5,1,6,16,18,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead14

private theorem dead20 : SixAncestorDead [10,2,13,13,18,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [10,2,13,13,18,17] = [[5,1,6,16,18,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead15

theorem ten_two_thirteen_guarded_six_dead
    (c d e : Nat) (hc : c<2) (hd : d<2) (he : e<2)
    (hzero : d=0 → c=0 ∧ e=0) :
    SixAncestorDead [10,2,13,4+9*c,9+9*d,8+9*e] := by
  by_cases hd0 : d=0
  · obtain ⟨hc0,he0⟩ := hzero hd0
    simpa only [hd0,hc0,he0,Nat.mul_zero,Nat.add_zero] using dead16
  · have hd1 : d=1 := by omega
    rcases (show c=0 ∨ c=1 by omega) with rfl | rfl <;>
      rcases (show e=0 ∨ e=1 by omega) with rfl | rfl
    · simpa only [hd1,Nat.reduceMul,Nat.reduceAdd] using dead17
    · simpa only [hd1,Nat.reduceMul,Nat.reduceAdd] using dead18
    · simpa only [hd1,Nat.reduceMul,Nat.reduceAdd] using dead19
    · simpa only [hd1,Nat.reduceMul,Nat.reduceAdd] using dead20

#print axioms ten_two_thirteen_guarded_six_dead

end Actual196TenTwoThirteenSixCertificate
