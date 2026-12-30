import P196.Actual196SourceNineE8HighFourthCertificate

/-!
The three displayed rows close only the nongrowing source of the common
[10,2,4,4,9,8] row. The ordinary complete predecessor relation is retained
at each source row. The common row itself is not asserted dead.

The final identity uses only noOverflowPred and will be consumed with the
actual nongrowing map. These seven finite obligations await first native
verification; no external predecessor search is used in this source.
The SixAncestorDead assembly follows the accepted high-fourth framework
and receives no separate helper credit.
-/
namespace Actual196TenTwoFourCommonNongrowingCertificate

open SevenColumn Actual196SourceNineE8HighFourthCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem last_dead : SixAncestorDead [1,5,5,5,5,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [1,5,5,5,5,18]=[] := by
      decide +kernel
    rw [hprev] at hs
    cases hs

private theorem middle_dead : SixAncestorDead [2,10,10,10,11,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [2,10,10,10,11,16]=
        [[1,5,5,5,5,18]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact last_dead

theorem common_nongrowing_source_dead :
    SixAncestorDead [5,1,2,2,4,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have hprev : prefixPredecessors [5,1,2,2,4,14]=
        [[2,10,10,10,11,16]] := by
      decide +kernel
    rw [hprev] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [hs]
    exact middle_dead

theorem common_nongrowing_predecessors :
    noOverflowPred [10,2,4,4,9,8] 0 0=[[5,1,2,2,4,14]] := by
  decide +kernel

#print axioms common_nongrowing_source_dead
#print axioms common_nongrowing_predecessors

end Actual196TenTwoFourCommonNongrowingCertificate
