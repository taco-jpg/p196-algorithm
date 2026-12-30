import P196.Automata.Actual196.FoldedDFA.FortyFiveStateLowerBound.MlFc
import P196.Automata.Actual196.FoldedDFA.FortyFiveStateLowerBound.MlFk
import P196.Automata.Actual196.FoldedDFA.FortyFiveStateLowerBound.MlLa

namespace Fusion196.FortyFive
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def eqsMlRoot0 : List (P × P) := [([11,0],[6,14,14,10,11,16]), ([3],[5,2])]
def movesMlRoot0 : List JointMove := [
  .swap [11,0] [6,14,14,10,11,16] ⟨[15,8], none⟩,
  .forward ⟨[13,9,10,2,4,14,11,17], none⟩,
  .forward ⟨[4,4,1,3,6,9,7,10], some 16⟩,
  .forward ⟨[8,8,2,6,12,18,15,1], some 14⟩,
  .forward ⟨[16,16,4,13,5,18,11,4], some 8⟩,
  .forward ⟨[7,14,11,8,9,14,11,6,12], none⟩,
  .forward ⟨[15,9,3,18,9,9,3,14,5], none⟩,
  .forward ⟨[6,5,13,12,8,9,13,8,10], some 10⟩,
  .forward ⟨[12,11,7,5,18,9,6,18,1], some 2⟩,
  .forward ⟨[3,5,9,12,14,8,16,15,10,3], none⟩,
  .swap [3] [5,2] ⟨[5,9,12,14,8,16,15,10,3], none⟩,
  .forward ⟨[10,4,11,9,5,9,18,13,12,1,7], none⟩,
  .forward ⟨[1,5,6,1,15,15,8,13,7,4,8], some 14⟩,
  .forward ⟨[2,10,12,3,11,11,18,6,15,8,17], some 8⟩,
  .forward ⟨[5,1,5,8,3,4,17,14,10,18,14], some 18⟩,
  .forward ⟨[10,2,10,16,6,9,15,10,2,18,10], some 18⟩,
  .forward ⟨[1,3,3,8,13,16,5,7,3,11,10,10], none⟩,
  .forward ⟨[2,6,6,17,7,13,11,14,7,3,2,2], none⟩,
  .forward ⟨[4,12,13,14,16,7,4,9,15,6,4,4], none⟩,
  .forward ⟨[9,5,8,10,13,15,9,9,10,13,8,8], none⟩,
  .forward ⟨[18,10,17,1,8,12,0,0,2,7,17,16], none⟩,
  .forward ⟨[9,10,9,9,9,11,3,0,2,9,15,15], some 14⟩,
  .forward ⟨[10,0,1,0,0,2,5,3,2,12,5,12,11], none⟩,
  .forward ⟨[1,1,1,1,0,2,7,8,5,5,8,8,5], some 4⟩]
theorem replayMlRoot0_checked : replay eqsMlRoot0 ⟨[11,0,15,8], none⟩ movesMlRoot0 = true := by
  decide +kernel

def eqsMlRoot1 : List (P × P) := [([5,10],[17,9,9,10]), ([12],[5,2])]
def movesMlRoot1 : List JointMove := [
  .swap [5,10] [17,9,9,10] ⟨[7,4], none⟩,
  .forward ⟨[8,8,0,1,8,11], some 8⟩,
  .forward ⟨[16,16,0,2,17,2], some 18⟩,
  .forward ⟨[7,14,7,2,10,10,11], none⟩,
  .forward ⟨[15,8,15,5,1,2,4], none⟩,
  .forward ⟨[6,14,14,11,6,3,6], some 8⟩,
  .forward ⟨[13,9,10,3,13,6,12], some 16⟩,
  .forward ⟨[4,4,1,4,7,10,9,10], none⟩,
  .forward ⟨[8,8,2,8,15,1,0,2], none⟩,
  .forward ⟨[16,16,4,17,10,3,0,4], none⟩,
  .forward ⟨[7,14,11,12,9,4,3,4], some 8⟩,
  .forward ⟨[15,9,4,5,9,9,6,8], some 16⟩,
  .forward ⟨[6,5,14,9,14,18,15,14,15], none⟩,
  .forward ⟨[12,11,9,0,10,18,12,10,12], none⟩,
  .swap [12] [5,2] ⟨[11,9,0,10,18,12,10,12], none⟩,
  .forward ⟨[10,5,2,9,2,1,18,6,2,6], none⟩,
  .forward ⟨[1,6,7,11,11,3,10,15,8,8], some 12⟩,
  .forward ⟨[2,12,15,3,3,8,1,11,17,17], some 4⟩,
  .forward ⟨[5,5,11,7,6,16,3,3,16,15], some 10⟩,
  .forward ⟨[10,11,2,15,13,12,7,7,13,12], some 2⟩,
  .forward ⟨[1,3,4,8,10,7,10,14,11,7,5], none⟩,
  .forward ⟨[2,6,8,17,0,16,1,10,3,15,10], none⟩,
  .forward ⟨[4,12,17,14,2,12,4,0,8,11,2], none⟩,
  .forward ⟨[9,5,16,9,6,4,9,0,17,2,5], none⟩,
  .forward ⟨[18,11,12,9,13,8,18,1,14,5,10], none⟩,
  .forward ⟨[9,11,5,3,4,12,17,10,6,10,6], some 2⟩,
  .forward ⟨[10,1,7,8,7,7,11,9,7,7,7,8], none⟩,
  .forward ⟨[1,2,8,15,15,14,9,1,17,14,14,15], some 16⟩,
  .forward ⟨[2,4,17,11,12,9,9,4,15,10,10,12], some 14⟩,
  .forward ⟨[4,9,15,4,5,9,9,10,11,2,2,6], some 10⟩,
  .forward ⟨[9,9,10,9,11,9,9,1,3,5,4,13], some 0⟩,
  .forward ⟨[10,9,0,1,2,1,9,11,4,8,9,8,4], none⟩,
  .forward ⟨[1,0,10,1,3,3,11,1,6,12,17,17,12], some 8⟩,
  .forward ⟨[2,1,0,3,6,7,2,3,13,5,16,16,5], some 18⟩,
  .forward ⟨[4,2,0,6,12,14,4,7,6,12,13,13,12], some 16⟩,
  .forward ⟨[8,4,0,13,5,9,9,14,13,5,8,8,6], some 14⟩,
  .forward ⟨[16,8,1,6,12,9,9,9,7,11,16,16,13], some 8⟩,
  .forward ⟨[7,15,9,7,9,2,9,9,17,9,9,14,11,12], none⟩,
  .forward ⟨[15,10,9,15,18,5,9,9,15,0,0,10,4,6], none⟩,
  .forward ⟨[6,7,1,6,15,14,15,9,5,6,0,1,5,10], some 12⟩,
  .forward ⟨[12,14,2,13,11,10,11,9,11,12,0,2,11,1], some 6⟩,
  .forward ⟨[3,8,7,6,6,3,3,2,2,5,3,2,4,3,7], none⟩]
theorem replayMlRoot1_checked : replay eqsMlRoot1 ⟨[5,10,7,4], none⟩ movesMlRoot1 = true := by
  decide +kernel
theorem caseMl {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hN : N ≤ 44)
    (hb : List.Pairwise (sep M) (basis [11] [12])) : False := by
  obtain ⟨qFixed1, memFixed1, eqFixed1⟩ := optionsMlFk M hc hs hseed hN hb
  have qFixed1Eq := List.mem_singleton.mp memFixed1
  rw [qFixed1Eq] at eqFixed1
  obtain ⟨qFixed2, memFixed2, eqFixed2⟩ := optionsMlLa M hc hs hseed hN hb
  have qFixed2Eq := List.mem_singleton.mp memFixed2
  rw [qFixed2Eq] at eqFixed2
  obtain ⟨qRoot, memRoot, eqRoot⟩ := optionsMlFc M hc hs hseed hN hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at memRoot
  rcases memRoot with rfl | rfl
  ·
    have hStart := starts_accepted M hc hseed ⟨[11,0,15,8], none⟩ (by decide +kernel)
    refine replay_sound M hc hs eqsMlRoot0 ?_ ⟨[11,0,15,8], none⟩ movesMlRoot0 replayMlRoot0_checked hStart
    intro edge hmEdge
    simp only [eqsMlRoot0, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
    rcases hmEdge with rfl | rfl
    · exact eqFixed2
    · exact eqRoot.symm
  ·
    have hStart := starts_accepted M hc hseed ⟨[5,10,7,4], none⟩ (by decide +kernel)
    refine replay_sound M hc hs eqsMlRoot1 ?_ ⟨[5,10,7,4], none⟩ movesMlRoot1 replayMlRoot1_checked hStart
    intro edge hmEdge
    simp only [eqsMlRoot1, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
    rcases hmEdge with rfl | rfl
    · exact eqFixed1
    · exact eqRoot.symm

end Fusion196.FortyFive
