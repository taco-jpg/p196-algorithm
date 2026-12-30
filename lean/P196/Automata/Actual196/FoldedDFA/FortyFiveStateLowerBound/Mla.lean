import P196.Automata.Actual196.FoldedDFA.FortyFiveStateLowerBound.MlaHohcd
import P196.Automata.Actual196.FoldedDFA.FortyFiveStateLowerBound.MlaIjjpee
import P196.Automata.Actual196.FoldedDFA.FortyFiveStateLowerBound.MlaKgo
import P196.Automata.Actual196.FoldedDFA.FortyFiveStateLowerBound.MlaNh
import P196.Automata.Actual196.FoldedDFA.FortyFiveStateLowerBound.MlaSh

namespace Fusion196.FortyFive
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def eqsMlaRoot0 : List (P × P) := [([7,14,7,2,3],[16,18,14]), ([13,7],[17,9,9,10,9,8]), ([17,9,9,10,9,8],[8,9,9,15,4,4])]
def movesMlaRoot0 : List JointMove := [
  .swap [7,14,7,2,3] [16,18,14] ⟨[9,13], none⟩,
  .forward ⟨[7,16,14,5,4], some 8⟩,
  .forward ⟨[15,13,9,11,8], some 16⟩,
  .forward ⟨[6,10,4,2,10,15], none⟩,
  .forward ⟨[13,0,9,5,1,12], none⟩,
  .forward ⟨[4,4,9,14,6,4], some 6⟩,
  .forward ⟨[8,9,9,8,13,8], some 12⟩,
  .forward ⟨[16,18,18,17,6,18], some 4⟩,
  .forward ⟨[7,16,18,17,14,15,13], none⟩,
  .forward ⟨[15,13,18,16,10,12,8], none⟩,
  .forward ⟨[6,10,13,16,8,4,11], some 16⟩,
  .forward ⟨[13,1,8,13,17,9,3], some 14⟩,
  .forward ⟨[4,5,9,12,12,7,13,8], none⟩,
  .forward ⟨[8,11,9,5,5,16,6,17], none⟩,
  .forward ⟨[17,2,9,11,11,12,14,15], none⟩,
  .forward ⟨[8,10,12,1,4,5,8,11], some 12⟩,
  .forward ⟨[17,1,5,3,8,10,17,3], some 6⟩,
  .forward ⟨[8,9,6,8,11,9,9,11,9], none⟩,
  .forward ⟨[16,18,12,17,3,0,0,4,0], none⟩,
  .forward ⟨[7,16,12,11,11,3,0,4,4], some 0⟩,
  .forward ⟨[15,13,6,4,3,7,0,8,8], some 0⟩,
  .forward ⟨[6,10,10,10,7,10,7,8,16,8], none⟩,
  .forward ⟨[13,1,2,1,16,0,15,17,12,17], none⟩,
  .forward ⟨[4,5,3,3,8,7,6,14,11,11], some 16⟩,
  .forward ⟨[8,10,6,6,16,14,13,9,4,4], some 14⟩,
  .forward ⟨[17,0,13,13,13,10,7,9,9,9], some 8⟩,
  .forward ⟨[8,8,4,8,8,5,8,16,18,18,17], none⟩,
  .forward ⟨[16,16,8,16,16,10,17,13,18,18,16], none⟩,
  .forward ⟨[7,14,15,15,14,8,9,12,13,18,16], some 14⟩,
  .forward ⟨[15,9,12,12,9,18,9,5,8,18,14], some 10⟩,
  .forward ⟨[6,6,3,6,3,9,8,15,13,17,14,6], none⟩,
  .forward ⟨[12,12,6,12,6,18,17,11,8,16,9,13], none⟩,
  .forward ⟨[3,6,9,9,9,15,17,10,10,15,7,4], some 8⟩,
  .forward ⟨[6,13,9,9,9,11,16,2,2,11,15,8], some 16⟩,
  .forward ⟨[13,7,0,0,0,4,13,5,5,3,11,18], some 12⟩,
  .swap [13,7] [17,9,9,10,9,8] ⟨[0,0,0,4,13,5,5,3,11,18], some 12⟩,
  .swap [17,9,9,10,9,8] [8,9,9,15,4,4] ⟨[0,0,0,4,13,5,5,3,11,18], some 12⟩,
  .forward ⟨[17,9,9,10,9,8,0,0,0,9,6,11,10,7,3,18], some 6⟩,
  .swap [17,9,9,10,9,8] [8,9,9,15,4,4] ⟨[0,0,0,9,6,11,10,7,3,18], some 6⟩,
  .forward ⟨[17,9,9,10,9,8,0,0,0,18,13,3,1,15,7,16], some 14⟩,
  .forward ⟨[8,8,0,1,0,18,8,0,0,9,13,7,4,7,13,14,12], none⟩,
  .forward ⟨[16,16,0,2,1,16,17,0,1,9,6,15,8,15,7,10,6], none⟩,
  .forward ⟨[7,14,7,2,3,8,15,8,1,10,15,12,14,14,13,8,7], some 12⟩,
  .swap [7,14,7,2,3] [16,18,14] ⟨[8,15,8,1,10,15,12,14,14,13,8,7], some 12⟩,
  .forward ⟨[7,16,14,13,14,14,9,2,7,9,8,10,9,12,15,10], none⟩,
  .forward ⟨[15,13,10,8,10,9,9,5,14,18,17,1,0,6,12,2], none⟩,
  .forward ⟨[6,10,5,9,9,0,9,15,10,14,17,9,1,6,9,5], some 4⟩,
  .forward ⟨[13,0,11,18,18,1,9,11,2,10,15,9,3,12,18,10], some 8⟩,
  .forward ⟨[4,4,2,11,18,10,11,1,4,3,7,5,13,6,12,10,9], none⟩,
  .forward ⟨[8,8,5,3,18,2,3,3,8,6,14,11,6,14,5,2,0], none⟩,
  .forward ⟨[16,16,10,7,16,5,6,6,16,13,9,3,14,8,11,4,0], none⟩,
  .forward ⟨[7,14,8,8,14,12,11,12,13,11,3,13,8,13,10,6,4], some 0⟩,
  .forward ⟨[15,8,17,17,9,6,4,6,8,3,8,6,18,7,1,13,8], some 0⟩,
  .forward ⟨[6,14,16,16,7,16,10,10,14,11,11,14,15,16,8,5,12,8], none⟩,
  .forward ⟨[13,9,14,13,16,13,2,2,10,4,4,10,12,13,17,11,4,17], none⟩,
  .forward ⟨[4,4,5,9,11,11,6,4,3,5,8,5,4,7,12,10,6,12], some 16⟩,
  .forward ⟨[8,8,11,9,3,3,13,8,6,10,16,10,8,15,5,1,14,5], some 14⟩,
  .forward ⟨[16,17,2,9,7,7,6,17,13,1,14,1,18,10,11,3,8,12], some 8⟩,
  .forward ⟨[7,15,10,11,16,14,13,14,12,5,6,6,10,10,3,5,11,11,11], none⟩,
  .forward ⟨[15,11,2,4,14,10,8,10,5,11,12,13,1,1,7,11,3,4,4], none⟩,
  .forward ⟨[6,8,4,6,9,6,9,9,6,7,5,7,5,2,8,9,5,7,8], some 8⟩]
theorem replayMlaRoot0_checked : replay eqsMlaRoot0 ⟨[7,14,7,2,3,9,13], none⟩ movesMlaRoot0 = true := by
  decide +kernel

def eqsMlaRoot1 : List (P × P) := [([7,14,7,2,3],[8,9,7,0]), ([16,18,14,1],[18,7]), ([10,6,14],[4,4,13,9])]
def movesMlaRoot1 : List JointMove := [
  .swap [7,14,7,2,3] [8,9,7,0] ⟨[9,13], none⟩,
  .forward ⟨[16,18,14,1,9,7], none⟩,
  .swap [16,18,14,1] [18,7] ⟨[9,7], none⟩,
  .forward ⟨[9,16,16,16], some 14⟩,
  .forward ⟨[10,6,14,14,12], none⟩,
  .swap [10,6,14] [4,4,13,9] ⟨[14,12], none⟩,
  .forward ⟨[8,9,7,0,10,6], none⟩,
  .forward ⟨[16,18,14,1,0,13], none⟩,
  .swap [16,18,14,1] [18,7] ⟨[0,13], none⟩,
  .forward ⟨[9,16,7,4], some 8⟩,
  .forward ⟨[10,6,14,11,12], none⟩,
  .swap [10,6,14] [4,4,13,9] ⟨[11,12], none⟩,
  .forward ⟨[8,9,7,0,4,6], none⟩]
theorem replayMlaRoot1_checked : replay eqsMlaRoot1 ⟨[7,14,7,2,3,9,13], none⟩ movesMlaRoot1 = true := by
  decide +kernel
theorem caseMla {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hN : N ≤ 44)
    (hb : List.Pairwise (sep M) (basis [11,0] [12])) : False := by
  obtain ⟨qFixed1, memFixed1, eqFixed1⟩ := optionsMlaIjjpee M hc hs hseed hN hb
  have qFixed1Eq := List.mem_singleton.mp memFixed1
  rw [qFixed1Eq] at eqFixed1
  obtain ⟨qFixed2, memFixed2, eqFixed2⟩ := optionsMlaKgo M hc hs hseed hN hb
  have qFixed2Eq := List.mem_singleton.mp memFixed2
  rw [qFixed2Eq] at eqFixed2
  obtain ⟨qFixed3, memFixed3, eqFixed3⟩ := optionsMlaNh M hc hs hseed hN hb
  have qFixed3Eq := List.mem_singleton.mp memFixed3
  rw [qFixed3Eq] at eqFixed3
  obtain ⟨qFixed4, memFixed4, eqFixed4⟩ := optionsMlaSh M hc hs hseed hN hb
  have qFixed4Eq := List.mem_singleton.mp memFixed4
  rw [qFixed4Eq] at eqFixed4
  obtain ⟨qRoot, memRoot, eqRoot⟩ := optionsMlaHohcd M hc hs hseed hN hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at memRoot
  rcases memRoot with rfl | rfl
  ·
    have hStart := starts_accepted M hc hseed ⟨[7,14,7,2,3,9,13], none⟩ (by decide +kernel)
    refine replay_sound M hc hs eqsMlaRoot0 ?_ ⟨[7,14,7,2,3,9,13], none⟩ movesMlaRoot0 replayMlaRoot0_checked hStart
    intro edge hmEdge
    simp only [eqsMlaRoot0, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
    rcases hmEdge with rfl | rfl | rfl
    · exact eqRoot
    · exact eqFixed3
    · exact eqFixed1.symm
  ·
    have hStart := starts_accepted M hc hseed ⟨[7,14,7,2,3,9,13], none⟩ (by decide +kernel)
    refine replay_sound M hc hs eqsMlaRoot1 ?_ ⟨[7,14,7,2,3,9,13], none⟩ movesMlaRoot1 replayMlaRoot1_checked hStart
    intro edge hmEdge
    simp only [eqsMlaRoot1, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
    rcases hmEdge with rfl | rfl | rfl
    · exact eqRoot
    · exact eqFixed4.symm
    · exact eqFixed2

end Fusion196.FortyFive
