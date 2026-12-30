import P196.Automata.Actual196.FoldedDFA.FortyFiveStateLowerBound.MfkGkeeg
import P196.Automata.Actual196.FoldedDFA.FortyFiveStateLowerBound.MfkL
import P196.Automata.Actual196.FoldedDFA.FortyFiveStateLowerBound.MfkLa

namespace Fusion196.FortyFive
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def eqsMfkRoot00 : List (P × P) := [([6,14,14,10,11,16],[11,0]), ([11],[5])]
def movesMfkRoot00 : List JointMove := [
  .swap [6,14,14,10,11,16] [11,0] ⟨[16], some 14⟩,
  .swap [11] [5] ⟨[0,16], some 14⟩,
  .forward ⟨[10,1,13], some 10⟩,
  .forward ⟨[1,2,5,5], none⟩]
theorem replayMfkRoot00_checked : replay eqsMfkRoot00 ⟨[6,14,14,10,11,16,16], some 14⟩ movesMfkRoot00 = true := by
  decide +kernel

def eqsMfkRoot01 : List (P × P) := [([5,10],[11,0]), ([11],[5])]
def movesMfkRoot01 : List JointMove := [
  .swap [5,10] [11,0] ⟨[7,4], none⟩,
  .swap [11] [5] ⟨[0,7,4], none⟩]
theorem replayMfkRoot01_checked : replay eqsMfkRoot01 ⟨[5,10,7,4], none⟩ movesMfkRoot01 = true := by
  decide +kernel

def eqsMfkRoot10 : List (P × P) := [([7,16,14],[6,10,4,4,6]), ([17,9,9,10],[11])]
def movesMfkRoot10 : List JointMove := [
  .swap [7,16,14] [6,10,4,4,6] ⟨[6,1], none⟩,
  .forward ⟨[13,0,9,8,12,12,2], none⟩,
  .forward ⟨[4,4,9,17,11,6,5], some 4⟩,
  .forward ⟨[8,9,9,15,3,13,10], some 8⟩,
  .forward ⟨[17,9,9,10,8,7,1], some 18⟩,
  .swap [17,9,9,10] [11] ⟨[8,7,1], some 18⟩,
  .forward ⟨[2,10,15,8,10], none⟩,
  .forward ⟨[5,1,11,18,1], none⟩,
  .forward ⟨[10,3,3,17,3], none⟩,
  .forward ⟨[1,4,6,11,11], some 6⟩,
  .forward ⟨[2,8,13,3,3], some 14⟩,
  .forward ⟨[4,17,6,7,7], some 8⟩,
  .forward ⟨[9,14,13,14,14], some 16⟩,
  .forward ⟨[10,4,9,9,10,12], none⟩,
  .forward ⟨[1,5,14,9,0,4], some 6⟩,
  .forward ⟨[2,11,8,9,1,8], some 12⟩,
  .forward ⟨[5,2,17,18,2,17], some 4⟩,
  .forward ⟨[10,5,15,17,6,14], some 10⟩,
  .forward ⟨[1,6,11,14,14,11,6], none⟩,
  .forward ⟨[2,13,3,10,10,3,13], none⟩,
  .forward ⟨[5,6,8,1,1,8,7], none⟩]
theorem replayMfkRoot10_checked : replay eqsMfkRoot10 ⟨[7,16,14,6,1], none⟩ movesMfkRoot10 = true := by
  decide +kernel

def eqsMfkRoot11 : List (P × P) := [([16,18,14,1],[6,10,4,4,6]), ([17,9,9,10],[11])]
def movesMfkRoot11 : List JointMove := [
  .swap [16,18,14,1] [6,10,4,4,6] ⟨[], some 0⟩,
  .forward ⟨[13,0,9,8,12], some 0⟩,
  .forward ⟨[4,4,9,17,11,3], none⟩,
  .forward ⟨[8,9,9,15,3,7], none⟩,
  .forward ⟨[17,9,9,10,7,14], none⟩,
  .swap [17,9,9,10] [11] ⟨[7,14], none⟩,
  .forward ⟨[2,9,12], some 10⟩,
  .forward ⟨[5,9,5], some 2⟩]
theorem replayMfkRoot11_checked : replay eqsMfkRoot11 ⟨[16,18,14,1], some 0⟩ movesMfkRoot11 = true := by
  decide +kernel
theorem caseMfk {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hN : N ≤ 44)
    (hb : List.Pairwise (sep M) (basis [5,10] [12])) : False := by
  obtain ⟨qRoot, memRoot, eqRoot⟩ := optionsMfkL M hc hs hseed hN hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at memRoot
  rcases memRoot with rfl | rfl
  ·
    obtain ⟨qRoot0, memRoot0, eqRoot0⟩ := optionsMfkLa M hc hs hseed hN hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at memRoot0
    rcases memRoot0 with rfl | rfl
    ·
      have hStart := starts_accepted M hc hseed ⟨[6,14,14,10,11,16,16], some 14⟩ (by decide +kernel)
      refine replay_sound M hc hs eqsMfkRoot00 ?_ ⟨[6,14,14,10,11,16,16], some 14⟩ movesMfkRoot00 replayMfkRoot00_checked hStart
      intro edge hmEdge
      simp only [eqsMfkRoot00, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
      rcases hmEdge with rfl | rfl
      · exact eqRoot0.symm
      · exact eqRoot
    ·
      have hStart := starts_accepted M hc hseed ⟨[5,10,7,4], none⟩ (by decide +kernel)
      refine replay_sound M hc hs eqsMfkRoot01 ?_ ⟨[5,10,7,4], none⟩ movesMfkRoot01 replayMfkRoot01_checked hStart
      intro edge hmEdge
      simp only [eqsMfkRoot01, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
      rcases hmEdge with rfl | rfl
      · exact eqRoot0.symm
      · exact eqRoot
  ·
    obtain ⟨qRoot1, memRoot1, eqRoot1⟩ := optionsMfkGkeeg M hc hs hseed hN hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at memRoot1
    rcases memRoot1 with rfl | rfl
    ·
      have hStart := starts_accepted M hc hseed ⟨[7,16,14,6,1], none⟩ (by decide +kernel)
      refine replay_sound M hc hs eqsMfkRoot10 ?_ ⟨[7,16,14,6,1], none⟩ movesMfkRoot10 replayMfkRoot10_checked hStart
      intro edge hmEdge
      simp only [eqsMfkRoot10, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
      rcases hmEdge with rfl | rfl
      · exact eqRoot1.symm
      · exact eqRoot.symm
    ·
      have hStart := starts_accepted M hc hseed ⟨[16,18,14,1], some 0⟩ (by decide +kernel)
      refine replay_sound M hc hs eqsMfkRoot11 ?_ ⟨[16,18,14,1], some 0⟩ movesMfkRoot11 replayMfkRoot11_checked hStart
      intro edge hmEdge
      simp only [eqsMfkRoot11, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
      rcases hmEdge with rfl | rfl
      · exact eqRoot1.symm
      · exact eqRoot.symm

end Fusion196.FortyFive
