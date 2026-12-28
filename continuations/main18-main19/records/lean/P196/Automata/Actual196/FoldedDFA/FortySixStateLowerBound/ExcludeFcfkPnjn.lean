import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.RowHq
import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.RowL
import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.RowM

namespace Fusion196.FortySix
open Fusion196.FortyFive
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent107.FoldedDFA.Encoding Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def eqsFcfkPnjnRoot000 : List (P × P) := [([7,16],[1,7]), ([11],[5])]
def movesFcfkPnjnRoot000 : List JointMove := [
  .swap [7,16] [1,7] ⟨[14,6,1], none⟩,
  .forward ⟨[2,15,8,13,2], none⟩,
  .forward ⟨[5,10,18,6,5], none⟩,
  .forward ⟨[11,1,17,13,10], none⟩,
  .swap [11] [5] ⟨[1,17,13,10], none⟩,
  .forward ⟨[10,3,15,8,2], none⟩,
  .forward ⟨[1,4,9,14,10], some 4⟩,
  .forward ⟨[2,9,9,9,1], some 10⟩,
  .forward ⟨[4,18,18,18,3], some 0⟩,
  .forward ⟨[9,17,18,17,7], some 0⟩,
  .forward ⟨[10,7,17,17,15,7], none⟩,
  .forward ⟨[1,8,15,16,14,13], some 14⟩,
  .forward ⟨[2,17,11,14,10,8], some 10⟩,
  .forward ⟨[5,15,4,10,1,18], some 0⟩,
  .forward ⟨[11,10,10,0,4,16], some 2⟩,
  .forward ⟨[2,3,2,1,4,11,9], none⟩,
  .forward ⟨[4,6,4,2,9,3,0], none⟩]
theorem replayFcfkPnjnRoot000_checked : replay eqsFcfkPnjnRoot000 ⟨[7,16,14,6,1], none⟩ movesFcfkPnjnRoot000 = true := by
  decide +kernel

def eqsFcfkPnjnRoot001 : List (P × P) := [([4,4,13],[7,16]), ([12],[15,8,15])]
def movesFcfkPnjnRoot001 : List JointMove := [
  .swap [4,4,13] [7,16] ⟨[9], some 14⟩,
  .forward ⟨[15,13,0], some 10⟩,
  .forward ⟨[6,10,4,1], none⟩,
  .forward ⟨[13,0,9,2], none⟩,
  .forward ⟨[4,4,9,11], some 4⟩,
  .forward ⟨[8,9,9,2], some 10⟩,
  .forward ⟨[16,18,18,5], some 0⟩,
  .forward ⟨[7,16,18,14,5], none⟩,
  .forward ⟨[15,13,18,9,11], none⟩,
  .forward ⟨[6,10,13,9,2], some 4⟩,
  .forward ⟨[13,1,7,9,5], some 8⟩,
  .forward ⟨[4,5,8,16,14,13], none⟩,
  .forward ⟨[8,10,17,13,10,8], none⟩,
  .forward ⟨[17,1,16,8,1,17], none⟩,
  .forward ⟨[8,9,8,15,9,9], some 16⟩,
  .forward ⟨[16,18,17,11,0,0], some 14⟩,
  .forward ⟨[7,16,17,10,2,0,5], none⟩,
  .forward ⟨[15,13,16,1,5,0,10], none⟩,
  .forward ⟨[6,10,11,8,6,5,1], some 2⟩,
  .forward ⟨[13,1,3,17,12,10,2], some 4⟩,
  .forward ⟨[4,5,4,11,11,4,3,6], none⟩,
  .forward ⟨[8,10,9,3,3,9,6,12], none⟩,
  .forward ⟨[17,0,9,7,6,18,13,5], none⟩,
  .forward ⟨[8,8,9,16,13,15,13,9], some 10⟩,
  .forward ⟨[16,17,9,13,8,12,8,0], some 2⟩,
  .forward ⟨[7,15,8,4,12,11,11,8,2], none⟩,
  .forward ⟨[15,10,17,9,5,4,3,17,4], none⟩,
  .forward ⟨[6,7,9,7,15,9,7,11,12], some 8⟩,
  .forward ⟨[12,14,18,15,10,9,16,3,5], some 18⟩,
  .swap [12] [15,8,15] ⟨[14,18,15,10,9,16,3,5], some 18⟩,
  .forward ⟨[6,14,14,11,14,15,7,1,7,10,8,14], none⟩,
  .forward ⟨[13,9,10,4,10,11,15,2,15,0,18,9], none⟩,
  .forward ⟨[4,4,1,5,5,3,8,8,8,6,9,9], some 0⟩]
theorem replayFcfkPnjnRoot001_checked : replay eqsFcfkPnjnRoot001 ⟨[4,4,13,9], some 14⟩ movesFcfkPnjnRoot001 = true := by
  decide +kernel

def eqsFcfkPnjnRoot01 : List (P × P) := [([15,8,15],[12]), ([12],[5,2])]
def movesFcfkPnjnRoot01 : List JointMove := [
  .swap [15,8,15] [12] ⟨[4,7,9,7], none⟩,
  .swap [12] [5,2] ⟨[4,7,9,7], none⟩]
theorem replayFcfkPnjnRoot01_checked : replay eqsFcfkPnjnRoot01 ⟨[15,8,15,4,7,9,7], none⟩ movesFcfkPnjnRoot01 = true := by
  decide +kernel

def eqsFcfkPnjnRoot1 : List (P × P) := [([11],[17,9,9,10]), ([15,8,15],[12])]
def movesFcfkPnjnRoot1 : List JointMove := [
  .swap [11] [17,9,9,10] ⟨[0,15,8], none⟩,
  .forward ⟨[8,8,0,1,1,6,14], some 16⟩,
  .forward ⟨[16,16,0,2,2,13,9], some 14⟩,
  .forward ⟨[7,14,7,2,4,6,4,5], none⟩,
  .forward ⟨[15,8,15,4,8,12,8,10], none⟩,
  .swap [15,8,15] [12] ⟨[4,8,12,8,10], none⟩,
  .forward ⟨[3,7,12,11,11,9], some 2⟩,
  .forward ⟨[6,15,5,4,3,9], some 6⟩,
  .forward ⟨[13,10,11,8,6,18], some 12⟩,
  .forward ⟨[4,5,3,10,14,15,12], none⟩,
  .forward ⟨[8,10,7,1,10,12,6], none⟩,
  .forward ⟨[17,0,15,3,1,5,13], none⟩,
  .forward ⟨[8,8,6,9,4,6,9], some 8⟩]
theorem replayFcfkPnjnRoot1_checked : replay eqsFcfkPnjnRoot1 ⟨[11,0,15,8], none⟩ movesFcfkPnjnRoot1 = true := by
  decide +kernel
theorem excludeFcfkPnjn {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hN : N ≤ 45)
    (hm : M.run M.start [12] = M.run M.start [15,8,15])
    (hb : List.Pairwise (sep M) ([15,13,9,13] :: (basis [5,10] [5,2]))) : False := by
  obtain ⟨qRoot, memRoot, eqRoot⟩ := options45 M hN ([15,13,9,13] :: (basis [5,10] [5,2])) (by decide +kernel) hb
    [11] [[5], [17,9,9,10]] bannedL
    (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ directL_checked)
    (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at memRoot
  rcases memRoot with rfl | rfl
  ·
    obtain ⟨qRoot0, memRoot0, eqRoot0⟩ := options45 M hN ([15,13,9,13] :: (basis [5,10] [5,2])) (by decide +kernel) hb
      [12] [[15,8,15], [5,2]] bannedM
      (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ directM_checked)
      (by decide +kernel)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at memRoot0
    rcases memRoot0 with rfl | rfl
    ·
      obtain ⟨qRoot00, memRoot00, eqRoot00⟩ := options45 M hN ([15,13,9,13] :: (basis [5,10] [5,2])) (by decide +kernel) hb
        [7,16] [[1,7], [4,4,13]] bannedHq
        (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ directHq_checked)
        (by decide +kernel)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at memRoot00
      rcases memRoot00 with rfl | rfl
      ·
        have hStart := starts_accepted M hc hseed ⟨[7,16,14,6,1], none⟩ (by decide +kernel)
        refine replay_sound M hc hs eqsFcfkPnjnRoot000 ?_ ⟨[7,16,14,6,1], none⟩ movesFcfkPnjnRoot000 replayFcfkPnjnRoot000_checked hStart
        intro edge hmEdge
        simp only [eqsFcfkPnjnRoot000, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
        rcases hmEdge with rfl | rfl
        · exact eqRoot00
        · exact eqRoot
      ·
        have hStart := starts_accepted M hc hseed ⟨[4,4,13,9], some 14⟩ (by decide +kernel)
        refine replay_sound M hc hs eqsFcfkPnjnRoot001 ?_ ⟨[4,4,13,9], some 14⟩ movesFcfkPnjnRoot001 replayFcfkPnjnRoot001_checked hStart
        intro edge hmEdge
        simp only [eqsFcfkPnjnRoot001, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
        rcases hmEdge with rfl | rfl
        · exact eqRoot00.symm
        · exact eqRoot0
    ·
      have hStart := starts_accepted M hc hseed ⟨[15,8,15,4,7,9,7], none⟩ (by decide +kernel)
      refine replay_sound M hc hs eqsFcfkPnjnRoot01 ?_ ⟨[15,8,15,4,7,9,7], none⟩ movesFcfkPnjnRoot01 replayFcfkPnjnRoot01_checked hStart
      intro edge hmEdge
      simp only [eqsFcfkPnjnRoot01, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
      rcases hmEdge with rfl | rfl
      · exact hm.symm
      · exact eqRoot0
  ·
    have hStart := starts_accepted M hc hseed ⟨[11,0,15,8], none⟩ (by decide +kernel)
    refine replay_sound M hc hs eqsFcfkPnjnRoot1 ?_ ⟨[11,0,15,8], none⟩ movesFcfkPnjnRoot1 replayFcfkPnjnRoot1_checked hStart
    intro edge hmEdge
    simp only [eqsFcfkPnjnRoot1, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
    rcases hmEdge with rfl | rfl
    · exact eqRoot
    · exact hm.symm

end Fusion196.FortySix
