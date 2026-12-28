import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.RowFk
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

def eqsFclaPnjnRoot000 : List (P × P) := [([5,10],[17,9,9,10]), ([15,8,15],[12])]
def movesFclaPnjnRoot000 : List JointMove := [
  .swap [5,10] [17,9,9,10] ⟨[7,4], none⟩,
  .forward ⟨[8,8,0,1,8,11], some 8⟩,
  .forward ⟨[16,16,0,2,17,2], some 18⟩,
  .forward ⟨[7,14,7,2,10,10,11], none⟩,
  .forward ⟨[15,8,15,5,1,2,4], none⟩,
  .swap [15,8,15] [12] ⟨[5,1,2,4], none⟩,
  .forward ⟨[3,8,6,3,6], some 8⟩]
theorem replayFclaPnjnRoot000_checked : replay eqsFclaPnjnRoot000 ⟨[5,10,7,4], none⟩ movesFclaPnjnRoot000 = true := by
  decide +kernel

def eqsFclaPnjnRoot001 : List (P × P) := [([5,10],[11,0]), ([11],[5])]
def movesFclaPnjnRoot001 : List JointMove := [
  .swap [5,10] [11,0] ⟨[7,4], none⟩,
  .swap [11] [5] ⟨[0,7,4], none⟩]
theorem replayFclaPnjnRoot001_checked : replay eqsFclaPnjnRoot001 ⟨[5,10,7,4], none⟩ movesFclaPnjnRoot001 = true := by
  decide +kernel

def eqsFclaPnjnRoot01 : List (P × P) := [([15,8,15],[12]), ([12],[5,2])]
def movesFclaPnjnRoot01 : List JointMove := [
  .swap [15,8,15] [12] ⟨[4,7,9,7], none⟩,
  .swap [12] [5,2] ⟨[4,7,9,7], none⟩]
theorem replayFclaPnjnRoot01_checked : replay eqsFclaPnjnRoot01 ⟨[15,8,15,4,7,9,7], none⟩ movesFclaPnjnRoot01 = true := by
  decide +kernel

def eqsFclaPnjnRoot1 : List (P × P) := [([11],[17,9,9,10]), ([15,8,15],[12])]
def movesFclaPnjnRoot1 : List JointMove := [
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
theorem replayFclaPnjnRoot1_checked : replay eqsFclaPnjnRoot1 ⟨[11,0,15,8], none⟩ movesFclaPnjnRoot1 = true := by
  decide +kernel
theorem excludeFclaPnjn {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hN : N ≤ 45)
    (hm : M.run M.start [12] = M.run M.start [15,8,15])
    (hb : List.Pairwise (sep M) ([15,13,9,13] :: (basis [11,0] [5,2]))) : False := by
  obtain ⟨qRoot, memRoot, eqRoot⟩ := options45 M hN ([15,13,9,13] :: (basis [11,0] [5,2])) (by decide +kernel) hb
    [11] [[5], [17,9,9,10]] bannedL
    (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ directL_checked)
    (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at memRoot
  rcases memRoot with rfl | rfl
  ·
    obtain ⟨qRoot0, memRoot0, eqRoot0⟩ := options45 M hN ([15,13,9,13] :: (basis [11,0] [5,2])) (by decide +kernel) hb
      [12] [[15,8,15], [5,2]] bannedM
      (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ directM_checked)
      (by decide +kernel)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at memRoot0
    rcases memRoot0 with rfl | rfl
    ·
      obtain ⟨qRoot00, memRoot00, eqRoot00⟩ := options45 M hN ([15,13,9,13] :: (basis [11,0] [5,2])) (by decide +kernel) hb
        [5,10] [[17,9,9,10], [11,0]] bannedFk
        (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ directFk_checked)
        (by decide +kernel)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at memRoot00
      rcases memRoot00 with rfl | rfl
      ·
        have hStart := starts_accepted M hc hseed ⟨[5,10,7,4], none⟩ (by decide +kernel)
        refine replay_sound M hc hs eqsFclaPnjnRoot000 ?_ ⟨[5,10,7,4], none⟩ movesFclaPnjnRoot000 replayFclaPnjnRoot000_checked hStart
        intro edge hmEdge
        simp only [eqsFclaPnjnRoot000, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
        rcases hmEdge with rfl | rfl
        · exact eqRoot00
        · exact eqRoot0.symm
      ·
        have hStart := starts_accepted M hc hseed ⟨[5,10,7,4], none⟩ (by decide +kernel)
        refine replay_sound M hc hs eqsFclaPnjnRoot001 ?_ ⟨[5,10,7,4], none⟩ movesFclaPnjnRoot001 replayFclaPnjnRoot001_checked hStart
        intro edge hmEdge
        simp only [eqsFclaPnjnRoot001, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
        rcases hmEdge with rfl | rfl
        · exact eqRoot00
        · exact eqRoot
    ·
      have hStart := starts_accepted M hc hseed ⟨[15,8,15,4,7,9,7], none⟩ (by decide +kernel)
      refine replay_sound M hc hs eqsFclaPnjnRoot01 ?_ ⟨[15,8,15,4,7,9,7], none⟩ movesFclaPnjnRoot01 replayFclaPnjnRoot01_checked hStart
      intro edge hmEdge
      simp only [eqsFclaPnjnRoot01, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
      rcases hmEdge with rfl | rfl
      · exact hm.symm
      · exact eqRoot0
  ·
    have hStart := starts_accepted M hc hseed ⟨[11,0,15,8], none⟩ (by decide +kernel)
    refine replay_sound M hc hs eqsFclaPnjnRoot1 ?_ ⟨[11,0,15,8], none⟩ movesFclaPnjnRoot1 replayFclaPnjnRoot1_checked hStart
    intro edge hmEdge
    simp only [eqsFclaPnjnRoot1, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
    rcases hmEdge with rfl | rfl
    · exact eqRoot
    · exact hm.symm

end Fusion196.FortySix
