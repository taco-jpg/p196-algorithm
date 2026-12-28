import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.RowM
import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.RowPnjn

namespace Fusion196.FortySix
open Fusion196.FortyFive
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent107.FoldedDFA.Encoding Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def eqsFclFkRoot00 : List (P × P) := [([6,10],[15,13,9,13]), ([15,8,15],[12])]
def movesFclFkRoot00 : List JointMove := [
  .swap [6,10] [15,13,9,13] ⟨[4,4,6], some 4⟩,
  .forward ⟨[6,10,4,4,8,8,10,10], none⟩,
  .forward ⟨[13,0,9,8,16,17,1,2], none⟩,
  .forward ⟨[4,4,9,17,15,15,9,3], some 4⟩,
  .forward ⟨[8,9,9,15,12,11,9,7], some 8⟩,
  .forward ⟨[17,9,9,11,6,3,9,15], some 16⟩,
  .forward ⟨[8,8,0,2,8,9,13,5,13], none⟩,
  .forward ⟨[16,16,0,4,17,9,6,12,7], none⟩,
  .forward ⟨[7,14,7,4,12,7,16,9,10], some 14⟩,
  .forward ⟨[15,8,15,9,4,16,13,0,2], some 10⟩,
  .swap [15,8,15] [12] ⟨[9,4,16,13,0,2], some 10⟩,
  .forward ⟨[3,2,14,11,11,4,2,3], none⟩,
  .forward ⟨[6,5,9,4,3,9,4,6], none⟩]
theorem replayFclFkRoot00_checked : replay eqsFclFkRoot00 ⟨[6,10,4,4,6], some 4⟩ movesFclFkRoot00 = true := by
  decide +kernel

def eqsFclFkRoot01 : List (P × P) := [([9,16],[15,13,9,13]), ([15,8,15],[12])]
def movesFclFkRoot01 : List JointMove := [
  .swap [9,16] [15,13,9,13] ⟨[7], none⟩,
  .forward ⟨[6,10,4,4,11], some 14⟩,
  .forward ⟨[13,0,9,9,3], some 10⟩,
  .forward ⟨[4,4,9,18,12,4], none⟩,
  .forward ⟨[8,9,9,17,5,9], none⟩,
  .forward ⟨[17,9,9,14,11,18], none⟩,
  .forward ⟨[8,8,0,5,7,11], some 18⟩,
  .forward ⟨[16,16,0,10,15,3], some 18⟩,
  .forward ⟨[7,14,7,1,7,9,12], none⟩,
  .forward ⟨[15,8,15,2,15,9,5], none⟩,
  .swap [15,8,15] [12] ⟨[2,15,9,5], none⟩,
  .forward ⟨[3,5,8,5,15], some 10⟩,
  .forward ⟨[6,10,16,11,11], some 2⟩,
  .forward ⟨[13,1,14,4,3], some 6⟩,
  .forward ⟨[4,5,6,9,7,9], none⟩]
theorem replayFclFkRoot01_checked : replay eqsFclFkRoot01 ⟨[9,16,7], none⟩ movesFclFkRoot01 = true := by
  decide +kernel

def eqsFclFkRoot1 : List (P × P) := [([15,8,15],[12]), ([12],[5,2])]
def movesFclFkRoot1 : List JointMove := [
  .swap [15,8,15] [12] ⟨[4,7,9,7], none⟩,
  .swap [12] [5,2] ⟨[4,7,9,7], none⟩]
theorem replayFclFkRoot1_checked : replay eqsFclFkRoot1 ⟨[15,8,15,4,7,9,7], none⟩ movesFclFkRoot1 = true := by
  decide +kernel
theorem excludeFclFk {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hN : N ≤ 45)
    (hm : M.run M.start [12] = M.run M.start [15,8,15])
    (hb : List.Pairwise (sep M) ([5,10] :: (basis [11] [5,2]))) : False := by
  obtain ⟨qRoot, memRoot, eqRoot⟩ := options45 M hN ([5,10] :: (basis [11] [5,2])) (by decide +kernel) hb
    [12] [[15,8,15], [5,2]] bannedM
    (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ directM_checked)
    (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at memRoot
  rcases memRoot with rfl | rfl
  ·
    obtain ⟨qRoot0, memRoot0, eqRoot0⟩ := options45 M hN ([5,10] :: (basis [11] [5,2])) (by decide +kernel) hb
      [15,13,9,13] [[6,10], [9,16]] bannedPnjn
      (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ directPnjn_checked)
      (by decide +kernel)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at memRoot0
    rcases memRoot0 with rfl | rfl
    ·
      have hStart := starts_accepted M hc hseed ⟨[6,10,4,4,6], some 4⟩ (by decide +kernel)
      refine replay_sound M hc hs eqsFclFkRoot00 ?_ ⟨[6,10,4,4,6], some 4⟩ movesFclFkRoot00 replayFclFkRoot00_checked hStart
      intro edge hmEdge
      simp only [eqsFclFkRoot00, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
      rcases hmEdge with rfl | rfl
      · exact eqRoot0.symm
      · exact eqRoot.symm
    ·
      have hStart := starts_accepted M hc hseed ⟨[9,16,7], none⟩ (by decide +kernel)
      refine replay_sound M hc hs eqsFclFkRoot01 ?_ ⟨[9,16,7], none⟩ movesFclFkRoot01 replayFclFkRoot01_checked hStart
      intro edge hmEdge
      simp only [eqsFclFkRoot01, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
      rcases hmEdge with rfl | rfl
      · exact eqRoot0.symm
      · exact eqRoot.symm
  ·
    have hStart := starts_accepted M hc hseed ⟨[15,8,15,4,7,9,7], none⟩ (by decide +kernel)
    refine replay_sound M hc hs eqsFclFkRoot1 ?_ ⟨[15,8,15,4,7,9,7], none⟩ movesFclFkRoot1 replayFclFkRoot1_checked hStart
    intro edge hmEdge
    simp only [eqsFclFkRoot1, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
    rcases hmEdge with rfl | rfl
    · exact hm.symm
    · exact eqRoot

end Fusion196.FortySix
