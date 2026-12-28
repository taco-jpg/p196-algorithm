import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.RowBg
import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.RowGf

namespace Fusion196.FortySix
open Fusion196.FortyFive
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent107.FoldedDFA.Encoding Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def eqsMlFkRoot00 : List (P × P) := [([3],[6,5]), ([3],[1,6])]
def movesMlFkRoot00 : List JointMove := [
  .swap [3] [6,5] ⟨[5,9,13,7,11,4,13,10], some 4⟩,
  .forward ⟨[12,10,11,9,6,16,2,10,7,1], some 10⟩,
  .forward ⟨[3,4,3,1,16,13,9,3,8,8,2], none⟩,
  .swap [3] [1,6] ⟨[4,3,1,16,13,9,3,8,8,2], none⟩,
  .forward ⟨[2,12,8,6,3,13,7,9,7,16,16,4], none⟩,
  .forward ⟨[5,4,17,12,7,6,15,18,15,13,13,9], none⟩,
  .forward ⟨[10,9,15,5,15,13,11,18,12,8,8,0], none⟩,
  .forward ⟨[1,1,6,11,11,10,6,11,12,11,16,8], some 0⟩,
  .forward ⟨[2,2,13,3,4,1,14,3,6,4,13,17], some 0⟩,
  .forward ⟨[4,5,6,7,8,3,8,7,12,9,7,15], some 2⟩,
  .forward ⟨[8,10,12,14,16,6,16,15,4,9,16,10], some 6⟩,
  .forward ⟨[17,1,6,10,13,14,13,11,10,9,13,1], some 14⟩,
  .forward ⟨[8,9,7,7,5,9,9,6,3,1,4,5,6], none⟩]
theorem replayMlFkRoot00_checked : replay eqsMlFkRoot00 ⟨[3,5,9,13,7,11,4,13,10], some 4⟩ movesMlFkRoot00 = true := by
  decide +kernel

def eqsMlFkRoot01 : List (P × P) := [([13,0],[6,5]), ([3],[1,6])]
def movesMlFkRoot01 : List JointMove := [
  .swap [13,0] [6,5] ⟨[9,8,12], some 8⟩,
  .forward ⟨[12,10,18,17,4], some 18⟩,
  .forward ⟨[3,4,10,17,12,13], none⟩,
  .swap [3] [1,6] ⟨[4,10,17,12,13], none⟩,
  .forward ⟨[2,12,9,1,16,6,8], none⟩,
  .forward ⟨[5,4,9,4,12,13,16], none⟩,
  .forward ⟨[10,8,18,9,5,8,14], none⟩,
  .forward ⟨[1,9,17,8,15,13,13], some 10⟩,
  .forward ⟨[3,9,14,18,11,8,8], some 2⟩,
  .forward ⟨[7,9,9,18,3,17,16], some 4⟩,
  .forward ⟨[15,9,9,16,8,15,13], some 10⟩,
  .forward ⟨[6,6,0,7,15,14,10,5], none⟩,
  .forward ⟨[12,12,0,15,11,10,1,11], none⟩,
  .forward ⟨[3,6,3,6,8,3,2,3], some 4⟩]
theorem replayMlFkRoot01_checked : replay eqsMlFkRoot01 ⟨[13,0,9,8,12], some 8⟩ movesMlFkRoot01 = true := by
  decide +kernel

def eqsMlFkRoot10 : List (P × P) := [([3],[6,5]), ([1,6],[17]), ([17],[1,6]), ([6,5],[3])]
def movesMlFkRoot10 : List JointMove := [
  .swap [3] [6,5] ⟨[5,9,13,7,11,4,13,10], some 4⟩,
  .forward ⟨[12,10,11,9,6,16,2,10,7,1], some 10⟩,
  .forward ⟨[3,4,3,1,16,13,9,3,8,8,2], none⟩,
  .forward ⟨[6,8,6,3,13,7,9,7,16,16,4], none⟩,
  .forward ⟨[12,16,12,7,6,15,18,15,13,13,9], none⟩,
  .forward ⟨[3,10,10,10,13,12,15,15,10,8,4], some 0⟩,
  .forward ⟨[7,1,2,2,8,6,12,12,1,17,8], some 0⟩,
  .forward ⟨[14,2,4,4,16,13,5,5,4,14,17], some 0⟩,
  .forward ⟨[5,7,6,8,11,11,9,10,9,9,13,8], none⟩,
  .forward ⟨[10,14,12,17,3,4,0,2,0,0,7,17], none⟩,
  .forward ⟨[1,6,8,11,11,7,4,2,2,0,7,15], some 16⟩,
  .swap [1,6] [17] ⟨[8,11,11,7,4,2,2,0,7,15], some 16⟩,
  .forward ⟨[8,16,10,4,9,11,6,4,2,7,13,13], none⟩,
  .forward ⟨[17,13,1,10,9,2,13,8,4,15,7,8], none⟩,
  .forward ⟨[8,12,5,2,0,12,6,12,12,10,13,15], some 16⟩,
  .forward ⟨[17,4,11,4,1,4,14,5,6,2,8,12], some 14⟩,
  .swap [17] [1,6] ⟨[4,11,4,1,4,14,5,6,2,8,12], some 14⟩,
  .forward ⟨[2,12,9,2,9,2,9,8,11,12,4,17,5], some 10⟩,
  .forward ⟨[5,4,9,5,18,4,18,17,3,5,10,14,12], some 0⟩,
  .forward ⟨[10,8,18,11,16,10,17,15,7,11,1,10,5], some 2⟩,
  .forward ⟨[1,9,17,11,9,8,9,14,13,9,3,2,6,7], none⟩,
  .forward ⟨[3,9,15,3,9,18,9,9,7,9,7,4,12,14], none⟩,
  .forward ⟨[7,9,10,8,9,16,9,9,15,18,14,9,5,10], none⟩,
  .forward ⟨[15,9,0,18,9,13,0,0,12,18,9,9,12,1], none⟩,
  .forward ⟨[6,5,10,9,9,4,4,0,3,12,9,0,3,4], some 2⟩,
  .swap [6,5] [3] ⟨[10,9,9,4,4,0,3,12,9,0,3,4], some 2⟩,
  .forward ⟨[7,0,9,9,9,8,0,7,4,9,1,6,8], some 4⟩]
theorem replayMlFkRoot10_checked : replay eqsMlFkRoot10 ⟨[3,5,9,13,7,11,4,13,10], some 4⟩ movesMlFkRoot10 = true := by
  decide +kernel

def eqsMlFkRoot11 : List (P × P) := [([13,0],[6,5]), ([17],[1,6])]
def movesMlFkRoot11 : List JointMove := [
  .swap [13,0] [6,5] ⟨[9,8,12], some 8⟩,
  .forward ⟨[12,10,18,17,4], some 18⟩,
  .forward ⟨[3,4,10,17,12,13], none⟩,
  .forward ⟨[6,9,1,16,6,8], none⟩,
  .forward ⟨[12,18,3,12,13,16], none⟩,
  .forward ⟨[3,12,12,6,7,11], some 14⟩,
  .forward ⟨[7,5,5,13,15,3], some 10⟩,
  .forward ⟨[14,10,11,7,11,8], some 0⟩,
  .forward ⟨[5,6,3,9,9,10,8], none⟩,
  .forward ⟨[10,12,7,9,9,0,17], none⟩,
  .forward ⟨[1,4,10,16,18,9,8], some 16⟩,
  .forward ⟨[2,9,1,14,17,9,18], some 12⟩,
  .forward ⟨[4,18,3,9,16,0,18], some 6⟩,
  .forward ⟨[9,16,8,9,12,2,16], some 14⟩,
  .forward ⟨[10,6,15,18,2,5,9,12], none⟩,
  .forward ⟨[1,7,12,15,11,7,15,2], some 6⟩,
  .forward ⟨[2,15,5,12,3,16,10,5], some 12⟩,
  .forward ⟨[5,10,12,4,8,13,1,12], some 4⟩,
  .forward ⟨[11,1,5,9,17,6,4,4], some 10⟩,
  .forward ⟨[2,3,6,15,7,14,10,8,5], none⟩,
  .forward ⟨[4,6,13,10,16,9,1,17,10], none⟩,
  .forward ⟨[8,13,7,2,13,9,4,15,2], none⟩,
  .forward ⟨[17,6,15,5,6,9,10,10,5], none⟩,
  .swap [17] [1,6] ⟨[6,15,5,6,9,10,10,5], none⟩,
  .forward ⟨[2,12,13,10,11,13,9,1,1,11], none⟩,
  .forward ⟨[5,5,8,2,4,7,9,3,3,3], none⟩]
theorem replayMlFkRoot11_checked : replay eqsMlFkRoot11 ⟨[13,0,9,8,12], some 8⟩ movesMlFkRoot11 = true := by
  decide +kernel
theorem excludeMlFk {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hN : N ≤ 45)
    (hb : List.Pairwise (sep M) ([5,10] :: (basis [11] [12]))) : False := by
  obtain ⟨qRoot, memRoot, eqRoot⟩ := options45 M hN ([5,10] :: (basis [11] [12])) (by decide +kernel) hb
    [1,6] [[3], [17]] bannedBg
    (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ directBg_checked)
    (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at memRoot
  rcases memRoot with rfl | rfl
  ·
    obtain ⟨qRoot0, memRoot0, eqRoot0⟩ := options45 M hN ([5,10] :: (basis [11] [12])) (by decide +kernel) hb
      [6,5] [[3], [13,0]] bannedGf
      (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ directGf_checked)
      (by decide +kernel)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at memRoot0
    rcases memRoot0 with rfl | rfl
    ·
      have hStart := starts_accepted M hc hseed ⟨[3,5,9,13,7,11,4,13,10], some 4⟩ (by decide +kernel)
      refine replay_sound M hc hs eqsMlFkRoot00 ?_ ⟨[3,5,9,13,7,11,4,13,10], some 4⟩ movesMlFkRoot00 replayMlFkRoot00_checked hStart
      intro edge hmEdge
      simp only [eqsMlFkRoot00, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
      rcases hmEdge with rfl | rfl
      · exact eqRoot0.symm
      · exact eqRoot.symm
    ·
      have hStart := starts_accepted M hc hseed ⟨[13,0,9,8,12], some 8⟩ (by decide +kernel)
      refine replay_sound M hc hs eqsMlFkRoot01 ?_ ⟨[13,0,9,8,12], some 8⟩ movesMlFkRoot01 replayMlFkRoot01_checked hStart
      intro edge hmEdge
      simp only [eqsMlFkRoot01, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
      rcases hmEdge with rfl | rfl
      · exact eqRoot0.symm
      · exact eqRoot.symm
  ·
    obtain ⟨qRoot1, memRoot1, eqRoot1⟩ := options45 M hN ([5,10] :: (basis [11] [12])) (by decide +kernel) hb
      [6,5] [[3], [13,0]] bannedGf
      (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ directGf_checked)
      (by decide +kernel)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at memRoot1
    rcases memRoot1 with rfl | rfl
    ·
      have hStart := starts_accepted M hc hseed ⟨[3,5,9,13,7,11,4,13,10], some 4⟩ (by decide +kernel)
      refine replay_sound M hc hs eqsMlFkRoot10 ?_ ⟨[3,5,9,13,7,11,4,13,10], some 4⟩ movesMlFkRoot10 replayMlFkRoot10_checked hStart
      intro edge hmEdge
      simp only [eqsMlFkRoot10, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
      rcases hmEdge with rfl | rfl | rfl | rfl
      · exact eqRoot1.symm
      · exact eqRoot
      · exact eqRoot.symm
      · exact eqRoot1
    ·
      have hStart := starts_accepted M hc hseed ⟨[13,0,9,8,12], some 8⟩ (by decide +kernel)
      refine replay_sound M hc hs eqsMlFkRoot11 ?_ ⟨[13,0,9,8,12], some 8⟩ movesMlFkRoot11 replayMlFkRoot11_checked hStart
      intro edge hmEdge
      simp only [eqsMlFkRoot11, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
      rcases hmEdge with rfl | rfl
      · exact eqRoot1.symm
      · exact eqRoot.symm

end Fusion196.FortySix
