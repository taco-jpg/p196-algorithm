import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.RowBf
import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.RowCpdc
import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.RowFc
import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.RowFkhe
import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.RowKgo
import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.RowL
import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.RowNh

namespace Fusion196.FortySix
open Fusion196.FortyFive
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent107.FoldedDFA.Encoding Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def eqsMlaHohcdRootaaaa00 : List (P × P) := [([5],[11]), ([3],[1,5])]
def movesMlaHohcdRootaaaa00 : List JointMove := [
  .swap [5] [11] ⟨[10,7,4], none⟩,
  .forward ⟨[2,3,8,11], some 8⟩,
  .forward ⟨[4,6,17,2], some 18⟩,
  .forward ⟨[8,13,14,6], some 16⟩,
  .forward ⟨[17,7,9,14], some 12⟩,
  .forward ⟨[8,15,17,4,8], none⟩,
  .forward ⟨[17,11,15,9,16], none⟩,
  .forward ⟨[8,10,8,6,7], some 14⟩,
  .forward ⟨[17,0,17,12,15], some 8⟩,
  .forward ⟨[8,8,8,11,9,14], none⟩,
  .forward ⟨[16,16,17,3,0,10], none⟩,
  .forward ⟨[7,14,15,11,3,1], some 2⟩,
  .forward ⟨[15,9,12,3,7,2], some 4⟩,
  .forward ⟨[6,6,3,6,10,9,6], none⟩,
  .forward ⟨[12,12,6,13,0,9,13], none⟩,
  .forward ⟨[3,6,9,10,4,10,3], some 8⟩,
  .swap [3] [1,5] ⟨[6,9,10,4,10,3], some 8⟩,
  .forward ⟨[2,10,13,9,0,10,0,7], some 16⟩,
  .forward ⟨[5,1,7,9,2,0,1,15], some 12⟩,
  .forward ⟨[10,2,14,18,4,0,3,11], some 6⟩,
  .forward ⟨[1,3,7,14,13,4,3,5,8], none⟩,
  .forward ⟨[2,6,15,9,7,9,6,10,16], none⟩,
  .forward ⟨[4,13,10,9,15,18,13,1,14], none⟩,
  .forward ⟨[9,7,2,0,12,18,7,4,9], none⟩,
  .forward ⟨[18,14,4,1,5,17,15,8,18], none⟩,
  .forward ⟨[9,14,9,5,6,13,14,14,17], some 18⟩,
  .forward ⟨[10,4,4,15,11,10,9,10,13,17], none⟩,
  .forward ⟨[1,5,8,10,8,3,1,1,5,12], some 16⟩,
  .forward ⟨[2,10,17,0,17,6,2,2,11,5], some 14⟩,
  .forward ⟨[5,1,15,2,14,13,4,5,2,12], some 8⟩,
  .forward ⟨[10,3,10,6,9,7,9,10,5,4], some 18⟩,
  .forward ⟨[1,4,4,7,15,16,17,0,6,9,13], none⟩,
  .forward ⟨[2,8,8,15,11,14,15,1,13,9,7], none⟩,
  .forward ⟨[4,16,17,11,4,10,11,4,6,9,15], none⟩,
  .forward ⟨[9,13,16,3,10,1,3,9,13,9,11], none⟩,
  .forward ⟨[10,3,11,10,4,2,4,13,3,4,2], some 4⟩,
  .forward ⟨[1,4,5,3,5,6,6,8,7,7,6,6], none⟩]
theorem replayMlaHohcdRootaaaa00_checked : replay eqsMlaHohcdRootaaaa00 ⟨[5,10,7,4], none⟩ movesMlaHohcdRootaaaa00 = true := by
  decide +kernel

def eqsMlaHohcdRootaaaa01 : List (P × P) := [([13,0],[1,5]), ([5],[11])]
def movesMlaHohcdRootaaaa01 : List JointMove := [
  .swap [13,0] [1,5] ⟨[9,8,12], some 8⟩,
  .forward ⟨[2,10,18,17,4], some 18⟩,
  .forward ⟨[5,1,18,15,10], some 16⟩,
  .forward ⟨[10,3,17,12,2], some 14⟩,
  .forward ⟨[1,4,11,11,5,7], none⟩,
  .forward ⟨[2,9,3,3,11,14], none⟩,
  .forward ⟨[4,18,6,7,3,10], none⟩,
  .forward ⟨[9,16,13,14,7,1], none⟩,
  .forward ⟨[10,6,11,9,12,8], some 2⟩,
  .forward ⟨[1,7,8,2,3,11,10], none⟩,
  .forward ⟨[2,14,16,4,7,3,2], none⟩,
  .forward ⟨[5,9,13,9,14,6,4], none⟩,
  .swap [5] [11] ⟨[9,13,9,14,6,4], none⟩,
  .forward ⟨[2,2,4,4,5,11,10], some 8⟩,
  .forward ⟨[4,4,8,8,11,3,1], some 18⟩,
  .forward ⟨[8,8,16,17,2,7,3], some 16⟩,
  .forward ⟨[16,17,13,15,5,14,7], some 12⟩,
  .forward ⟨[7,15,12,10,11,10,12,10], none⟩,
  .forward ⟨[15,11,6,2,4,2,6,2], none⟩,
  .forward ⟨[6,8,8,8,6,6,8,8], some 4⟩]
theorem replayMlaHohcdRootaaaa01_checked : replay eqsMlaHohcdRootaaaa01 ⟨[13,0,9,8,12], some 8⟩ movesMlaHohcdRootaaaa01 = true := by
  decide +kernel

def eqsMlaHohcdRootaaaa100 : List (P × P) := [([3],[5,2]), ([1,5],[3]), ([13,7],[17,9,9,10,9,8]), ([17,9,9,10,9,8],[2,15,3,2]), ([4,4,13,9],[10,6,14]), ([2,15,3,2],[17,9,9,10,9,8]), ([17,9,9,10,9,8],[5,10,7,4])]
def movesMlaHohcdRootaaaa100 : List JointMove := [
  .swap [3] [5,2] ⟨[5,9,13,7,11,4,13,10], some 4⟩,
  .forward ⟨[10,4,11,9,6,16,2,10,7,1], some 10⟩,
  .forward ⟨[1,5,6,1,16,13,9,3,8,8,2], none⟩,
  .swap [1,5] [3] ⟨[6,1,16,13,9,3,8,8,2], none⟩,
  .swap [3] [5,2] ⟨[6,1,16,13,9,3,8,8,2], none⟩,
  .forward ⟨[10,4,12,3,13,7,9,7,16,16,4], none⟩,
  .forward ⟨[1,5,7,6,7,11,16,16,14,14,11], some 8⟩,
  .swap [1,5] [3] ⟨[7,6,7,11,16,16,14,14,11], some 8⟩,
  .forward ⟨[6,14,12,15,3,14,14,10,10,3], some 18⟩,
  .forward ⟨[13,9,6,11,8,9,10,2,1,8], some 16⟩,
  .forward ⟨[4,3,16,8,10,18,0,3,3,9,15], none⟩,
  .forward ⟨[8,7,12,18,1,17,1,6,7,9,11], none⟩,
  .forward ⟨[16,15,5,17,4,14,3,12,15,9,3], none⟩,
  .forward ⟨[7,13,11,13,12,9,8,6,9,5,13], some 6⟩,
  .forward ⟨[15,7,4,8,5,9,17,12,18,11,6], some 14⟩,
  .forward ⟨[6,13,11,12,13,15,7,11,12,11,8,11], none⟩,
  .forward ⟨[13,7,4,6,8,11,16,3,6,3,18,3], none⟩,
  .swap [13,7] [17,9,9,10,9,8] ⟨[4,6,8,11,16,3,6,3,18,3], none⟩,
  .swap [17,9,9,10,9,8] [2,15,3,2] ⟨[4,6,8,11,16,3,6,3,18,3], none⟩,
  .forward ⟨[5,10,7,4,8,12,17,3,13,7,12,7,16,7], none⟩,
  .forward ⟨[11,0,15,8,17,5,15,8,6,16,4,16,12,15], none⟩,
  .forward ⟨[2,2,6,14,16,13,11,14,14,13,11,11,10,9], some 12⟩,
  .forward ⟨[4,4,13,9,14,8,4,10,10,8,4,4,2,0], some 6⟩,
  .swap [4,4,13,9] [10,6,14] ⟨[14,8,4,10,10,8,4,4,2,0], some 6⟩,
  .forward ⟨[1,7,11,10,13,12,5,2,9,12,8,6,2,6], none⟩,
  .forward ⟨[2,15,3,2,8,5,11,5,9,4,17,12,4,12], none⟩,
  .swap [2,15,3,2] [17,9,9,10,9,8] ⟨[8,5,11,5,9,4,17,12,4,12], none⟩,
  .swap [17,9,9,10,9,8] [5,10,7,4] ⟨[8,5,11,5,9,4,17,12,4,12], none⟩,
  .forward ⟨[11,0,15,8,16,11,2,11,18,9,15,5,10,5], none⟩,
  .forward ⟨[2,2,6,14,15,9,4,4,11,9,6,11,6,6], some 10⟩,
  .forward ⟨[4,4,13,9,11,9,9,9,2,9,14,2,13,13], some 0⟩,
  .forward ⟨[8,9,7,0,3,9,9,9,6,9,8,6,7,7], some 2⟩]
theorem replayMlaHohcdRootaaaa100_checked : replay eqsMlaHohcdRootaaaa100 ⟨[3,5,9,13,7,11,4,13,10], some 4⟩ movesMlaHohcdRootaaaa100 = true := by
  decide +kernel

def eqsMlaHohcdRootaaaa101 : List (P × P) := [([11],[17,9,9,10]), ([12],[5,2])]
def movesMlaHohcdRootaaaa101 : List JointMove := [
  .swap [11] [17,9,9,10] ⟨[0,15,8], none⟩,
  .forward ⟨[8,8,0,1,1,6,14], some 16⟩,
  .forward ⟨[16,16,0,2,2,13,9], some 14⟩,
  .forward ⟨[7,14,7,2,4,6,4,5], none⟩,
  .forward ⟨[15,8,15,4,8,12,8,10], none⟩,
  .forward ⟨[6,14,14,10,12,11,11,9], some 2⟩,
  .forward ⟨[13,9,10,2,6,4,3,9], some 6⟩,
  .forward ⟨[4,4,1,3,8,10,7,12,15], none⟩,
  .forward ⟨[8,8,2,6,17,0,16,5,12], none⟩,
  .forward ⟨[16,16,4,13,14,2,12,12,5], none⟩,
  .forward ⟨[7,14,11,8,9,7,5,6,8], some 10⟩,
  .forward ⟨[15,9,3,17,18,14,10,12,17], some 0⟩,
  .forward ⟨[6,5,13,11,17,14,6,4,11,8], none⟩,
  .forward ⟨[12,11,7,4,16,9,13,9,2,17], none⟩,
  .swap [12] [5,2] ⟨[11,7,4,16,9,13,9,2,17], none⟩,
  .forward ⟨[10,5,2,15,9,13,0,7,9,6,15], none⟩,
  .forward ⟨[1,6,7,8,6,4,4,7,16,15,12], some 12⟩,
  .forward ⟨[2,12,14,16,12,8,8,15,13,12,6], some 6⟩,
  .forward ⟨[5,5,10,14,5,17,17,11,8,5,13], some 12⟩,
  .forward ⟨[10,11,1,9,12,15,16,3,17,11,7], some 6⟩,
  .forward ⟨[1,3,3,11,2,9,13,10,11,10,9,13], none⟩,
  .forward ⟨[2,6,7,2,6,9,7,2,4,2,0,8], none⟩]
theorem replayMlaHohcdRootaaaa101_checked : replay eqsMlaHohcdRootaaaa101 ⟨[11,0,15,8], none⟩ movesMlaHohcdRootaaaa101 = true := by
  decide +kernel

def eqsMlaHohcdRootaaaa11 : List (P × P) := [([13,0],[1,5]), ([11],[17,9,9,10])]
def movesMlaHohcdRootaaaa11 : List JointMove := [
  .swap [13,0] [1,5] ⟨[9,8,12], some 8⟩,
  .forward ⟨[2,10,18,17,4], some 18⟩,
  .forward ⟨[5,1,18,15,10], some 16⟩,
  .forward ⟨[10,3,17,12,2], some 14⟩,
  .forward ⟨[1,4,11,11,5,7], none⟩,
  .forward ⟨[2,9,3,3,11,14], none⟩,
  .forward ⟨[4,18,6,7,3,10], none⟩,
  .forward ⟨[9,16,13,14,7,1], none⟩,
  .forward ⟨[10,6,11,9,12,8], some 2⟩,
  .forward ⟨[1,7,8,2,3,11,10], none⟩,
  .forward ⟨[2,14,16,4,7,3,2], none⟩,
  .forward ⟨[5,9,13,9,14,6,4], none⟩,
  .forward ⟨[11,9,7,0,9,13,8], none⟩,
  .swap [11] [17,9,9,10] ⟨[9,7,0,9,13,8], none⟩,
  .forward ⟨[8,8,0,1,0,17,7,10,3,12], some 16⟩,
  .forward ⟨[16,16,0,2,1,14,16,0,8,5], some 14⟩,
  .forward ⟨[7,14,7,2,3,6,12,7,8,13,10], none⟩,
  .forward ⟨[15,8,15,4,6,13,4,15,17,7,2], none⟩,
  .forward ⟨[6,14,14,10,10,10,8,10,14,15,9], some 4⟩,
  .forward ⟨[13,9,10,2,2,1,18,1,10,11,9], some 10⟩,
  .forward ⟨[4,4,1,3,4,3,10,10,2,3,2,1], none⟩,
  .forward ⟨[8,8,2,6,8,7,1,1,5,6,4,2], none⟩]
theorem replayMlaHohcdRootaaaa11_checked : replay eqsMlaHohcdRootaaaa11 ⟨[13,0,9,8,12], some 8⟩ movesMlaHohcdRootaaaa11 = true := by
  decide +kernel
theorem excludeMlaHohcd {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hN : N ≤ 45)
    (hb : List.Pairwise (sep M) ([7,14,7,2,3] :: (basis [11,0] [12]))) : False := by
  obtain ⟨qRoot, memRoot, eqRoot⟩ := options45 M hN ([7,14,7,2,3] :: (basis [11,0] [12])) (by decide +kernel) hb
    [13,7] [[17,9,9,10,9,8]] bannedNh
    (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ directNh_checked)
    (by decide +kernel)
  have qRootEq := List.mem_singleton.mp memRoot
  rw [qRootEq] at eqRoot
  obtain ⟨qRoota, memRoota, eqRoota⟩ := options45 M hN ([7,14,7,2,3] :: (basis [11,0] [12])) (by decide +kernel) hb
    [10,6,14] [[4,4,13,9]] bannedKgo
    (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ directKgo_checked)
    (by decide +kernel)
  have qRootaEq := List.mem_singleton.mp memRoota
  rw [qRootaEq] at eqRoota
  obtain ⟨qRootaa, memRootaa, eqRootaa⟩ := options45 M hN ([7,14,7,2,3] :: (basis [11,0] [12])) (by decide +kernel) hb
    [2,15,3,2] [[17,9,9,10,9,8]] bannedCpdc
    (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ directCpdc_checked)
    (by decide +kernel)
  have qRootaaEq := List.mem_singleton.mp memRootaa
  rw [qRootaaEq] at eqRootaa
  obtain ⟨qRootaaa, memRootaaa, eqRootaaa⟩ := options45 M hN ([7,14,7,2,3] :: (basis [11,0] [12])) (by decide +kernel) hb
    [5,10,7,4] [[17,9,9,10,9,8]] bannedFkhe
    (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ directFkhe_checked)
    (by decide +kernel)
  have qRootaaaEq := List.mem_singleton.mp memRootaaa
  rw [qRootaaaEq] at eqRootaaa
  obtain ⟨qRootaaaa, memRootaaaa, eqRootaaaa⟩ := options45 M hN ([7,14,7,2,3] :: (basis [11,0] [12])) (by decide +kernel) hb
    [11] [[5], [17,9,9,10]] bannedL
    (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ directL_checked)
    (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at memRootaaaa
  rcases memRootaaaa with rfl | rfl
  ·
    obtain ⟨qRootaaaa0, memRootaaaa0, eqRootaaaa0⟩ := options45 M hN ([7,14,7,2,3] :: (basis [11,0] [12])) (by decide +kernel) hb
      [1,5] [[3], [13,0]] bannedBf
      (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ directBf_checked)
      (by decide +kernel)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at memRootaaaa0
    rcases memRootaaaa0 with rfl | rfl
    ·
      have hStart := starts_accepted M hc hseed ⟨[5,10,7,4], none⟩ (by decide +kernel)
      refine replay_sound M hc hs eqsMlaHohcdRootaaaa00 ?_ ⟨[5,10,7,4], none⟩ movesMlaHohcdRootaaaa00 replayMlaHohcdRootaaaa00_checked hStart
      intro edge hmEdge
      simp only [eqsMlaHohcdRootaaaa00, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
      rcases hmEdge with rfl | rfl
      · exact eqRootaaaa.symm
      · exact eqRootaaaa0.symm
    ·
      have hStart := starts_accepted M hc hseed ⟨[13,0,9,8,12], some 8⟩ (by decide +kernel)
      refine replay_sound M hc hs eqsMlaHohcdRootaaaa01 ?_ ⟨[13,0,9,8,12], some 8⟩ movesMlaHohcdRootaaaa01 replayMlaHohcdRootaaaa01_checked hStart
      intro edge hmEdge
      simp only [eqsMlaHohcdRootaaaa01, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
      rcases hmEdge with rfl | rfl
      · exact eqRootaaaa0.symm
      · exact eqRootaaaa.symm
  ·
    obtain ⟨qRootaaaa1, memRootaaaa1, eqRootaaaa1⟩ := options45 M hN ([7,14,7,2,3] :: (basis [11,0] [12])) (by decide +kernel) hb
      [1,5] [[3], [13,0]] bannedBf
      (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ directBf_checked)
      (by decide +kernel)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at memRootaaaa1
    rcases memRootaaaa1 with rfl | rfl
    ·
      obtain ⟨qRootaaaa10, memRootaaaa10, eqRootaaaa10⟩ := options45 M hN ([7,14,7,2,3] :: (basis [11,0] [12])) (by decide +kernel) hb
        [5,2] [[3], [12]] bannedFc
        (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ directFc_checked)
        (by decide +kernel)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at memRootaaaa10
      rcases memRootaaaa10 with rfl | rfl
      ·
        have hStart := starts_accepted M hc hseed ⟨[3,5,9,13,7,11,4,13,10], some 4⟩ (by decide +kernel)
        refine replay_sound M hc hs eqsMlaHohcdRootaaaa100 ?_ ⟨[3,5,9,13,7,11,4,13,10], some 4⟩ movesMlaHohcdRootaaaa100 replayMlaHohcdRootaaaa100_checked hStart
        intro edge hmEdge
        simp only [eqsMlaHohcdRootaaaa100, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
        rcases hmEdge with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact eqRootaaaa10.symm
        · exact eqRootaaaa1
        · exact eqRoot
        · exact eqRootaa.symm
        · exact eqRoota.symm
        · exact eqRootaa
        · exact eqRootaaa.symm
      ·
        have hStart := starts_accepted M hc hseed ⟨[11,0,15,8], none⟩ (by decide +kernel)
        refine replay_sound M hc hs eqsMlaHohcdRootaaaa101 ?_ ⟨[11,0,15,8], none⟩ movesMlaHohcdRootaaaa101 replayMlaHohcdRootaaaa101_checked hStart
        intro edge hmEdge
        simp only [eqsMlaHohcdRootaaaa101, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
        rcases hmEdge with rfl | rfl
        · exact eqRootaaaa
        · exact eqRootaaaa10.symm
    ·
      have hStart := starts_accepted M hc hseed ⟨[13,0,9,8,12], some 8⟩ (by decide +kernel)
      refine replay_sound M hc hs eqsMlaHohcdRootaaaa11 ?_ ⟨[13,0,9,8,12], some 8⟩ movesMlaHohcdRootaaaa11 replayMlaHohcdRootaaaa11_checked hStart
      intro edge hmEdge
      simp only [eqsMlaHohcdRootaaaa11, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
      rcases hmEdge with rfl | rfl
      · exact eqRootaaaa1.symm
      · exact eqRootaaaa

end Fusion196.FortySix
