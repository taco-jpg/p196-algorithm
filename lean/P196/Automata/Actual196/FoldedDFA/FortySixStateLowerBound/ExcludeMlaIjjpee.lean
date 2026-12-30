import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.RowBg
import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.RowFc
import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.RowHohcd
import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.RowKgo
import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.RowL
import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.RowSh

namespace Fusion196.FortySix
open Fusion196.FortyFive
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent107.FoldedDFA.Encoding Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def eqsMlaIjjpeeRootaa000 : List (P × P) := [([16,18,14],[7,14,7,2,3]), ([3],[5,2]), ([1,6],[3])]
def movesMlaIjjpeeRootaa000 : List JointMove := [
  .swap [16,18,14] [7,14,7,2,3] ⟨[1], some 0⟩,
  .forward ⟨[15,8,15,4,6,2], some 0⟩,
  .forward ⟨[6,14,14,10,10,8,2], none⟩,
  .forward ⟨[13,9,10,2,1,17,4], none⟩,
  .forward ⟨[4,4,1,3,3,9,12], some 8⟩,
  .forward ⟨[8,8,2,6,7,9,4], some 18⟩,
  .forward ⟨[16,16,4,12,14,18,9], some 16⟩,
  .forward ⟨[7,14,11,7,8,14,9,7], none⟩,
  .forward ⟨[15,9,3,15,17,8,9,15], none⟩,
  .forward ⟨[6,5,13,9,14,16,18,5], some 12⟩,
  .forward ⟨[12,11,7,0,10,14,17,12], some 4⟩,
  .forward ⟨[3,5,9,7,1,6,13,11,7], none⟩,
  .swap [3] [5,2] ⟨[5,9,7,1,6,13,11,7], none⟩,
  .forward ⟨[10,4,10,18,14,2,13,7,3,15], none⟩,
  .forward ⟨[1,5,5,10,14,7,6,11,10,9], some 12⟩,
  .forward ⟨[2,10,11,1,9,15,13,3,2,0], some 6⟩,
  .forward ⟨[5,1,3,4,9,11,7,7,4,0], some 12⟩,
  .forward ⟨[10,2,6,9,9,2,15,14,8,1], some 4⟩,
  .forward ⟨[1,3,8,15,18,11,8,11,13,9,5], none⟩,
  .forward ⟨[2,6,17,11,18,3,18,3,7,9,11], none⟩,
  .forward ⟨[4,13,15,4,17,8,16,7,15,9,3], none⟩,
  .forward ⟨[9,7,11,10,14,18,12,16,10,9,7], none⟩,
  .forward ⟨[18,15,3,2,10,18,6,14,1,9,15], none⟩,
  .forward ⟨[9,15,9,5,3,10,15,11,6,11,5], some 12⟩,
  .forward ⟨[10,5,5,15,8,4,7,8,8,8,7,8], none⟩,
  .forward ⟨[1,6,10,11,14,12,11,15,16,16,15,15], some 16⟩,
  .swap [1,6] [3] ⟨[10,11,14,12,11,15,16,16,15,15], some 16⟩,
  .swap [3] [5,2] ⟨[10,11,14,12,11,15,16,16,15,15], some 16⟩,
  .forward ⟨[10,5,1,4,10,6,4,12,14,14,12,12], some 14⟩,
  .forward ⟨[1,6,6,5,5,7,10,7,8,10,8,6,8], none⟩,
  .forward ⟨[2,12,12,10,10,15,0,15,17,0,17,12,16], none⟩,
  .forward ⟨[5,5,6,2,2,11,2,11,15,2,15,6,14], none⟩,
  .forward ⟨[10,10,12,4,5,2,6,3,11,6,10,14,9], none⟩,
  .forward ⟨[1,2,4,7,9,7,8,9,5,8,7,6,5], some 0⟩]
theorem replayMlaIjjpeeRootaa000_checked : replay eqsMlaIjjpeeRootaa000 ⟨[16,18,14,1], some 0⟩ movesMlaIjjpeeRootaa000 = true := by
  decide +kernel

def eqsMlaIjjpeeRootaa0010 : List (P × P) := [([5],[11]), ([17],[1,6])]
def movesMlaIjjpeeRootaa0010 : List JointMove := [
  .swap [5] [11] ⟨[10,7,4], none⟩,
  .forward ⟨[2,3,8,11], some 8⟩,
  .forward ⟨[4,6,17,2], some 18⟩,
  .forward ⟨[8,13,14,6], some 16⟩,
  .forward ⟨[17,7,9,14], some 12⟩,
  .forward ⟨[8,15,17,4,8], none⟩,
  .forward ⟨[17,11,15,9,16], none⟩,
  .swap [17] [1,6] ⟨[11,15,9,16], none⟩,
  .forward ⟨[2,13,3,12,0,14], none⟩,
  .forward ⟨[5,6,8,4,2,9], none⟩]
theorem replayMlaIjjpeeRootaa0010_checked : replay eqsMlaIjjpeeRootaa0010 ⟨[5,10,7,4], none⟩ movesMlaIjjpeeRootaa0010 = true := by
  decide +kernel

def eqsMlaIjjpeeRootaa0011 : List (P × P) := [([17,9,9,10],[11]), ([17],[1,6])]
def movesMlaIjjpeeRootaa0011 : List JointMove := [
  .swap [17,9,9,10] [11] ⟨[9,8], none⟩,
  .forward ⟨[2,1,18], some 16⟩,
  .forward ⟨[4,3,17], some 14⟩,
  .forward ⟨[8,7,15], some 10⟩,
  .forward ⟨[16,15,11], some 2⟩,
  .forward ⟨[7,13,8,4], none⟩,
  .forward ⟨[15,6,17,8], none⟩,
  .forward ⟨[6,12,14,16], some 16⟩,
  .forward ⟨[13,5,10,14], some 14⟩,
  .forward ⟨[4,9,6,6,10], none⟩,
  .forward ⟨[8,18,12,13,1], none⟩,
  .forward ⟨[17,17,6,7,3], none⟩,
  .forward ⟨[8,16,14,13,10], some 6⟩,
  .forward ⟨[17,13,10,8,1], some 14⟩,
  .swap [17] [1,6] ⟨[13,10,8,1], some 14⟩,
  .forward ⟨[2,13,7,1,17,3], some 8⟩,
  .forward ⟨[5,6,15,3,14,7], some 16⟩,
  .forward ⟨[10,13,10,8,8,16], some 12⟩,
  .forward ⟨[1,5,5,9,16,15,10], none⟩,
  .forward ⟨[2,10,11,9,13,12,2], none⟩,
  .forward ⟨[5,1,4,0,8,5,5], none⟩]
theorem replayMlaIjjpeeRootaa0011_checked : replay eqsMlaIjjpeeRootaa0011 ⟨[17,9,9,10,9,8], none⟩ movesMlaIjjpeeRootaa0011 = true := by
  decide +kernel

def eqsMlaIjjpeeRootaa01 : List (P × P) := [([7,14,7,2,3],[16,18,14]), ([12],[5,2])]
def movesMlaIjjpeeRootaa01 : List JointMove := [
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
  .swap [12] [5,2] ⟨[12,6,12,6,18,17,11,8,16,9,13], none⟩,
  .forward ⟨[10,5,4,14,4,14,17,16,3,18,13,0,8], none⟩,
  .forward ⟨[1,6,9,9,9,9,13,15,10,12,13,4,8], some 16⟩,
  .forward ⟨[2,13,9,9,9,9,7,12,2,6,7,9,17], some 12⟩,
  .forward ⟨[5,6,9,9,9,9,16,4,5,12,15,9,15], some 6⟩,
  .forward ⟨[10,13,9,9,9,9,12,9,11,5,12,0,11], some 14⟩,
  .forward ⟨[1,5,4,0,0,0,3,3,2,7,8,3,2,7], none⟩]
theorem replayMlaIjjpeeRootaa01_checked : replay eqsMlaIjjpeeRootaa01 ⟨[7,14,7,2,3,9,13], none⟩ movesMlaIjjpeeRootaa01 = true := by
  decide +kernel

def eqsMlaIjjpeeRootaa1 : List (P × P) := [([7,14,7,2,3],[8,9,7,0]), ([16,18,14,1],[18,7]), ([10,6,14],[4,4,13,9])]
def movesMlaIjjpeeRootaa1 : List JointMove := [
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
theorem replayMlaIjjpeeRootaa1_checked : replay eqsMlaIjjpeeRootaa1 ⟨[7,14,7,2,3,9,13], none⟩ movesMlaIjjpeeRootaa1 = true := by
  decide +kernel
theorem excludeMlaIjjpee {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hN : N ≤ 45)
    (hb : List.Pairwise (sep M) ([8,9,9,15,4,4] :: (basis [11,0] [12]))) : False := by
  obtain ⟨qRoot, memRoot, eqRoot⟩ := options45 M hN ([8,9,9,15,4,4] :: (basis [11,0] [12])) (by decide +kernel) hb
    [18,7] [[16,18,14,1]] bannedSh
    (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ directSh_checked)
    (by decide +kernel)
  have qRootEq := List.mem_singleton.mp memRoot
  rw [qRootEq] at eqRoot
  obtain ⟨qRoota, memRoota, eqRoota⟩ := options45 M hN ([8,9,9,15,4,4] :: (basis [11,0] [12])) (by decide +kernel) hb
    [10,6,14] [[4,4,13,9]] bannedKgo
    (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ directKgo_checked)
    (by decide +kernel)
  have qRootaEq := List.mem_singleton.mp memRoota
  rw [qRootaEq] at eqRoota
  obtain ⟨qRootaa, memRootaa, eqRootaa⟩ := options45 M hN ([8,9,9,15,4,4] :: (basis [11,0] [12])) (by decide +kernel) hb
    [7,14,7,2,3] [[16,18,14], [8,9,7,0]] bannedHohcd
    (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ directHohcd_checked)
    (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at memRootaa
  rcases memRootaa with rfl | rfl
  ·
    obtain ⟨qRootaa0, memRootaa0, eqRootaa0⟩ := options45 M hN ([8,9,9,15,4,4] :: (basis [11,0] [12])) (by decide +kernel) hb
      [5,2] [[3], [12]] bannedFc
      (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ directFc_checked)
      (by decide +kernel)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at memRootaa0
    rcases memRootaa0 with rfl | rfl
    ·
      obtain ⟨qRootaa00, memRootaa00, eqRootaa00⟩ := options45 M hN ([8,9,9,15,4,4] :: (basis [11,0] [12])) (by decide +kernel) hb
        [1,6] [[3], [17]] bannedBg
        (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ directBg_checked)
        (by decide +kernel)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at memRootaa00
      rcases memRootaa00 with rfl | rfl
      ·
        have hStart := starts_accepted M hc hseed ⟨[16,18,14,1], some 0⟩ (by decide +kernel)
        refine replay_sound M hc hs eqsMlaIjjpeeRootaa000 ?_ ⟨[16,18,14,1], some 0⟩ movesMlaIjjpeeRootaa000 replayMlaIjjpeeRootaa000_checked hStart
        intro edge hmEdge
        simp only [eqsMlaIjjpeeRootaa000, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
        rcases hmEdge with rfl | rfl | rfl
        · exact eqRootaa.symm
        · exact eqRootaa0.symm
        · exact eqRootaa00
      ·
        obtain ⟨qRootaa001, memRootaa001, eqRootaa001⟩ := options45 M hN ([8,9,9,15,4,4] :: (basis [11,0] [12])) (by decide +kernel) hb
          [11] [[5], [17,9,9,10]] bannedL
          (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ directL_checked)
          (by decide +kernel)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at memRootaa001
        rcases memRootaa001 with rfl | rfl
        ·
          have hStart := starts_accepted M hc hseed ⟨[5,10,7,4], none⟩ (by decide +kernel)
          refine replay_sound M hc hs eqsMlaIjjpeeRootaa0010 ?_ ⟨[5,10,7,4], none⟩ movesMlaIjjpeeRootaa0010 replayMlaIjjpeeRootaa0010_checked hStart
          intro edge hmEdge
          simp only [eqsMlaIjjpeeRootaa0010, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
          rcases hmEdge with rfl | rfl
          · exact eqRootaa001.symm
          · exact eqRootaa00.symm
        ·
          have hStart := starts_accepted M hc hseed ⟨[17,9,9,10,9,8], none⟩ (by decide +kernel)
          refine replay_sound M hc hs eqsMlaIjjpeeRootaa0011 ?_ ⟨[17,9,9,10,9,8], none⟩ movesMlaIjjpeeRootaa0011 replayMlaIjjpeeRootaa0011_checked hStart
          intro edge hmEdge
          simp only [eqsMlaIjjpeeRootaa0011, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
          rcases hmEdge with rfl | rfl
          · exact eqRootaa001.symm
          · exact eqRootaa00.symm
    ·
      have hStart := starts_accepted M hc hseed ⟨[7,14,7,2,3,9,13], none⟩ (by decide +kernel)
      refine replay_sound M hc hs eqsMlaIjjpeeRootaa01 ?_ ⟨[7,14,7,2,3,9,13], none⟩ movesMlaIjjpeeRootaa01 replayMlaIjjpeeRootaa01_checked hStart
      intro edge hmEdge
      simp only [eqsMlaIjjpeeRootaa01, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
      rcases hmEdge with rfl | rfl
      · exact eqRootaa
      · exact eqRootaa0.symm
  ·
    have hStart := starts_accepted M hc hseed ⟨[7,14,7,2,3,9,13], none⟩ (by decide +kernel)
    refine replay_sound M hc hs eqsMlaIjjpeeRootaa1 ?_ ⟨[7,14,7,2,3,9,13], none⟩ movesMlaIjjpeeRootaa1 replayMlaIjjpeeRootaa1_checked hStart
    intro edge hmEdge
    simp only [eqsMlaIjjpeeRootaa1, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
    rcases hmEdge with rfl | rfl | rfl
    · exact eqRootaa
    · exact eqRoot.symm
    · exact eqRoota

end Fusion196.FortySix
