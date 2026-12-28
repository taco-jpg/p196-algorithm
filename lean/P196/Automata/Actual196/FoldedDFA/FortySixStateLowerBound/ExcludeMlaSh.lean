import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.RowBhlk
import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.RowCpdc
import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.RowFkhe
import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.RowHohcd
import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.RowIjjpee
import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.RowJd
import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.RowJqh
import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.RowKgo
import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.RowNh

namespace Fusion196.FortySix
open Fusion196.FortyFive
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent107.FoldedDFA.Encoding Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def eqsMlaShRootaaaaaa0 : List (P × P) := [([6,14,14,10,11,16],[9,16,7]), ([10,6,14],[4,4,13,9]), ([8,9,7,0],[9,3])]
def movesMlaShRootaaaaaa0 : List JointMove := [
  .swap [6,14,14,10,11,16] [9,16,7] ⟨[16], some 14⟩,
  .forward ⟨[10,6,14,14,12], none⟩,
  .swap [10,6,14] [4,4,13,9] ⟨[14,12], none⟩,
  .forward ⟨[8,9,7,0,10,6], none⟩,
  .swap [8,9,7,0] [9,3] ⟨[10,6], none⟩,
  .forward ⟨[18,7,0,13], none⟩,
  .forward ⟨[9,16,7,4], some 8⟩,
  .forward ⟨[10,6,14,11,12], none⟩,
  .swap [10,6,14] [4,4,13,9] ⟨[11,12], none⟩,
  .forward ⟨[8,9,7,0,4,6], none⟩]
theorem replayMlaShRootaaaaaa0_checked : replay eqsMlaShRootaaaaaa0 ⟨[6,14,14,10,11,16,16], some 14⟩ movesMlaShRootaaaaaa0 = true := by
  decide +kernel

def eqsMlaShRootaaaaaa10 : List (P × P) := [([6,14,14,10,11,16],[1,7,11,10]), ([2,15,3,2],[17,9,9,10,9,8]), ([17,9,9,10,9,8],[9,16,7])]
def movesMlaShRootaaaaaa10 : List JointMove := [
  .swap [6,14,14,10,11,16] [1,7,11,10] ⟨[16], some 14⟩,
  .forward ⟨[2,15,3,2,14], some 10⟩,
  .swap [2,15,3,2] [17,9,9,10,9,8] ⟨[14], some 10⟩,
  .swap [17,9,9,10,9,8] [9,16,7] ⟨[14], some 10⟩,
  .forward ⟨[10,6,14,12,6], none⟩,
  .forward ⟨[1,7,11,8,9], some 12⟩,
  .forward ⟨[2,15,2,18,9], some 4⟩,
  .forward ⟨[5,10,6,16,9], some 10⟩,
  .forward ⟨[11,0,14,13,0], some 2⟩,
  .forward ⟨[2,2,5,9,4,2], none⟩]
theorem replayMlaShRootaaaaaa10_checked : replay eqsMlaShRootaaaaaa10 ⟨[6,14,14,10,11,16,16], some 14⟩ movesMlaShRootaaaaaa10 = true := by
  decide +kernel

def eqsMlaShRootaaaaaa110 : List (P × P) := [([7,14,7,2,3],[16,18,14]), ([13,7],[17,9,9,10,9,8]), ([17,9,9,10,9,8],[8,9,9,15,4,4])]
def movesMlaShRootaaaaaa110 : List JointMove := [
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
theorem replayMlaShRootaaaaaa110_checked : replay eqsMlaShRootaaaaaa110 ⟨[7,14,7,2,3,9,13], none⟩ movesMlaShRootaaaaaa110 = true := by
  decide +kernel

def eqsMlaShRootaaaaaa111 : List (P × P) := [([7,14,7,2,3],[8,9,7,0]), ([8,9,7,0],[9,3]), ([1,7,11,10],[17,9,9,10,9,8]), ([17,9,9,10,9,8],[5,10,7,4])]
def movesMlaShRootaaaaaa111 : List JointMove := [
  .swap [7,14,7,2,3] [8,9,7,0] ⟨[9,13], none⟩,
  .swap [8,9,7,0] [9,3] ⟨[9,13], none⟩,
  .forward ⟨[18,7,9,7], none⟩,
  .forward ⟨[9,16,16,16], some 14⟩,
  .forward ⟨[10,6,14,14,12], none⟩,
  .forward ⟨[1,7,11,10,8], some 6⟩,
  .swap [1,7,11,10] [17,9,9,10,9,8] ⟨[8], some 6⟩,
  .swap [17,9,9,10,9,8] [5,10,7,4] ⟨[8], some 6⟩,
  .forward ⟨[11,0,15,8,16], some 12⟩,
  .forward ⟨[2,2,6,14,15,10], none⟩,
  .forward ⟨[4,4,13,9,12,2], none⟩,
  .forward ⟨[8,9,7,0,5,5], none⟩]
theorem replayMlaShRootaaaaaa111_checked : replay eqsMlaShRootaaaaaa111 ⟨[7,14,7,2,3,9,13], none⟩ movesMlaShRootaaaaaa111 = true := by
  decide +kernel
theorem excludeMlaSh {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hN : N ≤ 45)
    (hb : List.Pairwise (sep M) ([18,7] :: (basis [11,0] [12]))) : False := by
  obtain ⟨qRoot, memRoot, eqRoot⟩ := options45 M hN ([18,7] :: (basis [11,0] [12])) (by decide +kernel) hb
    [9,3] [[8,9,7,0]] bannedJd
    (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ directJd_checked)
    (by decide +kernel)
  have qRootEq := List.mem_singleton.mp memRoot
  rw [qRootEq] at eqRoot
  obtain ⟨qRoota, memRoota, eqRoota⟩ := options45 M hN ([18,7] :: (basis [11,0] [12])) (by decide +kernel) hb
    [13,7] [[17,9,9,10,9,8]] bannedNh
    (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ directNh_checked)
    (by decide +kernel)
  have qRootaEq := List.mem_singleton.mp memRoota
  rw [qRootaEq] at eqRoota
  obtain ⟨qRootaa, memRootaa, eqRootaa⟩ := options45 M hN ([18,7] :: (basis [11,0] [12])) (by decide +kernel) hb
    [10,6,14] [[4,4,13,9]] bannedKgo
    (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ directKgo_checked)
    (by decide +kernel)
  have qRootaaEq := List.mem_singleton.mp memRootaa
  rw [qRootaaEq] at eqRootaa
  obtain ⟨qRootaaa, memRootaaa, eqRootaaa⟩ := options45 M hN ([18,7] :: (basis [11,0] [12])) (by decide +kernel) hb
    [2,15,3,2] [[17,9,9,10,9,8]] bannedCpdc
    (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ directCpdc_checked)
    (by decide +kernel)
  have qRootaaaEq := List.mem_singleton.mp memRootaaa
  rw [qRootaaaEq] at eqRootaaa
  obtain ⟨qRootaaaa, memRootaaaa, eqRootaaaa⟩ := options45 M hN ([18,7] :: (basis [11,0] [12])) (by decide +kernel) hb
    [5,10,7,4] [[17,9,9,10,9,8]] bannedFkhe
    (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ directFkhe_checked)
    (by decide +kernel)
  have qRootaaaaEq := List.mem_singleton.mp memRootaaaa
  rw [qRootaaaaEq] at eqRootaaaa
  obtain ⟨qRootaaaaa, memRootaaaaa, eqRootaaaaa⟩ := options45 M hN ([18,7] :: (basis [11,0] [12])) (by decide +kernel) hb
    [8,9,9,15,4,4] [[17,9,9,10,9,8]] bannedIjjpee
    (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ directIjjpee_checked)
    (by decide +kernel)
  have qRootaaaaaEq := List.mem_singleton.mp memRootaaaaa
  rw [qRootaaaaaEq] at eqRootaaaaa
  obtain ⟨qRootaaaaaa, memRootaaaaaa, eqRootaaaaaa⟩ := options45 M hN ([18,7] :: (basis [11,0] [12])) (by decide +kernel) hb
    [9,16,7] [[6,14,14,10,11,16], [17,9,9,10,9,8]] bannedJqh
    (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ directJqh_checked)
    (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at memRootaaaaaa
  rcases memRootaaaaaa with rfl | rfl
  ·
    have hStart := starts_accepted M hc hseed ⟨[6,14,14,10,11,16,16], some 14⟩ (by decide +kernel)
    refine replay_sound M hc hs eqsMlaShRootaaaaaa0 ?_ ⟨[6,14,14,10,11,16,16], some 14⟩ movesMlaShRootaaaaaa0 replayMlaShRootaaaaaa0_checked hStart
    intro edge hmEdge
    simp only [eqsMlaShRootaaaaaa0, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
    rcases hmEdge with rfl | rfl | rfl
    · exact eqRootaaaaaa.symm
    · exact eqRootaa
    · exact eqRoot.symm
  ·
    obtain ⟨qRootaaaaaa1, memRootaaaaaa1, eqRootaaaaaa1⟩ := options45 M hN ([18,7] :: (basis [11,0] [12])) (by decide +kernel) hb
      [1,7,11,10] [[6,14,14,10,11,16], [17,9,9,10,9,8]] bannedBhlk
      (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ directBhlk_checked)
      (by decide +kernel)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at memRootaaaaaa1
    rcases memRootaaaaaa1 with rfl | rfl
    ·
      have hStart := starts_accepted M hc hseed ⟨[6,14,14,10,11,16,16], some 14⟩ (by decide +kernel)
      refine replay_sound M hc hs eqsMlaShRootaaaaaa10 ?_ ⟨[6,14,14,10,11,16,16], some 14⟩ movesMlaShRootaaaaaa10 replayMlaShRootaaaaaa10_checked hStart
      intro edge hmEdge
      simp only [eqsMlaShRootaaaaaa10, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
      rcases hmEdge with rfl | rfl | rfl
      · exact eqRootaaaaaa1.symm
      · exact eqRootaaa
      · exact eqRootaaaaaa.symm
    ·
      obtain ⟨qRootaaaaaa11, memRootaaaaaa11, eqRootaaaaaa11⟩ := options45 M hN ([18,7] :: (basis [11,0] [12])) (by decide +kernel) hb
        [7,14,7,2,3] [[16,18,14], [8,9,7,0]] bannedHohcd
        (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ directHohcd_checked)
        (by decide +kernel)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at memRootaaaaaa11
      rcases memRootaaaaaa11 with rfl | rfl
      ·
        have hStart := starts_accepted M hc hseed ⟨[7,14,7,2,3,9,13], none⟩ (by decide +kernel)
        refine replay_sound M hc hs eqsMlaShRootaaaaaa110 ?_ ⟨[7,14,7,2,3,9,13], none⟩ movesMlaShRootaaaaaa110 replayMlaShRootaaaaaa110_checked hStart
        intro edge hmEdge
        simp only [eqsMlaShRootaaaaaa110, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
        rcases hmEdge with rfl | rfl | rfl
        · exact eqRootaaaaaa11
        · exact eqRoota
        · exact eqRootaaaaa.symm
      ·
        have hStart := starts_accepted M hc hseed ⟨[7,14,7,2,3,9,13], none⟩ (by decide +kernel)
        refine replay_sound M hc hs eqsMlaShRootaaaaaa111 ?_ ⟨[7,14,7,2,3,9,13], none⟩ movesMlaShRootaaaaaa111 replayMlaShRootaaaaaa111_checked hStart
        intro edge hmEdge
        simp only [eqsMlaShRootaaaaaa111, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
        rcases hmEdge with rfl | rfl | rfl | rfl
        · exact eqRootaaaaaa11
        · exact eqRoot.symm
        · exact eqRootaaaaaa1
        · exact eqRootaaaa.symm

end Fusion196.FortySix
