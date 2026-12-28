import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.RowFk
import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.RowGkeeg

namespace Fusion196.FortySix
open Fusion196.FortyFive
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent107.FoldedDFA.Encoding Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def eqsMlFcRoota0 : List (P × P) := [([7,16,14],[6,10,4,4,6]), ([17,9,9,10],[5,10])]
def movesMlFcRoota0 : List JointMove := [
  .swap [7,16,14] [6,10,4,4,6] ⟨[6,1], none⟩,
  .forward ⟨[13,0,9,8,12,12,2], none⟩,
  .forward ⟨[4,4,9,17,11,6,5], some 4⟩,
  .forward ⟨[8,9,9,15,3,13,10], some 8⟩,
  .forward ⟨[17,9,9,10,8,7,1], some 18⟩,
  .swap [17,9,9,10] [5,10] ⟨[8,7,1], some 18⟩,
  .forward ⟨[11,0,17,14,3], some 16⟩,
  .forward ⟨[2,2,8,13,8,10], none⟩,
  .forward ⟨[4,4,17,6,18,1], none⟩,
  .forward ⟨[8,9,14,14,16,3], none⟩,
  .forward ⟨[17,9,9,10,13,7], none⟩,
  .forward ⟨[8,8,0,1,5,11], some 14⟩,
  .forward ⟨[16,16,0,2,11,3], some 10⟩,
  .forward ⟨[7,14,7,2,4,5,4], none⟩,
  .forward ⟨[15,8,15,4,8,10,8], none⟩,
  .forward ⟨[6,14,14,10,12,9,9], some 16⟩,
  .forward ⟨[13,9,10,2,6,0,0], some 14⟩,
  .forward ⟨[4,4,1,3,8,6,0,5], none⟩]
theorem replayMlFcRoota0_checked : replay eqsMlFcRoota0 ⟨[7,16,14,6,1], none⟩ movesMlFcRoota0 = true := by
  decide +kernel

def eqsMlFcRoota1 : List (P × P) := [([16,18,14,1],[6,10,4,4,6]), ([17,9,9,10],[5,10])]
def movesMlFcRoota1 : List JointMove := [
  .swap [16,18,14,1] [6,10,4,4,6] ⟨[], some 0⟩,
  .forward ⟨[13,0,9,8,12], some 0⟩,
  .forward ⟨[4,4,9,17,11,3], none⟩,
  .forward ⟨[8,9,9,15,3,7], none⟩,
  .forward ⟨[17,9,9,10,7,14], none⟩,
  .swap [17,9,9,10] [5,10] ⟨[7,14], none⟩,
  .forward ⟨[11,0,16,9], none⟩,
  .forward ⟨[2,2,7,7], some 0⟩]
theorem replayMlFcRoota1_checked : replay eqsMlFcRoota1 ⟨[16,18,14,1], some 0⟩ movesMlFcRoota1 = true := by
  decide +kernel
theorem excludeMlFc {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hN : N ≤ 45)
    (hb : List.Pairwise (sep M) ([5,2] :: (basis [11] [12]))) : False := by
  obtain ⟨qRoot, memRoot, eqRoot⟩ := options45 M hN ([5,2] :: (basis [11] [12])) (by decide +kernel) hb
    [5,10] [[17,9,9,10]] bannedFk
    (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ directFk_checked)
    (by decide +kernel)
  have qRootEq := List.mem_singleton.mp memRoot
  rw [qRootEq] at eqRoot
  obtain ⟨qRoota, memRoota, eqRoota⟩ := options45 M hN ([5,2] :: (basis [11] [12])) (by decide +kernel) hb
    [6,10,4,4,6] [[7,16,14], [16,18,14,1]] bannedGkeeg
    (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ directGkeeg_checked)
    (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at memRoota
  rcases memRoota with rfl | rfl
  ·
    have hStart := starts_accepted M hc hseed ⟨[7,16,14,6,1], none⟩ (by decide +kernel)
    refine replay_sound M hc hs eqsMlFcRoota0 ?_ ⟨[7,16,14,6,1], none⟩ movesMlFcRoota0 replayMlFcRoota0_checked hStart
    intro edge hmEdge
    simp only [eqsMlFcRoota0, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
    rcases hmEdge with rfl | rfl
    · exact eqRoota.symm
    · exact eqRoot.symm
  ·
    have hStart := starts_accepted M hc hseed ⟨[16,18,14,1], some 0⟩ (by decide +kernel)
    refine replay_sound M hc hs eqsMlFcRoota1 ?_ ⟨[16,18,14,1], some 0⟩ movesMlFcRoota1 replayMlFcRoota1_checked hStart
    intro edge hmEdge
    simp only [eqsMlFcRoota1, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
    rcases hmEdge with rfl | rfl
    · exact eqRoota.symm
    · exact eqRoot.symm

end Fusion196.FortySix
