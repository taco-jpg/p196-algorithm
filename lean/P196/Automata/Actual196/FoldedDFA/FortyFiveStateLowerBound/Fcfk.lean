import P196.Automata.Actual196.FoldedDFA.FortyFiveStateLowerBound.FcfkPnjn

namespace Fusion196.FortyFive
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def eqsFcfkRoot0 : List (P × P) := [([6,10],[15,13,9,13]), ([15,8,15],[12])]
def movesFcfkRoot0 : List JointMove := [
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
theorem replayFcfkRoot0_checked : replay eqsFcfkRoot0 ⟨[6,10,4,4,6], some 4⟩ movesFcfkRoot0 = true := by
  decide +kernel

def eqsFcfkRoot1 : List (P × P) := [([9,16],[15,13,9,13]), ([15,8,15],[12])]
def movesFcfkRoot1 : List JointMove := [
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
theorem replayFcfkRoot1_checked : replay eqsFcfkRoot1 ⟨[9,16,7], none⟩ movesFcfkRoot1 = true := by
  decide +kernel

def eqsFcfkRoot2 : List (P × P) := [([15,13,9,13],[5,2])]
def movesFcfkRoot2 : List JointMove := [
  .swap [15,13,9,13] [5,2] ⟨[2], none⟩]
theorem replayFcfkRoot2_checked : replay eqsFcfkRoot2 ⟨[15,13,9,13,2], none⟩ movesFcfkRoot2 = true := by
  decide +kernel
theorem caseFcfk {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hN : N ≤ 44)
    (hb : List.Pairwise (sep M) (basis [5,10] [5,2]))
    (hm : M.run M.start [12] = M.run M.start [15,8,15]) : False := by
  obtain ⟨qRoot, memRoot, eqRoot⟩ := optionsFcfkPnjn M hc hs hseed hN hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at memRoot
  rcases memRoot with rfl | rfl | rfl
  ·
    have hStart := starts_accepted M hc hseed ⟨[6,10,4,4,6], some 4⟩ (by decide +kernel)
    refine replay_sound M hc hs eqsFcfkRoot0 ?_ ⟨[6,10,4,4,6], some 4⟩ movesFcfkRoot0 replayFcfkRoot0_checked hStart
    intro edge hmEdge
    simp only [eqsFcfkRoot0, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
    rcases hmEdge with rfl | rfl
    · exact eqRoot.symm
    · exact hm.symm
  ·
    have hStart := starts_accepted M hc hseed ⟨[9,16,7], none⟩ (by decide +kernel)
    refine replay_sound M hc hs eqsFcfkRoot1 ?_ ⟨[9,16,7], none⟩ movesFcfkRoot1 replayFcfkRoot1_checked hStart
    intro edge hmEdge
    simp only [eqsFcfkRoot1, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
    rcases hmEdge with rfl | rfl
    · exact eqRoot.symm
    · exact hm.symm
  ·
    have hStart := starts_accepted M hc hseed ⟨[15,13,9,13,2], none⟩ (by decide +kernel)
    refine replay_sound M hc hs eqsFcfkRoot2 ?_ ⟨[15,13,9,13,2], none⟩ movesFcfkRoot2 replayFcfkRoot2_checked hStart
    intro edge hmEdge
    simp only [eqsFcfkRoot2, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
    rcases hmEdge with rfl
    · exact eqRoot

end Fusion196.FortyFive
