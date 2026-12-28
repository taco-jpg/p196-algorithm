import P196.Automata.Actual196.FoldedDFA.FortyFiveStateLowerBound.FclFk

namespace Fusion196.FortyFive
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def eqsFclRoot : List (P × P) := [([5,10],[17,9,9,10]), ([15,8,15],[12])]
def movesFclRoot : List JointMove := [
  .swap [5,10] [17,9,9,10] ⟨[7,4], none⟩,
  .forward ⟨[8,8,0,1,8,11], some 8⟩,
  .forward ⟨[16,16,0,2,17,2], some 18⟩,
  .forward ⟨[7,14,7,2,10,10,11], none⟩,
  .forward ⟨[15,8,15,5,1,2,4], none⟩,
  .swap [15,8,15] [12] ⟨[5,1,2,4], none⟩,
  .forward ⟨[3,8,6,3,6], some 8⟩]
theorem replayFclRoot_checked : replay eqsFclRoot ⟨[5,10,7,4], none⟩ movesFclRoot = true := by
  decide +kernel
theorem caseFcl {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hN : N ≤ 44)
    (hb : List.Pairwise (sep M) (basis [11] [5,2]))
    (hm : M.run M.start [12] = M.run M.start [15,8,15]) : False := by
  obtain ⟨qFixed0, memFixed0, eqFixed0⟩ := optionsFclFk M hc hs hseed hN hb
  have qFixed0Eq := List.mem_singleton.mp memFixed0
  rw [qFixed0Eq] at eqFixed0
  have hStart := starts_accepted M hc hseed ⟨[5,10,7,4], none⟩ (by decide +kernel)
  refine replay_sound M hc hs eqsFclRoot ?_ ⟨[5,10,7,4], none⟩ movesFclRoot replayFclRoot_checked hStart
  intro edge hmEdge
  simp only [eqsFclRoot, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
  rcases hmEdge with rfl | rfl
  · exact eqFixed0
  · exact hm.symm

end Fusion196.FortyFive
