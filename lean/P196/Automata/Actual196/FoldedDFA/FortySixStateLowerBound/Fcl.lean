import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.ExcludeFclFk

namespace Fusion196.FortySix
open Fusion196.FortyFive
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent107.FoldedDFA.Encoding Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem finishFcl {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hN : N ≤ 45)
    (hb : List.Pairwise (sep M) (basis [11] [5,2]))
    (hm : M.run M.start [12] = M.run M.start [15,8,15]) : False := by
  obtain ⟨qFixed0, memFixed0, eqFixed0⟩ := old_options M _ hb [5,10] [[17,9,9,10]]
        (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ tracesFclFk_checked)
        (excludeFclFk M hc hs hseed hN hm)
  have qFixed0Eq := List.mem_singleton.mp memFixed0
  rw [qFixed0Eq] at eqFixed0
  have hStart := starts_accepted M hc hseed ⟨[5,10,7,4], none⟩ (by decide +kernel)
  refine replay_sound M hc hs eqsFclRoot ?_ ⟨[5,10,7,4], none⟩ movesFclRoot replayFclRoot_checked hStart
  intro edge hmEdge
  simp only [eqsFclRoot, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
  rcases hmEdge with rfl | rfl
  · exact eqFixed0
  · exact hm.symm

end Fusion196.FortySix
