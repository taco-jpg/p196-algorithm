import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.ExcludeFclaPnjn

namespace Fusion196.FortySix
open Fusion196.FortyFive
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent107.FoldedDFA.Encoding Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem finishFcla {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hN : N ≤ 45)
    (hb : List.Pairwise (sep M) (basis [11,0] [5,2]))
    (hm : M.run M.start [12] = M.run M.start [15,8,15]) : False := by
  obtain ⟨qRoot, memRoot, eqRoot⟩ := old_options M _ hb [15,13,9,13] [[6,10], [9,16], [5,2]]
        (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ tracesFclaPnjn_checked)
        (excludeFclaPnjn M hc hs hseed hN hm)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at memRoot
  rcases memRoot with rfl | rfl | rfl
  ·
    have hStart := starts_accepted M hc hseed ⟨[6,10,4,4,6], some 4⟩ (by decide +kernel)
    refine replay_sound M hc hs eqsFclaRoot0 ?_ ⟨[6,10,4,4,6], some 4⟩ movesFclaRoot0 replayFclaRoot0_checked hStart
    intro edge hmEdge
    simp only [eqsFclaRoot0, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
    rcases hmEdge with rfl | rfl
    · exact eqRoot.symm
    · exact hm.symm
  ·
    have hStart := starts_accepted M hc hseed ⟨[9,16,7], none⟩ (by decide +kernel)
    refine replay_sound M hc hs eqsFclaRoot1 ?_ ⟨[9,16,7], none⟩ movesFclaRoot1 replayFclaRoot1_checked hStart
    intro edge hmEdge
    simp only [eqsFclaRoot1, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
    rcases hmEdge with rfl | rfl
    · exact eqRoot.symm
    · exact hm.symm
  ·
    have hStart := starts_accepted M hc hseed ⟨[15,13,9,13,2], none⟩ (by decide +kernel)
    refine replay_sound M hc hs eqsFclaRoot2 ?_ ⟨[15,13,9,13,2], none⟩ movesFclaRoot2 replayFclaRoot2_checked hStart
    intro edge hmEdge
    simp only [eqsFclaRoot2, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
    rcases hmEdge with rfl
    · exact eqRoot

end Fusion196.FortySix
