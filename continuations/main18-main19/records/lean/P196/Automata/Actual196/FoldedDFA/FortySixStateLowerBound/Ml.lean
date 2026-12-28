import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.ExcludeMlFc
import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.ExcludeMlFk
import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.ExcludeMlLa

namespace Fusion196.FortySix
open Fusion196.FortyFive
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent107.FoldedDFA.Encoding Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem finishMl {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hN : N ≤ 45)
    (hb : List.Pairwise (sep M) (basis [11] [12])) : False := by
  obtain ⟨qFixed1, memFixed1, eqFixed1⟩ := old_options M _ hb [5,10] [[17,9,9,10]]
        (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ tracesMlFk_checked)
        (excludeMlFk M hc hs hseed hN)
  have qFixed1Eq := List.mem_singleton.mp memFixed1
  rw [qFixed1Eq] at eqFixed1
  obtain ⟨qFixed2, memFixed2, eqFixed2⟩ := old_options M _ hb [11,0] [[6,14,14,10,11,16]]
        (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ tracesMlLa_checked)
        (excludeMlLa M hc hs hseed hN)
  have qFixed2Eq := List.mem_singleton.mp memFixed2
  rw [qFixed2Eq] at eqFixed2
  obtain ⟨qRoot, memRoot, eqRoot⟩ := old_options M _ hb [5,2] [[3], [12]]
        (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ tracesMlFc_checked)
        (excludeMlFc M hc hs hseed hN)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at memRoot
  rcases memRoot with rfl | rfl
  ·
    have hStart := starts_accepted M hc hseed ⟨[11,0,15,8], none⟩ (by decide +kernel)
    refine replay_sound M hc hs eqsMlRoot0 ?_ ⟨[11,0,15,8], none⟩ movesMlRoot0 replayMlRoot0_checked hStart
    intro edge hmEdge
    simp only [eqsMlRoot0, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
    rcases hmEdge with rfl | rfl
    · exact eqFixed2
    · exact eqRoot.symm
  ·
    have hStart := starts_accepted M hc hseed ⟨[5,10,7,4], none⟩ (by decide +kernel)
    refine replay_sound M hc hs eqsMlRoot1 ?_ ⟨[5,10,7,4], none⟩ movesMlRoot1 replayMlRoot1_checked hStart
    intro edge hmEdge
    simp only [eqsMlRoot1, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
    rcases hmEdge with rfl | rfl
    · exact eqFixed1
    · exact eqRoot.symm

end Fusion196.FortySix
