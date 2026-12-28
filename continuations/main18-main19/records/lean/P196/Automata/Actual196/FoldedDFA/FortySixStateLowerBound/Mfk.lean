import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.ExcludeMfkGkeeg
import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.ExcludeMfkL
import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.ExcludeMfkLa

namespace Fusion196.FortySix
open Fusion196.FortyFive
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent107.FoldedDFA.Encoding Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem finishMfk {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hN : N ≤ 45)
    (hb : List.Pairwise (sep M) (basis [5,10] [12])) : False := by
  obtain ⟨qRoot, memRoot, eqRoot⟩ := old_options M _ hb [11] [[5], [17,9,9,10]]
        (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ tracesMfkL_checked)
        (excludeMfkL M hc hs hseed hN)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at memRoot
  rcases memRoot with rfl | rfl
  ·
    obtain ⟨qRoot0, memRoot0, eqRoot0⟩ := old_options M _ hb [11,0] [[6,14,14,10,11,16], [5,10]]
        (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ tracesMfkLa_checked)
        (excludeMfkLa M hc hs hseed hN)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at memRoot0
    rcases memRoot0 with rfl | rfl
    ·
      have hStart := starts_accepted M hc hseed ⟨[6,14,14,10,11,16,16], some 14⟩ (by decide +kernel)
      refine replay_sound M hc hs eqsMfkRoot00 ?_ ⟨[6,14,14,10,11,16,16], some 14⟩ movesMfkRoot00 replayMfkRoot00_checked hStart
      intro edge hmEdge
      simp only [eqsMfkRoot00, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
      rcases hmEdge with rfl | rfl
      · exact eqRoot0.symm
      · exact eqRoot
    ·
      have hStart := starts_accepted M hc hseed ⟨[5,10,7,4], none⟩ (by decide +kernel)
      refine replay_sound M hc hs eqsMfkRoot01 ?_ ⟨[5,10,7,4], none⟩ movesMfkRoot01 replayMfkRoot01_checked hStart
      intro edge hmEdge
      simp only [eqsMfkRoot01, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
      rcases hmEdge with rfl | rfl
      · exact eqRoot0.symm
      · exact eqRoot
  ·
    obtain ⟨qRoot1, memRoot1, eqRoot1⟩ := old_options M _ hb [6,10,4,4,6] [[7,16,14], [16,18,14,1]]
        (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ tracesMfkGkeeg_checked)
        (excludeMfkGkeeg M hc hs hseed hN)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at memRoot1
    rcases memRoot1 with rfl | rfl
    ·
      have hStart := starts_accepted M hc hseed ⟨[7,16,14,6,1], none⟩ (by decide +kernel)
      refine replay_sound M hc hs eqsMfkRoot10 ?_ ⟨[7,16,14,6,1], none⟩ movesMfkRoot10 replayMfkRoot10_checked hStart
      intro edge hmEdge
      simp only [eqsMfkRoot10, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
      rcases hmEdge with rfl | rfl
      · exact eqRoot1.symm
      · exact eqRoot.symm
    ·
      have hStart := starts_accepted M hc hseed ⟨[16,18,14,1], some 0⟩ (by decide +kernel)
      refine replay_sound M hc hs eqsMfkRoot11 ?_ ⟨[16,18,14,1], some 0⟩ movesMfkRoot11 replayMfkRoot11_checked hStart
      intro edge hmEdge
      simp only [eqsMfkRoot11, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
      rcases hmEdge with rfl | rfl
      · exact eqRoot1.symm
      · exact eqRoot.symm

end Fusion196.FortySix
