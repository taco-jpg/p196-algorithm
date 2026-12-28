import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.ExcludeMlaHohcd
import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.ExcludeMlaIjjpee
import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.ExcludeMlaKgo
import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.ExcludeMlaNh
import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.ExcludeMlaSh

namespace Fusion196.FortySix
open Fusion196.FortyFive
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent107.FoldedDFA.Encoding Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem finishMla {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hN : N ≤ 45)
    (hb : List.Pairwise (sep M) (basis [11,0] [12])) : False := by
  obtain ⟨qFixed1, memFixed1, eqFixed1⟩ := old_options M _ hb [8,9,9,15,4,4] [[17,9,9,10,9,8]]
        (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ tracesMlaIjjpee_checked)
        (excludeMlaIjjpee M hc hs hseed hN)
  have qFixed1Eq := List.mem_singleton.mp memFixed1
  rw [qFixed1Eq] at eqFixed1
  obtain ⟨qFixed2, memFixed2, eqFixed2⟩ := old_options M _ hb [10,6,14] [[4,4,13,9]]
        (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ tracesMlaKgo_checked)
        (excludeMlaKgo M hc hs hseed hN)
  have qFixed2Eq := List.mem_singleton.mp memFixed2
  rw [qFixed2Eq] at eqFixed2
  obtain ⟨qFixed3, memFixed3, eqFixed3⟩ := old_options M _ hb [13,7] [[17,9,9,10,9,8]]
        (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ tracesMlaNh_checked)
        (excludeMlaNh M hc hs hseed hN)
  have qFixed3Eq := List.mem_singleton.mp memFixed3
  rw [qFixed3Eq] at eqFixed3
  obtain ⟨qFixed4, memFixed4, eqFixed4⟩ := old_options M _ hb [18,7] [[16,18,14,1]]
        (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ tracesMlaSh_checked)
        (excludeMlaSh M hc hs hseed hN)
  have qFixed4Eq := List.mem_singleton.mp memFixed4
  rw [qFixed4Eq] at eqFixed4
  obtain ⟨qRoot, memRoot, eqRoot⟩ := old_options M _ hb [7,14,7,2,3] [[16,18,14], [8,9,7,0]]
        (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ tracesMlaHohcd_checked)
        (excludeMlaHohcd M hc hs hseed hN)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at memRoot
  rcases memRoot with rfl | rfl
  ·
    have hStart := starts_accepted M hc hseed ⟨[7,14,7,2,3,9,13], none⟩ (by decide +kernel)
    refine replay_sound M hc hs eqsMlaRoot0 ?_ ⟨[7,14,7,2,3,9,13], none⟩ movesMlaRoot0 replayMlaRoot0_checked hStart
    intro edge hmEdge
    simp only [eqsMlaRoot0, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
    rcases hmEdge with rfl | rfl | rfl
    · exact eqRoot
    · exact eqFixed3
    · exact eqFixed1.symm
  ·
    have hStart := starts_accepted M hc hseed ⟨[7,14,7,2,3,9,13], none⟩ (by decide +kernel)
    refine replay_sound M hc hs eqsMlaRoot1 ?_ ⟨[7,14,7,2,3,9,13], none⟩ movesMlaRoot1 replayMlaRoot1_checked hStart
    intro edge hmEdge
    simp only [eqsMlaRoot1, List.mem_cons, List.not_mem_nil, or_false] at hmEdge
    rcases hmEdge with rfl | rfl | rfl
    · exact eqRoot
    · exact eqFixed4.symm
    · exact eqFixed2

end Fusion196.FortySix
