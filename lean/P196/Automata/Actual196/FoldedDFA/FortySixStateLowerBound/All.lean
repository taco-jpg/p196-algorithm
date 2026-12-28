import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.Fcfk
import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.Fcl
import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.Fcla
import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.Mfk
import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.Ml
import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.Mla

namespace Fusion196.FortySix
open Fusion196.FortyFive
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent107.FoldedDFA.Encoding Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem any_actual196_invariant_needs_46_states {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩) : 46 ≤ N := by
  apply Nat.le_of_not_lt
  intro hlt
  have hN : N ≤ 45 := by omega
  have hp : List.Pairwise (sep M) ([11,0,15] :: anchors) :=
    List.pairwise_cons.mpr ⟨row_lap M hc hs hseed, separated M hc hs hseed⟩
  by_cases hm : M.run M.start [12] = M.run M.start [15,8,15]
  · have coreGood : List.Pairwise (sep M) (core [5,2]) :=
      liftToPairwise M
        (Fusion196.row_sound M hc hs _ (extended_accepted M hc hseed) _ _ _ checked_fc)
        (fun hf => twoMergesFalse M hc hs hseed hm hf) hp
    rcases fresh_prefix M hc hs hseed [5,2] (Or.inr rfl) coreGood with h | h | h
    · exact finishFcla M hc hs hseed hN h hm
    · exact finishFcfk M hc hs hseed hN h hm
    · exact finishFcl M hc hs hseed hN h hm
  · have coreGood : List.Pairwise (sep M) (core [12]) :=
      liftToPairwise M
        (Fusion196.row_sound M hc hs _ (extended_accepted M hc hseed) _ _ _ checked_m) hm hp
    rcases fresh_prefix M hc hs hseed [12] (Or.inl rfl) coreGood with h | h | h
    · exact finishMla M hc hs hseed hN h
    · exact finishMfk M hc hs hseed hN h
    · exact finishMl M hc hs hseed hN h

/-- The bound applies to the original four-part checker for decimal 196. -/
theorem passing_requires_46 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (hcheck : checkBooleanCertificate196 B raw rb = true) : 46 ≤ N := by
  simp only [checkBooleanCertificate196, Bool.and_eq_true, and_assoc] at hcheck
  rcases hcheck with ⟨hone, hsafety, hhorn, hseed⟩
  exact any_actual196_invariant_needs_46_states B.toDFA
    (horn_next_closed B.toDFA (fun s a b => rb s a b = true)
      ((checkHorn_iff B.toDFA rb).mp hhorn))
    (safety_rows_sound B raw hsafety ((checkOneHot_iff B).mp hone))
    ((checkActual196Seed_iff B).mp hseed)

#print axioms any_actual196_invariant_needs_46_states
#print axioms passing_requires_46

end Fusion196.FortySix
