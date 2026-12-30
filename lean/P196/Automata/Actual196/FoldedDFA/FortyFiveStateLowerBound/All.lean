import P196.Automata.Actual196.FoldedDFA.FortyFiveStateLowerBound.Mla
import P196.Automata.Actual196.FoldedDFA.FortyFiveStateLowerBound.Mfk
import P196.Automata.Actual196.FoldedDFA.FortyFiveStateLowerBound.Ml
import P196.Automata.Actual196.FoldedDFA.FortyFiveStateLowerBound.Fcla
import P196.Automata.Actual196.FoldedDFA.FortyFiveStateLowerBound.Fcfk
import P196.Automata.Actual196.FoldedDFA.FortyFiveStateLowerBound.Fcl
import P196.Automata.Actual196.FoldedDFA.Actual196Certificate

namespace Fusion196.FortyFive
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def core (u : P) : List P := u :: [11,0,15] :: anchors

theorem core_pool {u q : P} (hu : u = [12] ∨ u = [5,2]) (hq : q ∈ core u) :
    q ∈ pool := by
  simp only [core, pool, List.mem_cons] at hq ⊢
  rcases hq with rfl | rfl | h
  · exact Or.inr (hu.imp_right Or.inl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inr h))

theorem fresh_prefix {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (u : P) (hu : u = [12] ∨ u = [5,2])
    (hp : List.Pairwise (sep M) (core u)) :
    List.Pairwise (sep M) (basis [11,0] u) ∨
    List.Pairwise (sep M) (basis [5,10] u) ∨
    List.Pairwise (sep M) (basis [11] u) := by
  classical
  by_cases ha : ∃ v ∈ core u, M.run M.start [11,0] = M.run M.start v
  · by_cases hk : ∃ v ∈ core u, M.run M.start [5,10] = M.run M.start v
    · by_cases hl : ∃ v ∈ core u, M.run M.start [11] = M.run M.start v
      · obtain ⟨a, am, ae⟩ := ha
        obtain ⟨k, km, ke⟩ := hk
        obtain ⟨l, lm, le⟩ := hl
        have hA : a = [6,14,14,10,11,16] := by
          by_cases h : a = [6,14,14,10,11,16]
          · exact h
          · exact False.elim (row_la M hc hs hseed a
              (List.mem_filter.mpr ⟨core_pool hu am, by simp [h]⟩) ae)
        have hK : k = [17,9,9,10] := by
          by_cases h : k = [17,9,9,10]
          · exact h
          · exact False.elim (row_fk M hc hs hseed k
              (List.mem_filter.mpr ⟨core_pool hu km, by simp [h]⟩) ke)
        rw [hA] at ae
        rw [hK] at ke
        by_cases hL : l = [5]
        · rw [hL] at le
          exact False.elim (avoid_fa M hc hs hseed
            (ae.symm.trans (congrArg (fun i => M.step i 0) le)))
        · by_cases hR : l = [17,9,9,10]
          · rw [hR] at le
            exact False.elim (avoid_fka M hc hs hseed
              (ae.symm.trans (congrArg (fun i => M.step i 0) (le.trans ke.symm))))
          · exact False.elim (row_l M hc hs hseed l
              (List.mem_filter.mpr ⟨core_pool hu lm, by simp [hL, hR]⟩) le)
      · exact Or.inr (Or.inr (List.pairwise_cons.mpr ⟨fun v hv he => hl ⟨v,hv,he⟩, hp⟩))
    · exact Or.inr (Or.inl (List.pairwise_cons.mpr ⟨fun v hv he => hk ⟨v,hv,he⟩, hp⟩))
  · exact Or.inl (List.pairwise_cons.mpr ⟨fun v hv he => ha ⟨v,hv,he⟩, hp⟩)

theorem any_actual196_invariant_needs_45_states {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩) : 45 ≤ N := by
  apply Nat.le_of_not_lt
  intro hlt
  have hN : N ≤ 44 := by omega
  have hp : List.Pairwise (sep M) ([11,0,15] :: anchors) :=
    List.pairwise_cons.mpr ⟨row_lap M hc hs hseed, separated M hc hs hseed⟩
  by_cases hm : M.run M.start [12] = M.run M.start [15,8,15]
  · have coreGood : List.Pairwise (sep M) (core [5,2]) :=
      liftToPairwise M
        (Fusion196.row_sound M hc hs _ (extended_accepted M hc hseed) _ _ _ checked_fc)
        (fun hf => twoMergesFalse M hc hs hseed hm hf) hp
    rcases fresh_prefix M hc hs hseed [5,2] (Or.inr rfl) coreGood with h | h | h
    · exact caseFcla M hc hs hseed hN h hm
    · exact caseFcfk M hc hs hseed hN h hm
    · exact caseFcl M hc hs hseed hN h hm
  · have coreGood : List.Pairwise (sep M) (core [12]) :=
      liftToPairwise M
        (Fusion196.row_sound M hc hs _ (extended_accepted M hc hseed) _ _ _ checked_m) hm hp
    rcases fresh_prefix M hc hs hseed [12] (Or.inl rfl) coreGood with h | h | h
    · exact caseMla M hc hs hseed hN h
    · exact caseMfk M hc hs hseed hN h
    · exact caseMl M hc hs hseed hN h

/-- The bound applies to the original four-part checker for decimal 196. -/
theorem passing_requires_45 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (hcheck : checkBooleanCertificate196 B raw rb = true) : 45 ≤ N := by
  simp only [checkBooleanCertificate196, Bool.and_eq_true, and_assoc] at hcheck
  rcases hcheck with ⟨hone, hsafety, hhorn, hseed⟩
  exact any_actual196_invariant_needs_45_states B.toDFA
    (horn_next_closed B.toDFA (fun s a b => rb s a b = true)
      ((checkHorn_iff B.toDFA rb).mp hhorn))
    (safety_rows_sound B raw hsafety ((checkOneHot_iff B).mp hone))
    ((checkActual196Seed_iff B).mp hseed)

#print axioms any_actual196_invariant_needs_45_states
#print axioms passing_requires_45
end Fusion196.FortyFive
