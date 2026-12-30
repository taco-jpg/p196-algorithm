import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.FourthRows
namespace Fusion196
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 8000000

variable {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
  (hseed : M.accepts ⟨[7], some 18⟩)

theorem liftToPairwise {p q : P} (hrow : ∀ b ∈ omitOne q, sep M p b)
    (hne : M.run M.start p ≠ M.run M.start q)
    (hp : List.Pairwise (sep M) ([11,0,15] :: anchors)) :
    List.Pairwise (sep M) (p :: [11,0,15] :: anchors) := by
  refine List.pairwise_cons.mpr ⟨?_, hp⟩
  intro b hb
  by_cases he : b = q
  · subst b
    exact hne
  · exact hrow b (List.mem_filter.mpr ⟨List.mem_cons.mpr (Or.inr hb), by simp [he]⟩)

include hc hs hseed in
theorem choose43 :
    ∃ u : P, (u = [12] ∨ u = [5,2]) ∧
      List.Pairwise (sep M) (u :: [11,0,15] :: anchors) := by
  have hp : List.Pairwise (sep M) ([11,0,15] :: anchors) :=
    List.pairwise_cons.mpr ⟨row_lap M hc hs hseed, separated M hc hs hseed⟩
  by_cases h : M.run M.start [12] = M.run M.start [15,8,15]
  · exact ⟨[5,2], Or.inr rfl, liftToPairwise M
      (row_sound M hc hs _ (extended_accepted M hc hseed) _ _ _ checked_fc)
      (fun hf => twoMergesFalse M hc hs hseed h hf) hp⟩
  · exact ⟨[12], Or.inl rfl, liftToPairwise M
      (row_sound M hc hs _ (extended_accepted M hc hseed) _ _ _ checked_m) h hp⟩

include hc hs hseed in
theorem twoOptions (hlt : N < 44) {p a b : P}
    (hr : ∀ v ∈ withoutPair a b, sep M p v) :
    M.run M.start p = M.run M.start a ∨ M.run M.start p = M.run M.start b := by
  by_cases ha : M.run M.start p = M.run M.start a
  · exact Or.inl ha
  by_cases hb : M.run M.start p = M.run M.start b
  · exact Or.inr hb
  obtain ⟨u, hu, hp⟩ := choose43 M hc hs hseed
  have hw : ∀ v ∈ (u :: [11,0,15] :: anchors), sep M p v := by
    intro v hv
    by_cases h1 : v = a
    · subst v
      exact ha
    by_cases h2 : v = b
    · subst v
      exact hb
    have hpool : v ∈ pool := by
      simp only [pool, List.mem_cons] at hv ⊢
      rcases hv with rfl | h | h
      · exact Or.inr (hu.imp_right (fun x => Or.inl x))
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))
    exact hr v (List.mem_filter.mpr ⟨hpool, by simp [h1, h2]⟩)
  have h44 : 44 ≤ N :=
    size_bound M (p :: u :: [11,0,15] :: anchors) (List.pairwise_cons.mpr ⟨hw, hp⟩)
  exact False.elim (Nat.not_le.mpr hlt h44)

include hc hs hseed in
theorem any_actual196_invariant_needs_44_states : 44 ≤ N := by
  apply Nat.le_of_not_lt
  intro hlt
  have ha := or_self_iff.mp (twoOptions M hc hs hseed hlt (row_la M hc hs hseed))
  have hk := or_self_iff.mp (twoOptions M hc hs hseed hlt (row_fk M hc hs hseed))
  rcases twoOptions M hc hs hseed hlt (row_l M hc hs hseed) with hl | hl
  · apply avoid_fa M hc hs hseed
    exact ha.symm.trans (congrArg (fun i => M.step i 0) hl)
  · apply avoid_fka M hc hs hseed
    exact ha.symm.trans (congrArg (fun i => M.step i 0) (hl.trans hk.symm))

#print axioms any_actual196_invariant_needs_44_states
end Fusion196
