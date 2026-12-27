import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core

/-! A persistent first-pair register for an arbitrary DFA.
Unlike exact-prefix isolation, this register survives every later symbol.
Its projection preserves the old run and every center bit. On the original
alphabet, words with different first pair labels can never share a state.
No invalid language is made Closed or Safe by merely copying its finals. -/
namespace Agent104.DFASafety.NativeRefinements.PersistentLeadingPairMemory0001
open Agent107.FoldedTransducer Agent107.FoldedDFA
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
variable {N : Nat}

def embedState (a : Fin N) (tag : Fin 19) : Fin (N * 19 + 1) :=
  ⟨a.val * 19 + tag.val + 1, by
    have ha := a.isLt
    have ht := tag.isLt
    omega⟩

def projectState (M : DFA N) (s : Fin (N * 19 + 1)) : Fin N :=
  if h : s.val = 0 then M.start
  else ⟨(s.val - 1) / 19, by have hs := s.isLt; omega⟩

def tagState (s : Fin (N * 19 + 1)) : Fin 19 :=
  ⟨(s.val - 1) % 19, Nat.mod_lt _ (by decide)⟩

def withLeadingPair (M : DFA N) : DFA (N * 19 + 1) where
  positive := by omega
  step s q := embedState (M.step (projectState M s) q)
    (if s.val = 0 then ⟨q % 19, Nat.mod_lt _ (by decide)⟩ else tagState s)
  final s c := M.final (projectState M s) c

private theorem embed_nonzero (a : Fin N) (tag : Fin 19) :
    (embedState a tag).val ≠ 0 := by
  change a.val * 19 + tag.val + 1 ≠ 0
  omega

private theorem project_embed (M : DFA N) (a : Fin N) (tag : Fin 19) :
    projectState M (embedState a tag) = a := by
  have hz := embed_nonzero a tag
  apply Fin.ext
  simp only [projectState, dif_neg hz, embedState]
  have ht := tag.isLt
  omega

private theorem tag_embed (a : Fin N) (tag : Fin 19) :
    tagState (embedState a tag) = tag := by
  apply Fin.ext
  change (a.val * 19 + tag.val + 1 - 1) % 19 = tag.val
  have ht := tag.isLt
  omega

private theorem step_nonzero (M : DFA N) (s : Fin (N * 19 + 1)) (q : Nat) :
    ((withLeadingPair M).step s q).val ≠ 0 := by
  exact embed_nonzero _ _

private theorem step_projection (M : DFA N) (s : Fin (N * 19 + 1)) (q : Nat) :
    projectState M ((withLeadingPair M).step s q) =
      M.step (projectState M s) q := by
  exact project_embed M _ _

private theorem run_projection (M : DFA N) (s : Fin (N * 19 + 1))
    (xs : List Nat) :
    projectState M ((withLeadingPair M).run s xs) =
      M.run (projectState M s) xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons q xs ih =>
      simpa only [DFA.run_cons, step_projection] using
        ih ((withLeadingPair M).step s q)

theorem acceptance_iff (M : DFA N) (w : Word) :
    (withLeadingPair M).accepts w ↔ M.accepts w := by
  change M.final
    (projectState M ((withLeadingPair M).run (withLeadingPair M).start w.pairs))
    w.center = true ↔ M.final (M.run M.start w.pairs) w.center = true
  rw [run_projection]
  rfl

private theorem tag_step (M : DFA N) (s : Fin (N * 19 + 1)) (q : Nat)
    (hs : s.val ≠ 0) :
    tagState ((withLeadingPair M).step s q) = tagState s := by
  change tagState (embedState (M.step (projectState M s) q)
    (if s.val = 0 then ⟨q % 19, Nat.mod_lt _ (by decide)⟩ else tagState s)) = _
  rw [if_neg hs, tag_embed]

private theorem tag_run (M : DFA N) (s : Fin (N * 19 + 1))
    (xs : List Nat) (hs : s.val ≠ 0) :
    tagState ((withLeadingPair M).run s xs) = tagState s := by
  induction xs generalizing s with
  | nil => rfl
  | cons q xs ih =>
      rw [DFA.run_cons, ih _ (step_nonzero M s q), tag_step M s q hs]

theorem first_pair_retained (M : DFA N) (a : Fin 19) (xs : List Nat) :
    tagState ((withLeadingPair M).run (withLeadingPair M).start (a.val :: xs)) = a := by
  rw [DFA.run_cons, tag_run M _ _ (step_nonzero M _ a.val)]
  change tagState (embedState (M.step M.start a.val)
    ⟨a.val % 19, Nat.mod_lt _ (by decide)⟩) = a
  rw [tag_embed]
  apply Fin.ext
  exact Nat.mod_eq_of_lt a.isLt

theorem distinct_first_pairs (M : DFA N) (a b : Fin 19)
    (hab : a ≠ b) (xs ys : List Nat) :
    (withLeadingPair M).run (withLeadingPair M).start (a.val :: xs) ≠
      (withLeadingPair M).run (withLeadingPair M).start (b.val :: ys) := by
  intro he
  have ht := congrArg tagState he
  rw [first_pair_retained, first_pair_retained] at ht
  exact hab ht

theorem original196_invariant_lifts (M : DFA N)
    (hc : Agent104.DFASafety.FinitePrefixCertificate.Closed M)
    (hs : Agent104.DFASafety.FinitePrefixCertificate.Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) :
    Agent104.DFASafety.FinitePrefixCertificate.Closed (withLeadingPair M) ∧
    Agent104.DFASafety.FinitePrefixCertificate.Safe (withLeadingPair M) ∧
    (withLeadingPair M).accepts ⟨[7], some 18⟩ := by
  refine ⟨?_, ?_, (acceptance_iff M _).mpr hseed⟩
  · intro L q hAd ha
    apply (acceptance_iff M _).mpr
    exact hc L q hAd ((acceptance_iff M _).mp ha)
  · intro L q hAd ha
    exact hs L q hAd ((acceptance_iff M _).mp ha)

#print axioms acceptance_iff
#print axioms first_pair_retained
#print axioms distinct_first_pairs
#print axioms original196_invariant_lifts
end Agent104.DFASafety.NativeRefinements.PersistentLeadingPairMemory0001
