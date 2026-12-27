import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core

/-! One additive trie for all eleven already-certified positive pair lists.
The 26 fresh states store entire pair-list prefixes; the old DFA is retained
as a shifted fallback. Centers are never consumed as pair labels. Copied
finals preserve the original language, so this normalization alone does not
repair a non-Closed language. The constructor generalizes the accepted
FreshSymbol isolation argument to this exact finite prefix family. -/
namespace Agent104.DFASafety.NativeRefinements.CertifiedPositivePrefixIsolation0001
open Agent107.FoldedTransducer Agent107.FoldedDFA
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def prefixTable : Array (List Nat) := #[
  [],
  [7],
  [15],
  [6],
  [6, 13],
  [13],
  [13, 7],
  [4],
  [4, 11],
  [9],
  [9, 3],
  [18],
  [18, 7],
  [9, 16],
  [9, 16, 7],
  [10],
  [10, 6],
  [10, 6, 14],
  [1],
  [1, 7],
  [1, 7, 11],
  [1, 7, 11, 10],
  [2],
  [2, 15],
  [2, 15, 3],
  [2, 15, 3, 2]]

def prefixWord (i : Fin 26) : List Nat := prefixTable.getD i.val []

def childTable : Array (Array (Option (Fin 26))) := #[
  #[none, some ⟨18, by decide⟩, some ⟨22, by decide⟩, none, some ⟨7, by decide⟩, none, some ⟨3, by decide⟩, some ⟨1, by decide⟩, none, some ⟨9, by decide⟩, some ⟨15, by decide⟩, none, none, some ⟨5, by decide⟩, none, some ⟨2, by decide⟩, none, none, some ⟨11, by decide⟩],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, some ⟨4, by decide⟩, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, some ⟨6, by decide⟩, none, none, none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, some ⟨8, by decide⟩, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none],
  #[none, none, none, some ⟨10, by decide⟩, none, none, none, none, none, none, none, none, none, none, none, none, some ⟨13, by decide⟩, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, some ⟨12, by decide⟩, none, none, none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, some ⟨14, by decide⟩, none, none, none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, some ⟨16, by decide⟩, none, none, none, none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, some ⟨17, by decide⟩, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, some ⟨19, by decide⟩, none, none, none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, some ⟨20, by decide⟩, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, some ⟨21, by decide⟩, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some ⟨23, by decide⟩, none, none, none],
  #[none, none, none, some ⟨24, by decide⟩, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none],
  #[none, none, some ⟨25, by decide⟩, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]]

def child (i : Fin 26) (a : Nat) : Option (Fin 26) :=
  if a < 19 then (childTable.getD i.val #[]).getD a none else none

/-- Only the new trie structure is reflected here; no physical step is checked. -/
theorem trie_edges_checked :
    ∀ i : Fin 26, ∀ a : Fin 19,
      match child i a.val with
      | none => True
      | some j => prefixWord j = prefixWord i ++ [a.val] := by
  letI : ∀ (i : Fin 26) (a : Fin 19),
      Decidable (match child i a.val with
        | none => True
        | some j => prefixWord j = prefixWord i ++ [a.val]) :=
    fun i a =>
      match child i a.val with
      | none => inferInstance
      | some j => inferInstance
  decide +kernel

private theorem child_prefix (i : Fin 26) (a : Nat) (j : Fin 26)
    (h : child i a = some j) : prefixWord j = prefixWord i ++ [a] := by
  by_cases ha : a < 19
  · have hc := trie_edges_checked i ⟨a, ha⟩
    simpa only [h] using hc
  · simp only [child, if_neg ha] at h
    cases h

variable {N : Nat}

def embedState (a : Fin N) : Fin (N + 26) :=
  ⟨a.val + 26, by have ha := a.isLt; omega⟩

def freshState (N : Nat) (i : Fin 26) : Fin (N + 26) :=
  ⟨i.val, by have hi := i.isLt; omega⟩

def projectState (M : DFA N) (s : Fin (N + 26)) : Fin N :=
  if h : s.val < 26 then M.run M.start (prefixWord ⟨s.val, h⟩)
  else ⟨s.val - 26, by have hs := s.isLt; omega⟩

def withPositiveTrie (M : DFA N) : DFA (N + 26) where
  positive := by omega
  step s q :=
    if h : s.val < 26 then
      match child ⟨s.val, h⟩ q with
      | some j => freshState N j
      | none => embedState (M.step (projectState M s) q)
    else embedState (M.step (projectState M s) q)
  final s c := M.final (projectState M s) c

private theorem project_embed (M : DFA N) (a : Fin N) :
    projectState M (embedState a) = a := by
  have h : ¬ (embedState a).val < 26 := by
    change ¬ a.val + 26 < 26
    omega
  rw [projectState, dif_neg h]
  apply Fin.ext
  change a.val + 26 - 26 = a.val
  omega

private theorem project_fresh (M : DFA N) (i : Fin 26) :
    projectState M (freshState N i) = M.run M.start (prefixWord i) := by
  simp [projectState, freshState, i.isLt]

private theorem step_projection (M : DFA N) (s : Fin (N + 26)) (q : Nat) :
    projectState M ((withPositiveTrie M).step s q) =
      M.step (projectState M s) q := by
  change projectState M
    (if h : s.val < 26 then
      (match child ⟨s.val, h⟩ q with
       | some j => freshState N j
       | none => embedState (M.step (projectState M s) q))
     else embedState (M.step (projectState M s) q)) = _
  by_cases hs : s.val < 26
  · rw [dif_pos hs]
    cases hc : child ⟨s.val, hs⟩ q with
    | none => simp only [hc, project_embed]
    | some j =>
        simp only [hc]
        rw [project_fresh, child_prefix ⟨s.val, hs⟩ q j hc,
          M.run_append, M.run_singleton]
        have hp : projectState M s = M.run M.start (prefixWord ⟨s.val, hs⟩) := by
          simp [projectState, hs]
        rw [hp]
  · rw [dif_neg hs, project_embed]

private theorem run_projection (M : DFA N) (s : Fin (N + 26))
    (xs : List Nat) :
    projectState M ((withPositiveTrie M).run s xs) =
      M.run (projectState M s) xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons q xs ih =>
      simpa only [DFA.run_cons, step_projection] using
        ih ((withPositiveTrie M).step s q)

theorem acceptance_iff (M : DFA N) (w : Word) :
    (withPositiveTrie M).accepts w ↔ M.accepts w := by
  change M.final
    (projectState M ((withPositiveTrie M).run (withPositiveTrie M).start w.pairs))
    w.center = true ↔ M.final (M.run M.start w.pairs) w.center = true
  rw [run_projection]
  rfl

private theorem step_prefix_track (M : DFA N) (s : Fin (N + 26))
    (a : Nat) (xs : List Nat)
    (ht : ∀ i : Fin 26, s = freshState N i → prefixWord i = xs) :
    ∀ i : Fin 26, (withPositiveTrie M).step s a = freshState N i →
      prefixWord i = xs ++ [a] := by
  intro i he
  by_cases hs : s.val < 26
  · cases hc : child ⟨s.val, hs⟩ a with
    | none =>
        have hstep : (withPositiveTrie M).step s a =
            embedState (M.step (projectState M s) a) := by
          simp [withPositiveTrie, hs, hc]
        have hv := congrArg Fin.val he
        rw [hstep] at hv
        change (M.step (projectState M s) a).val + 26 = i.val at hv
        have hi := i.isLt
        omega
    | some j =>
        have hstep : (withPositiveTrie M).step s a = freshState N j := by
          simp [withPositiveTrie, hs, hc]
        have hji : j = i :=
          Fin.ext (congrArg (fun s : Fin (N + 26) => s.val) (hstep.symm.trans he))
        subst i
        have hsource : s = freshState N ⟨s.val, hs⟩ := Fin.ext rfl
        rw [child_prefix ⟨s.val, hs⟩ a j hc, ht ⟨s.val, hs⟩ hsource]
  · have hstep : (withPositiveTrie M).step s a =
        embedState (M.step (projectState M s) a) := by
      simp [withPositiveTrie, hs]
    have hv := congrArg Fin.val he
    rw [hstep] at hv
    change (M.step (projectState M s) a).val + 26 = i.val at hv
    have hi := i.isLt
    omega

private theorem run_prefix_track (M : DFA N) (s : Fin (N + 26))
    (xs pre : List Nat)
    (ht : ∀ i : Fin 26, s = freshState N i → prefixWord i = pre) :
    ∀ i : Fin 26, (withPositiveTrie M).run s xs = freshState N i →
      prefixWord i = pre ++ xs := by
  induction xs generalizing s pre with
  | nil =>
      intro i he
      simpa only [List.append_nil] using ht i he
  | cons a xs ih =>
      intro i he
      have hp := ih ((withPositiveTrie M).step s a) (pre ++ [a])
        (step_prefix_track M s a pre ht) i he
      simpa only [List.append_assoc, List.singleton_append] using hp

/-- Every fresh terminal state records the complete pair list, for all Nat labels. -/
theorem fresh_prefix_unique (M : DFA N) (i : Fin 26) (xs : List Nat)
    (h : (withPositiveTrie M).run (withPositiveTrie M).start xs = freshState N i) :
    xs = prefixWord i := by
  have hstart : ∀ j : Fin 26,
      (withPositiveTrie M).start = freshState N j → prefixWord j = [] := by
    intro j he
    have hv : 0 = j.val := congrArg Fin.val he
    have hj : j = (0 : Fin 26) := Fin.ext hv.symm
    subst j
    rfl
  have hp := run_prefix_track M (withPositiveTrie M).start xs [] hstart i h
  simpa only [List.nil_append] using hp.symm

/-- These equalities only identify runs; they assert no unconditional acceptance. -/
theorem certified_prefix_runs (M : DFA N) :
    (withPositiveTrie M).run (withPositiveTrie M).start [7] = freshState N (1 : Fin 26) ∧
    (withPositiveTrie M).run (withPositiveTrie M).start [15] = freshState N (2 : Fin 26) ∧
    (withPositiveTrie M).run (withPositiveTrie M).start [6, 13] = freshState N (4 : Fin 26) ∧
    (withPositiveTrie M).run (withPositiveTrie M).start [13, 7] = freshState N (6 : Fin 26) ∧
    (withPositiveTrie M).run (withPositiveTrie M).start [4, 11] = freshState N (8 : Fin 26) ∧
    (withPositiveTrie M).run (withPositiveTrie M).start [9, 3] = freshState N (10 : Fin 26) ∧
    (withPositiveTrie M).run (withPositiveTrie M).start [18, 7] = freshState N (12 : Fin 26) ∧
    (withPositiveTrie M).run (withPositiveTrie M).start [9, 16, 7] = freshState N (14 : Fin 26) ∧
    (withPositiveTrie M).run (withPositiveTrie M).start [10, 6, 14] = freshState N (17 : Fin 26) ∧
    (withPositiveTrie M).run (withPositiveTrie M).start [1, 7, 11, 10] = freshState N (21 : Fin 26) ∧
    (withPositiveTrie M).run (withPositiveTrie M).start [2, 15, 3, 2] = freshState N (25 : Fin 26) := by
  exact ⟨rfl, ⟨rfl, ⟨rfl, ⟨rfl, ⟨rfl, ⟨rfl, ⟨rfl, ⟨rfl, ⟨rfl, ⟨rfl, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- The first alias in the rejected depth-three candidate is removed uniformly. -/
theorem first_alias_separated (M : DFA N) :
    (withPositiveTrie M).run (withPositiveTrie M).start [9, 3] ≠
      (withPositiveTrie M).run (withPositiveTrie M).start [2, 3, 7, 0] := by
  intro he
  have hk : (withPositiveTrie M).run (withPositiveTrie M).start [9, 3] =
      freshState N (10 : Fin 26) := rfl
  have hw := fresh_prefix_unique M (10 : Fin 26) [2, 3, 7, 0] (he.symm.trans hk)
  change [2, 3, 7, 0] = [9, 3] at hw
  have hl := congrArg List.length hw
  simp only [List.length_cons, List.length_nil] at hl
  omega

theorem original196_invariant_lifts (M : DFA N)
    (hc : Agent104.DFASafety.FinitePrefixCertificate.Closed M)
    (hs : Agent104.DFASafety.FinitePrefixCertificate.Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) :
    Agent104.DFASafety.FinitePrefixCertificate.Closed (withPositiveTrie M) ∧
    Agent104.DFASafety.FinitePrefixCertificate.Safe (withPositiveTrie M) ∧
    (withPositiveTrie M).accepts ⟨[7], some 18⟩ := by
  refine ⟨?_, ?_, (acceptance_iff M _).mpr hseed⟩
  · intro L q hAd ha
    apply (acceptance_iff M _).mpr
    exact hc L q hAd ((acceptance_iff M _).mp ha)
  · intro L q hAd ha
    exact hs L q hAd ((acceptance_iff M _).mp ha)

#print axioms acceptance_iff
#print axioms fresh_prefix_unique
#print axioms first_alias_separated
#print axioms original196_invariant_lifts
end Agent104.DFASafety.NativeRefinements.CertifiedPositivePrefixIsolation0001
