import P196.Automata.Actual196.FoldedDFA.FinitePrefixCertificate.Core

/-! Increasing the counted state set of the original folded DFA.
Every added state is an unreachable rejecting self-loop state. The accepted
language is preserved for every Word, including every Nat pair symbol and
every optional center. An exact-size refutation remains an explicit premise. -/
namespace Agent104.DFASafety.DFAStatePadding
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def liftState {N K : Nat} (hNK : N ≤ K) (s : Fin N) : Fin K :=
  ⟨s.val, Nat.lt_of_lt_of_le s.isLt hNK⟩

def pad {N K : Nat} (M : DFA N) (hNK : N ≤ K) : DFA K where
  positive := Nat.lt_of_lt_of_le M.positive hNK
  step := fun s q =>
    if h : s.val < N then liftState hNK (M.step ⟨s.val, h⟩ q) else s
  final := fun s c =>
    if h : s.val < N then M.final ⟨s.val, h⟩ c else false

private theorem step_liftState {N K : Nat} (M : DFA N) (hNK : N ≤ K)
    (s : Fin N) (q : Nat) :
    (pad M hNK).step (liftState hNK s) q = liftState hNK (M.step s q) := by
  simp [pad, liftState, s.isLt]

private theorem final_liftState {N K : Nat} (M : DFA N) (hNK : N ≤ K)
    (s : Fin N) (c : Option Nat) :
    (pad M hNK).final (liftState hNK s) c = M.final s c := by
  simp [pad, liftState, s.isLt]

theorem run_pad {N K : Nat} (M : DFA N) (hNK : N ≤ K)
    (s : Fin N) (xs : List Nat) :
    (pad M hNK).run (liftState hNK s) xs = liftState hNK (M.run s xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons q xs ih =>
      change (pad M hNK).run ((pad M hNK).step (liftState hNK s) q) xs =
        liftState hNK (M.run (M.step s q) xs)
      rw [step_liftState]
      exact ih (M.step s q)

theorem accepts_pad {N K : Nat} (M : DFA N) (hNK : N ≤ K) (w : Word) :
    (pad M hNK).accepts w ↔ M.accepts w := by
  have hstart : liftState hNK M.start = (pad M hNK).start := rfl
  change (pad M hNK).final ((pad M hNK).run (pad M hNK).start w.pairs)
      w.center = true ↔ M.final (M.run M.start w.pairs) w.center = true
  rw [← hstart, run_pad, final_liftState]

theorem closed_pad {N K : Nat} (M : DFA N) (hNK : N ≤ K)
    (hc : Closed M) : Closed (pad M hNK) := by
  intro L q had ha
  apply (accepts_pad M hNK _).2
  exact hc L q had ((accepts_pad M hNK _).1 ha)

theorem safe_pad {N K : Nat} (M : DFA N) (hNK : N ≤ K)
    (hs : Safe M) : Safe (pad M hNK) := by
  intro L q had ha
  exact hs L q had ((accepts_pad M hNK _).1 ha)

theorem added_state_step {N K : Nat} (M : DFA N) (hNK : N ≤ K)
    (s : Fin K) (hs : N ≤ s.val) (q : Nat) :
    (pad M hNK).step s q = s := by
  have hn : ¬ s.val < N := by omega
  simp [pad, hn]

theorem added_state_final {N K : Nat} (M : DFA N) (hNK : N ≤ K)
    (s : Fin K) (hs : N ≤ s.val) (c : Option Nat) :
    (pad M hNK).final s c = false := by
  have hn : ¬ s.val < N := by omega
  simp [pad, hn]

theorem exists_padding {N K : Nat} (M : DFA N) (hNK : N ≤ K)
    (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩) :
    ∃ R : DFA K, Closed R ∧ Safe R ∧ R.accepts ⟨[7], some 18⟩ ∧
      ∀ w : Word, R.accepts w ↔ M.accepts w := by
  exact ⟨pad M hNK, closed_pad M hNK hc, safe_pad M hNK hs,
    (accepts_pad M hNK _).2 hseed, accepts_pad M hNK⟩

theorem no_smaller_of_no_exact {K : Nat}
    (href : ∀ R : DFA K, Closed R → Safe R → R.accepts ⟨[7], some 18⟩ → False)
    {N : Nat} (M : DFA N) (hNK : N ≤ K)
    (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩) : False := by
  exact href (pad M hNK) (closed_pad M hNK hc) (safe_pad M hNK hs)
    ((accepts_pad M hNK _).2 hseed)

theorem bound_of_no_exact {K : Nat}
    (href : ∀ R : DFA K, Closed R → Safe R → R.accepts ⟨[7], some 18⟩ → False)
    {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) : K < N := by
  by_cases hNK : N ≤ K
  · exact False.elim (no_smaller_of_no_exact href M hNK hc hs hseed)
  · omega

theorem twenty_three_of_no_dfa22
    (href : ∀ R : DFA 22, Closed R → Safe R → R.accepts ⟨[7], some 18⟩ → False)
    {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) : 23 ≤ N := by
  have h := bound_of_no_exact href M hc hs hseed
  omega

#print axioms run_pad
#print axioms accepts_pad
#print axioms closed_pad
#print axioms safe_pad
#print axioms added_state_step
#print axioms added_state_final
#print axioms exists_padding
#print axioms no_smaller_of_no_exact
#print axioms bound_of_no_exact
#print axioms twenty_three_of_no_dfa22
end Agent104.DFASafety.DFAStatePadding
