import P196.Automata.Actual196.FoldedDFA.FinitePrefixCertificate.Core

/-! State renaming for the original folded DFA. The original start state is
always zero, so a language-preserving renaming must preserve that state.
No transition alphabet, center convention, or physical update is changed. -/
namespace Agent104.DFASafety.DFARelabeling
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def relabel {N : Nat} (M : DFA N)
    (forward backward : Fin N → Fin N) : DFA N where
  positive := M.positive
  step := fun s q => forward (M.step (backward s) q)
  final := fun s c => M.final (backward s) c

theorem run_relabel {N : Nat} (M : DFA N)
    (forward backward : Fin N → Fin N)
    (hinv : ∀ s, backward (forward s) = s)
    (s : Fin N) (xs : List Nat) :
    (relabel M forward backward).run (forward s) xs =
      forward (M.run s xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons q xs ih =>
      change (relabel M forward backward).run
        (forward (M.step (backward (forward s)) q)) xs =
          forward (M.run (M.step s q) xs)
      rw [hinv s]
      exact ih (M.step s q)

theorem accepts_relabel {N : Nat} (M : DFA N)
    (forward backward : Fin N → Fin N)
    (hinv : ∀ s, backward (forward s) = s)
    (hstart : forward M.start = M.start) (w : Word) :
    (relabel M forward backward).accepts w ↔ M.accepts w := by
  have hr := run_relabel M forward backward hinv M.start w.pairs
  rw [hstart] at hr
  change M.final (backward ((relabel M forward backward).run M.start w.pairs))
    w.center = true ↔ M.final (M.run M.start w.pairs) w.center = true
  rw [hr, hinv]

theorem closed_relabel {N : Nat} (M : DFA N)
    (forward backward : Fin N → Fin N)
    (hinv : ∀ s, backward (forward s) = s)
    (hstart : forward M.start = M.start) (hc : Closed M) :
    Closed (relabel M forward backward) := by
  intro L q had ha
  apply (accepts_relabel M forward backward hinv hstart _).2
  exact hc L q had ((accepts_relabel M forward backward hinv hstart _).1 ha)

theorem safe_relabel {N : Nat} (M : DFA N)
    (forward backward : Fin N → Fin N)
    (hinv : ∀ s, backward (forward s) = s)
    (hstart : forward M.start = M.start) (hs : Safe M) :
    Safe (relabel M forward backward) := by
  intro L q had ha
  exact hs L q had ((accepts_relabel M forward backward hinv hstart _).1 ha)

#print axioms run_relabel
#print axioms accepts_relabel
#print axioms closed_relabel
#print axioms safe_relabel
end Agent104.DFASafety.DFARelabeling
