import P196.Automata.Actual196.FoldedDFA.FinitePrefixCertificate.Core

/-! Generic finite certificate for a lower bound on total pair-reading DFA states.
The certificate gives forced positive full words, terminating full words,
and a common-suffix distinction for every pair of stored prefixes. -/
namespace Agent104.DFASafety.FinitePrefixCertificate
open Agent107.FoldedTransducer Agent107.FoldedDFA
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

structure NegativeWitness where
  initial : Word
  tail : List Word

structure Comparison (K W : Nat) where
  positiveIndex : Fin K
  negativeIndex : Fin K
  suffix : List Nat
  center : Option Nat
  witnessIndex : Fin W

structure Certificate (K W R : Nat) where
  «prefix» : Fin K → List Nat
  positiveSeed : Word
  positiveTail : List Word
  negative : Fin W → NegativeWitness
  row : Fin R → Comparison K W

def positiveWords {K W R : Nat} (C : Certificate K W R) : List Word :=
  C.positiveSeed :: C.positiveTail

def positiveCompletion {K W R : Nat} (C : Certificate K W R)
    (r : Comparison K W) : Word :=
  ⟨C.«prefix» r.positiveIndex ++ r.suffix, r.center⟩

def negativeCompletion {K W R : Nat} (C : Certificate K W R)
    (r : Comparison K W) : Word :=
  ⟨C.«prefix» r.negativeIndex ++ r.suffix, r.center⟩

/-- All hypotheses are finite and executable; no language-closure obligation
is hidden in this record. Closure and safety are premises of the soundness theorem. -/
def Checked {K W R : Nat} (C : Certificate K W R) : Prop :=
  C.positiveSeed = ⟨[7], some 18⟩ ∧
  checkForwardChain C.positiveSeed C.positiveTail = true ∧
  (∀ i : Fin W, checkBadChain (C.negative i).initial (C.negative i).tail = true) ∧
  (∀ i : Fin R,
    positiveCompletion C (C.row i) ∈ positiveWords C ∧
    negativeCompletion C (C.row i) = (C.negative (C.row i).witnessIndex).initial) ∧
  (∀ i j : Fin K, i ≠ j → ∃ r : Fin R,
    ((C.row r).positiveIndex = i ∧ (C.row r).negativeIndex = j) ∨
    ((C.row r).positiveIndex = j ∧ (C.row r).negativeIndex = i))

/-- Enumerate the finite witness type; Std already decides bounded list existence. -/
private instance decidableExistsFin (n : Nat) (P : Fin n → Prop)
    [DecidablePred P] : Decidable (∃ i, P i) :=
  decidable_of_iff (∃ i ∈ List.finRange n, P i)
    ⟨fun ⟨i, _, hi⟩ => ⟨i, hi⟩,
      fun ⟨i, hi⟩ => ⟨i, List.mem_ofFn.mpr ⟨i, rfl⟩, hi⟩⟩

instance {K W R : Nat} (C : Certificate K W R) : Decidable (Checked C) := by
  unfold Checked
  infer_instance

theorem checked_positive_words {K W R N : Nat} (C : Certificate K W R)
    (hcheck : Checked C) (M : DFA N) (hc : Closed M)
    (hseed : M.accepts ⟨[7], some 18⟩) :
    ∀ w ∈ positiveWords C, M.accepts w := by
  apply forwardChain_accepted M hc C.positiveSeed C.positiveTail hcheck.2.1
  rwa [hcheck.1]

theorem checked_row_distinguishes {K W R N : Nat} (C : Certificate K W R)
    (hcheck : Checked C) (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (i : Fin R) :
    M.run M.start (C.«prefix» (C.row i).positiveIndex) ≠
      M.run M.start (C.«prefix» (C.row i).negativeIndex) := by
  have hrow := hcheck.2.2.2.1 i
  have hp : M.accepts (positiveCompletion C (C.row i)) :=
    checked_positive_words C hcheck M hc hseed _ hrow.1
  have hn : ¬ M.accepts (negativeCompletion C (C.row i)) := by
    rw [hrow.2]
    exact badChain_rejected M hc hs _ _
      (hcheck.2.2.1 (C.row i).witnessIndex)
  exact common_suffix_distinguishes M _ _ _ _ hp hn

/-- A K-prefix distinction certificate forces at least K TOTAL DFA states.
Any rejecting sink is one of these states, not an extra uncounted state. -/
theorem checked_certificate_state_lower_bound {K W R N : Nat}
    (C : Certificate K W R) (hcheck : Checked C) (M : DFA N)
    (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩) :
    K ≤ N := by
  apply fin_injective_le K N (fun i => M.run M.start (C.«prefix» i))
  intro i j he
  by_cases hij : i = j
  · exact hij
  · obtain ⟨r, hr⟩ := hcheck.2.2.2.2 i j hij
    have hne := checked_row_distinguishes C hcheck M hc hs hseed r
    rcases hr with ⟨hp, hn⟩ | ⟨hp, hn⟩
    · rw [hp, hn] at hne
      exact False.elim (hne he)
    · rw [hp, hn] at hne
      exact False.elim (hne he.symm)

/-- Optional arithmetic provenance check, using the existing decimal step. -/
def checkArithmeticChain (n : Nat) : List Nat → Bool
  | [] => true
  | m :: ms => decide (Lychrel196.step n = m) && checkArithmeticChain m ms

/-- Every nonempty archive chain has checked reverse-and-add edges and
a genuinely palindromic last integer. It does not assert orbit membership. -/
def checkArithmeticTermination : List Nat → Bool
  | [] => false
  | [n] => decide (Lychrel196.reverse10 n = n)
  | n :: m :: ms =>
      decide (Lychrel196.step n = m) && checkArithmeticTermination (m :: ms)

#print axioms checked_positive_words
#print axioms checked_row_distinguishes
#print axioms checked_certificate_state_lower_bound
end Agent104.DFASafety.FinitePrefixCertificate

