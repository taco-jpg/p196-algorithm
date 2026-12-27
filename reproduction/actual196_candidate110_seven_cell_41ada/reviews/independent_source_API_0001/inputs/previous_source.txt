import P196.FoldedDFAMonitor.NativeRefinements.Candidate110Closure

/-!
A concrete 21-state refinement of the exact saved Candidate110 transition table.
State 20 is new. Seven non-seed incoming edges to old state 13 may be
independently redirected to it. Its entire row and all final bits are arbitrary.

The obstruction below does not use the previously published [6,14] witness.
It uses a new fixed return-to-start path and one exact full-word successor.
The conclusion excludes this specified refinement family, not every 21-state
DFA and not P196. This source has not yet been compiled.
-/
namespace Agent104.DFASafety.NativeRefinements.Candidate110Split21Obstruction

open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

/-- Inherited states retain their saved row. The added row is unconstrained. -/
def inheritedStep (extraRow : Nat → Fin 21) (a : Fin 21) (q : Nat) : Fin 21 :=
  if h : a.val < 20 then
    let oldNext := Candidate110Model.model.step ⟨a.val, h⟩ q
    ⟨oldNext.val, Nat.lt_trans oldNext.isLt (by decide)⟩
  else extraRow q

/-- The seed edge (0,7) remains directed to 13. These are all other
incoming edges to old state 13 in the saved table. -/
def splitStep (flags : Fin 7 → Bool) (extraRow : Nat → Fin 21)
    (a : Fin 21) (q : Nat) : Fin 21 :=
  match a.val, q with
  | 5, 1 => if flags 0 then 20 else 13
  | 8, 3 => if flags 1 then 20 else 13
  | 8, 6 => if flags 2 then 20 else 13
  | 12, 14 => if flags 3 then 20 else 13
  | 14, 1 => if flags 4 then 20 else 13
  | 14, 6 => if flags 5 then 20 else 13
  | 16, 7 => if flags 6 then 20 else 13
  | _, _ => inheritedStep extraRow a q

def family (flags : Fin 7 → Bool) (extraRow : Nat → Fin 21)
    (finalBits : Fin 21 → Option Nat → Bool) : DFA 21 where
  positive := by decide
  step := splitStep flags extraRow
  final := finalBits

def seed : Word := ⟨[7], some 18⟩
def obstructionInput : Word := ⟨[10, 3, 7], some 18⟩
def obstructionOutput : Word := ⟨[1, 4, 10, 16], none⟩
def forbiddenWord : Word := ⟨[1, 1], none⟩

/-- Only the new literal words are reduced. The old obstruction is not replayed. -/
theorem word_checks :
    Ready obstructionInput ∧
    stepWord obstructionInput = obstructionOutput ∧
    Ready forbiddenWord ∧ FiniteBad forbiddenWord := by
  decide +kernel

/-- No assignment of the seven routing flags, the added state's row, or
the final bits can make this refinement closed, safe and seed-accepting.
The concrete paths avoid every configurable transition. -/
theorem no_split_family_invariant (flags : Fin 7 → Bool)
    (extraRow : Nat → Fin 21) (finalBits : Fin 21 → Option Nat → Bool) :
    ¬ (Agent104.DFASafety.FinitePrefixCertificate.Closed
          (family flags extraRow finalBits) ∧
       Agent104.DFASafety.FinitePrefixCertificate.Safe
          (family flags extraRow finalBits) ∧
       (family flags extraRow finalBits).accepts seed) := by
  rintro ⟨hc, hs, hseed⟩
  have hinput : (family flags extraRow finalBits).accepts obstructionInput := by
    change finalBits (13 : Fin 21) (some 18) = true
    change finalBits (13 : Fin 21) (some 18) = true at hseed
    exact hseed
  have hout := ready_step_accepted (family flags extraRow finalBits)
    hc word_checks.1 hinput
  rw [word_checks.2.1] at hout
  have hbad : (family flags extraRow finalBits).accepts forbiddenWord := by
    change finalBits (4 : Fin 21) none = true
    change finalBits (4 : Fin 21) none = true at hout
    exact hout
  exact ready_bad_rejected (family flags extraRow finalBits) hs
    word_checks.2.2.1 word_checks.2.2.2 hbad

/-- The first concrete attempted repair redirects only (12,14). -/
def firstFlags (i : Fin 7) : Bool := decide (i.val = 3)

def copiedRow (q : Nat) : Fin 21 :=
  let oldNext := Candidate110Model.model.step (13 : Fin 20) q
  ⟨oldNext.val, Nat.lt_trans oldNext.isLt (by decide)⟩

def retainedFinals (a : Fin 21) (c : Option Nat) : Bool :=
  if h : a.val < 20 then Candidate110Model.model.final ⟨a.val, h⟩ c
  else false

def firstCandidate : DFA 21 := family firstFlags copiedRow retainedFinals

theorem first_candidate_accepts_seed : firstCandidate.accepts seed := by
  unfold DFA.accepts
  decide +kernel

theorem first_candidate_not_closed_and_safe :
    ¬ (Agent104.DFASafety.FinitePrefixCertificate.Closed firstCandidate ∧
       Agent104.DFASafety.FinitePrefixCertificate.Safe firstCandidate) := by
  rintro ⟨hc, hs⟩
  exact no_split_family_invariant firstFlags copiedRow retainedFinals
    ⟨hc, hs, first_candidate_accepts_seed⟩

#print axioms word_checks
#print axioms no_split_family_invariant
#print axioms first_candidate_accepts_seed
#print axioms first_candidate_not_closed_and_safe

end Agent104.DFASafety.NativeRefinements.Candidate110Split21Obstruction
