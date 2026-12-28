import P196.FoldedDFAMonitor.NativeRefinements.Batch31SymbolEightNumericSupplier0001

/-!
Parity-sensitive final labels on the exact length-five/parity graph.
The transition and run are reused unchanged. Labels are arbitrary functions
of the FULL refined finite state and the original optional center.

This source supplies no labels, Closed/Safe proof, positive or negative
certificate, seed link, universal forbidden-mask lift, or P196 conclusion.
The copied-label language equivalence is deliberately not applied to the
new labels. Source and prerequisite object closure remain UNCOMPILED.
-/
namespace Agent104.DFASafety.NativeRefinements.Batch31SymbolEightNumericLabels0001

open Agent107.FoldedTransducer Agent107.FoldedDFA
open Batch31SymbolEightNumericSupplier0001 (baseStates delta5 baseDFA)
open Batch31SymbolEightParityDFA0001 (withSymbolEight)
open Batch31SymbolEightParityPacking0001 (packedStep packedRun)

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The reference graph; its placeholder finals play no role in its run. -/
def transitionDFA : DFA (baseStates * 2) :=
  withSymbolEight (baseDFA (fun _ _ => false))

def withRefinedFinals
    (labels : Fin (baseStates * 2) → Option Nat → Bool) :
    DFA (baseStates * 2) :=
  { transitionDFA with final := labels }

/-- Exact Nat-run result as a finite state, with the existing run bound. -/
def numericRun (q : Fin (baseStates * 2)) (xs : List Nat) :
    Fin (baseStates * 2) :=
  ⟨packedRun delta5 q.val xs, by
    have h := Batch31SymbolEightNumericSupplier0001.symbol8_run_value
      (fun _ _ => false) q xs
    change (transitionDFA.run q xs).val = packedRun delta5 q.val xs at h
    rw [← h]
    exact (transitionDFA.run q xs).isLt⟩

theorem step_value
    (labels : Fin (baseStates * 2) → Option Nat → Bool)
    (q : Fin (baseStates * 2)) (symbol : Nat) :
    ((withRefinedFinals labels).step q symbol).val =
      packedStep delta5 q.val symbol :=
  Batch31SymbolEightNumericSupplier0001.symbol8_step_value
    (fun _ _ => false) q symbol

theorem run_value
    (labels : Fin (baseStates * 2) → Option Nat → Bool)
    (q : Fin (baseStates * 2)) (xs : List Nat) :
    ((withRefinedFinals labels).run q xs).val =
      packedRun delta5 q.val xs :=
  Batch31SymbolEightNumericSupplier0001.symbol8_run_value
    (fun _ _ => false) q xs

theorem run_eq_numeric
    (labels : Fin (baseStates * 2) → Option Nat → Bool)
    (q : Fin (baseStates * 2)) (xs : List Nat) :
    (withRefinedFinals labels).run q xs = numericRun q xs := by
  apply Fin.ext
  exact run_value labels q xs

/-- A concrete example binds one actual parity slot and its unchanged center. -/
def wordSlot (w : Word) : Fin (baseStates * 2) × Option Nat :=
  (numericRun transitionDFA.start w.pairs, w.center)

theorem acceptance_iff
    (labels : Fin (baseStates * 2) → Option Nat → Bool) (w : Word) :
    (withRefinedFinals labels).accepts w ↔
      labels (wordSlot w).1 (wordSlot w).2 = true := by
  change labels ((withRefinedFinals labels).run transitionDFA.start w.pairs)
      w.center = true ↔
    labels (numericRun transitionDFA.start w.pairs) w.center = true
  rw [run_eq_numeric]

theorem word_slot_parity (w : Word) :
    (wordSlot w).1.val % 2 =
      Batch31SymbolEightParity0001.count8 w.pairs % 2 := by
  have h := (Batch31SymbolEightParityPacking0001.terminal_pair_parities
    delta5 0 0 w.pairs [] none).1
  change packedRun delta5 0 w.pairs % 2 =
    Batch31SymbolEightParity0001.count8 w.pairs % 2
  simpa only [Nat.zero_mod, Nat.zero_add] using h

/- A rejected literal word constrains labels only at wordSlot of that word.
   No statement here transfers that rejection to the opposite parity state.
   Any lift of a universal forbidden mask needs its own universal specification. -/

#print axioms step_value
#print axioms run_value
#print axioms run_eq_numeric
#print axioms acceptance_iff
#print axioms word_slot_parity

end Agent104.DFASafety.NativeRefinements.Batch31SymbolEightNumericLabels0001
