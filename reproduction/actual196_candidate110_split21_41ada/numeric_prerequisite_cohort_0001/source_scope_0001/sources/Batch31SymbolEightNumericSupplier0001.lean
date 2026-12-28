import P196.FoldedDFAMonitor.NativeRefinements.NineAliasTupleDFACorrespondence0001
import P196.FoldedDFAMonitor.NativeRefinements.LengthFive398Refinement0001
import P196.FoldedDFAMonitor.NativeRefinements.Batch31SymbolEightParityDFA0001

/-!
Exact length-five specialization of the existing numeric398-to-DFA source.
The numeric398 range/table bridge and the parity imports are dependencies,
not new finite certificates here. This module remains UNCOMPILED.

The supplied final-slot map is indexed by the whole length-five state.
No state coordinate is erased when reading that map. Copying these finals
into the parity product preserves that supplied language; it does not
construct a new labeling, Closed/Safe proof, seed link, or P196 invariant.
The JavaScript supplier is separately source-bound on labels 0 through 18.
No JavaScript semantic equivalence is asserted by these Lean declarations.
-/
namespace Agent104.DFASafety.NativeRefinements.Batch31SymbolEightNumericSupplier0001

open Agent107.FoldedTransducer Agent107.FoldedDFA
open GenericLengthModuloMemory0001 (projectState)
open NineAliasTupleDFACorrespondence0001 (typedDFA finalAt)
open Batch31SymbolEightParityDFA0001 (withSymbolEight)
open Batch31SymbolEightParityPacking0001 (packedStep packedRun)

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def baseStates : Nat := NineAliasTupleCandidate0001.states * 5

/-- Total Nat expression for the exact outer length-five transition. -/
def delta5 (q symbol : Nat) : Nat :=
  5 * NineAliasTupleCandidate0001.step (q / 5) symbol + (q % 5 + 1) % 5

theorem base_capacity : baseStates = 5990310891379200 := by
  unfold baseStates
  rw [NineAliasTupleCandidate0001.exact_capacity]
  exact LengthFive398Refinement0001.capacity_exact_and_Number_safe.1

/-- Reuses the existing numeric398 range theorem; no new table evaluation. -/
theorem delta5_bound (q symbol : Nat) : delta5 q symbol < baseStates := by
  have hb := NineAliasTupleDFACorrespondence0001.numeric_step_bound (q / 5) symbol
  have hr : (q % 5 + 1) % 5 < 5 := Nat.mod_lt _ (by decide)
  unfold delta5 baseStates
  omega

private theorem five_pos : 0 < 5 := by decide

/-- The length-five step is retained, with labels on its full state. -/
def baseDFA (finalSlots : Nat → Nat → Bool) : DFA baseStates :=
  { LengthFive398Refinement0001.withExtraLengthFive (typedDFA finalSlots) with
    final := fun q center => finalAt finalSlots q.val center }

/-- A concrete supplier for the canonical parity adapter's hdelta premise. -/
theorem delta5_step_value (finalSlots : Nat → Nat → Bool)
    (q : Fin baseStates) (symbol : Nat) :
    delta5 q.val symbol = ((baseDFA finalSlots).step q symbol).val := by
  have hs := NineAliasTupleDFACorrespondence0001.step_value finalSlots
    (projectState five_pos q) symbol
  change ((typedDFA finalSlots).step (projectState five_pos q) symbol).val =
    NineAliasTupleCandidate0001.step (q.val / 5) symbol at hs
  change 5 * NineAliasTupleCandidate0001.step (q.val / 5) symbol +
      (q.val % 5 + 1) % 5 =
    ((typedDFA finalSlots).step (projectState five_pos q) symbol).val * 5 +
      (q.val % 5 + 1) % 5
  rw [hs]
  exact congrArg (fun n : Nat => n + (q.val % 5 + 1) % 5)
    (Nat.mul_comm 5 (NineAliasTupleCandidate0001.step (q.val / 5) symbol))

def run5 : Nat → List Nat → Nat
  | q, [] => q
  | q, symbol :: rest => run5 (delta5 q symbol) rest

theorem base_run_value (finalSlots : Nat → Nat → Bool)
    (q : Fin baseStates) (xs : List Nat) :
    ((baseDFA finalSlots).run q xs).val = run5 q.val xs := by
  induction xs generalizing q with
  | nil => rfl
  | cons symbol rest ih =>
      change ((baseDFA finalSlots).run
        ((baseDFA finalSlots).step q symbol) rest).val =
          run5 (delta5 q.val symbol) rest
      exact (ih ((baseDFA finalSlots).step q symbol)).trans
        (congrArg (fun z : Nat => run5 z rest)
          (delta5_step_value finalSlots q symbol).symm)

theorem base_acceptance_iff (finalSlots : Nat → Nat → Bool) (w : Word) :
    (baseDFA finalSlots).accepts w ↔
      finalAt finalSlots (run5 0 w.pairs) w.center = true := by
  change finalAt finalSlots
    ((baseDFA finalSlots).run (baseDFA finalSlots).start w.pairs).val w.center = true ↔
      finalAt finalSlots (run5 0 w.pairs) w.center = true
  rw [base_run_value]

/-- No free transition-agreement premise remains in this specialization. -/
theorem symbol8_step_value (finalSlots : Nat → Nat → Bool)
    (s : Fin (baseStates * 2)) (symbol : Nat) :
    ((withSymbolEight (baseDFA finalSlots)).step s symbol).val =
      packedStep delta5 s.val symbol :=
  Batch31SymbolEightParityDFA0001.packed_step_correspondence
    (baseDFA finalSlots) delta5 (delta5_step_value finalSlots) s symbol

theorem symbol8_run_value (finalSlots : Nat → Nat → Bool)
    (s : Fin (baseStates * 2)) (xs : List Nat) :
    ((withSymbolEight (baseDFA finalSlots)).run s xs).val =
      packedRun delta5 s.val xs :=
  Batch31SymbolEightParityDFA0001.packed_run_correspondence
    (baseDFA finalSlots) delta5 (delta5_step_value finalSlots) s xs

/-- This copied-label product retains the supplied full-state language only. -/
theorem symbol8_acceptance_iff (finalSlots : Nat → Nat → Bool) (w : Word) :
    (withSymbolEight (baseDFA finalSlots)).accepts w ↔
      finalAt finalSlots (run5 0 w.pairs) w.center = true :=
  (Batch31SymbolEightParityDFA0001.acceptance_iff (baseDFA finalSlots) w).trans
    (base_acceptance_iff finalSlots w)

/- The already-written indexed terminal theorem is instantiated directly by
   Batch31SymbolEightParityDFA0001.indexed_terminal_update
     (baseDFA finalSlots) delta5 (delta5_step_value finalSlots).
   It retains independent input/output starts, output extra.toList exactly
   once, and the original optional centers. No physical certificate is copied. -/

#print axioms base_capacity
#print axioms delta5_bound
#print axioms delta5_step_value
#print axioms base_run_value
#print axioms base_acceptance_iff
#print axioms symbol8_step_value
#print axioms symbol8_run_value
#print axioms symbol8_acceptance_iff

end Agent104.DFASafety.NativeRefinements.Batch31SymbolEightNumericSupplier0001
