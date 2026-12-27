import P196.FoldedDFAMonitor.TwentyStateLowerBound.Data
import P196.FoldedDFAMonitor.NativeRefinements.UniformThirdProfileArithmeticData0001

/-! Exact coordinate expressions for the retained, previously checked certificate.
The accepted physical checks are used as suppliers, not re-evaluated here.
This file asserts no new closed or safe monitor. -/
namespace Agent104.DFASafety.NativeRefinements.ThirdProfileRetainedCertificate0001
open Agent107.FoldedTransducer
set_option Elab.async false
def terminalSlot : Option Nat → Nat
  | none => 0
  | some c => c / 2 + 1
def wordSlot (w : Word) : Nat :=
  match w with
  | ⟨xs, c⟩ => UniformThirdProfileArithmeticData0001.run 0 xs * 11 + terminalSlot c
def positiveSlots : List Nat :=
  (TwentyStateLowerBound.positiveSeed :: TwentyStateLowerBound.positiveTail).map wordSlot
def negativeSlots : List Nat :=
  (List.finRange 183).map fun i => wordSlot (TwentyStateLowerBound.negativeWitness i).initial
end Agent104.DFASafety.NativeRefinements.ThirdProfileRetainedCertificate0001
