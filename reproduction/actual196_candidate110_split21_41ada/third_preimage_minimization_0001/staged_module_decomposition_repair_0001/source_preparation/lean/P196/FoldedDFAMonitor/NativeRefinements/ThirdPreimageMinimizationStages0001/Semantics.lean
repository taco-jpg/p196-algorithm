import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.OriginalTransitions
import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.OriginalTerminalMasks
import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.StateMap
import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.QuotientTransitions
import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.QuotientTerminalMasks

/-! Staged source decomposition of the exact saved Third certificate.
This module is uncompiled. It asserts no runtime or memory improvement. -/

namespace Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def mapState (s : Nat) : Nat := stateMap.getD s 0
def originalStep (s : Nat) (a : Fin 19) : Nat :=
  (originalTransitions.getD s #[]).getD a.val 0
def quotientStep (s : Nat) (a : Fin 19) : Nat :=
  (quotientTransitions.getD s #[]).getD a.val 0
def originalOutput (s : Nat) : Nat := originalTerminalMasks.getD s 0
def quotientOutput (s : Nat) : Nat := quotientTerminalMasks.getD s 0

def originalRun : Nat → List (Fin 19) → Nat
  | s, [] => s
  | s, a :: rest => originalRun (originalStep s a) rest

def quotientRun : Nat → List (Fin 19) → Nat
  | s, [] => s
  | s, a :: rest => quotientRun (quotientStep s a) rest


#print axioms Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001.originalRun
#print axioms Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001.quotientRun

end Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
