import P196.FoldedDFAMonitor.NativeRefinements.LengthThreeFocusedPrefixCandidate0001
import P196.FoldedDFAMonitor.NativeRefinements.RollingPairResidueMemory0001

/-! Exact new outer suffix register. The old focused385/length/trie/fallback
coordinates are preserved by projection. All old numeric dependencies and
their missing typed-DFA correspondence retain their prior status. -/
namespace Agent104.DFASafety.NativeRefinements.RollingPairFocusedCandidate0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def states : Nat := LengthThreeFocusedPrefixCandidate0001.states * 16
def project (q : Nat) : Nat := q / 16
def tag (q : Nat) : Nat := q % 16

def step (q symbol : Nat) : Nat :=
  16 * LengthThreeFocusedPrefixCandidate0001.step (project q) symbol +
    RollingPairResidueMemory0001.advanceTag (tag q) symbol

def run : Nat → List Nat → Nat
  | q, [] => q
  | q, symbol :: rest => run (step q symbol) rest

theorem project_step (q symbol : Nat) :
    project (step q symbol) =
      LengthThreeFocusedPrefixCandidate0001.step (project q) symbol := by
  have h := RollingPairResidueMemory0001.advanceTag_lt (tag q) symbol
  unfold project step
  omega

theorem run_erasure (q : Nat) (xs : List Nat) :
    project (run q xs) =
      LengthThreeFocusedPrefixCandidate0001.run (project q) xs := by
  induction xs generalizing q with
  | nil => rfl
  | cons symbol xs ih =>
      simpa only [run, LengthThreeFocusedPrefixCandidate0001.run, project_step]
        using ih (step q symbol)

theorem exact_capacity : states = 579464747030400 := by decide +kernel
theorem single_slot_exact : states * 11 < 9007199254740992 := by decide +kernel

#print axioms run_erasure
#print axioms exact_capacity
#print axioms single_slot_exact
end Agent104.DFASafety.NativeRefinements.RollingPairFocusedCandidate0001
