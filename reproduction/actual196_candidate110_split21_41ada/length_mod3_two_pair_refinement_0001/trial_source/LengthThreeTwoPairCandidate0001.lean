import P196.FoldedDFAMonitor.NativeRefinements.TwoPairTrieCandidate0001

/-! Exact numeric composition with length modulo 3. All old transition
coordinates, the 26-prefix trie, and the width-two register are retained.
GenericLengthModuloMemory0001 supplies the separate generic proof source.
The complete numeric dependency chain remains UNCOMPILED. -/
namespace Agent104.DFASafety.NativeRefinements.LengthThreeTwoPairCandidate0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def states : Nat := TwoPairTrieCandidate0001.states * 3
def project (q : Nat) : Nat := q / 3
def clock (q : Nat) : Nat := q % 3
def step (q symbol : Nat) : Nat :=
  3 * TwoPairTrieCandidate0001.step (project q) symbol + (clock q + 1) % 3

def run : Nat → List Nat → Nat
  | q, [] => q
  | q, symbol :: rest => run (step q symbol) rest

theorem exact_capacity : states = 35840270879640 := by decide +kernel
theorem single_slot_exact : states * 11 < 9007199254740992 := by decide +kernel

#print axioms exact_capacity
#print axioms single_slot_exact
end Agent104.DFASafety.NativeRefinements.LengthThreeTwoPairCandidate0001
