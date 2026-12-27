import P196.FoldedDFAMonitor.NativeRefinements.PositiveTrieThirdProfileCandidate0001

/-! Exact numeric composition of the current trie candidate with a persistent
first-pair register. Only original alphabet symbols 0..18 are used by the
finite graph computation; modulo 19 totalizes the independent Lean definition.
This source and its imported numeric candidate remain UNCOMPILED. -/
namespace Agent104.DFASafety.NativeRefinements.LeadingPairTrieCandidate0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def states : Nat := PositiveTrieThirdProfileCandidate0001.states * 19 + 1
def project (q : Nat) : Nat := if q = 0 then 0 else (q - 1) / 19
def tag (q : Nat) : Nat := (q - 1) % 19

def step (q symbol : Nat) : Nat :=
  1 + 19 * PositiveTrieThirdProfileCandidate0001.step (project q) symbol +
    (if q = 0 then symbol % 19 else tag q)

def run : Nat → List Nat → Nat
  | q, [] => q
  | q, symbol :: rest => run (step q symbol) rest

theorem exact_capacity : states = 595770032121 := by decide +kernel
theorem single_slot_exact : states * 11 < 9007199254740992 := by decide +kernel

#print axioms exact_capacity
#print axioms single_slot_exact
end Agent104.DFASafety.NativeRefinements.LeadingPairTrieCandidate0001
