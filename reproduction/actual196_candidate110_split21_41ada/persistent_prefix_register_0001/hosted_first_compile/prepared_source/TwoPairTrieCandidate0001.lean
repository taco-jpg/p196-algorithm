import P196.FoldedDFAMonitor.NativeRefinements.PositiveTrieThirdProfileCandidate0001

/-! Exact numeric width-two prefix-register candidate. The generic register
semantics is supplied separately by PersistentPrefixRegister0001. The old
trie and fallback transition tables are unchanged; this source is UNCOMPILED. -/
namespace Agent104.DFASafety.NativeRefinements.TwoPairTrieCandidate0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def states : Nat := PositiveTrieThirdProfileCandidate0001.states * 381
def project (q : Nat) : Nat := q / 381
def tag (q : Nat) : Nat := q % 381
def advanceTag (t symbol : Nat) : Nat :=
  if t = 0 then 1 + symbol % 19
  else if t < 20 then 20 + (t - 1) * 19 + symbol % 19
  else t

def step (q symbol : Nat) : Nat :=
  381 * PositiveTrieThirdProfileCandidate0001.step (project q) symbol +
    advanceTag (tag q) symbol

def run : Nat → List Nat → Nat
  | q, [] => q
  | q, symbol :: rest => run (step q symbol) rest

theorem exact_capacity : states = 11946756959880 := by decide +kernel
theorem single_slot_exact : states * 11 < 9007199254740992 := by decide +kernel

#print axioms exact_capacity
#print axioms single_slot_exact
end Agent104.DFASafety.NativeRefinements.TwoPairTrieCandidate0001
