import P196.FoldedDFAMonitor.NativeRefinements.PositiveTrieThirdProfileCandidate0001

/-! Exact focused385 persistent register with length modulo3. Pending codes
184 and347 remain distinct from the four absorbing completed colors.
All previous trie/fallback tables are retained. Root owns the separate
AdaptiveThirdPrefixRegister0001 structural proof. This source is UNCOMPILED. -/
namespace Agent104.DFASafety.NativeRefinements.LengthThreeFocusedPrefixCandidate0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def states : Nat := PositiveTrieThirdProfileCandidate0001.states * 385 * 3
def project (q : Nat) : Nat := (q / 3) / 385
def tag (q : Nat) : Nat := (q / 3) % 385
def clock (q : Nat) : Nat := q % 3
def advanceTag (t symbol : Nat) : Nat :=
  let a := symbol % 19
  if t = 0 then 1 + a
  else if t < 20 then 20 + (t - 1) * 19 + a
  else if t = 184 then if a = 5 ∨ a = 8 then 382 else 381
  else if t = 347 then if a = 10 then 384 else 383
  else t

def step (q symbol : Nat) : Nat :=
  3 * (385 * PositiveTrieThirdProfileCandidate0001.step (project q) symbol +
    advanceTag (tag q) symbol) + (clock q + 1) % 3

def run : Nat → List Nat → Nat
  | q, [] => q
  | q, symbol :: rest => run (step q symbol) rest

theorem exact_capacity : states = 36216546689400 := by decide +kernel
theorem single_slot_exact : states * 11 < 9007199254740992 := by decide +kernel

#print axioms exact_capacity
#print axioms single_slot_exact
end Agent104.DFASafety.NativeRefinements.LengthThreeFocusedPrefixCandidate0001
