import P196.FoldedDFAMonitor.NativeRefinements.UniformThirdProfileArithmeticData0001
import P196.FoldedDFAMonitor.NativeRefinements.CertifiedPositivePrefixIsolation0001

/-! Exact numeric counterpart of the 26-state positive-prefix trie constructor.
The fallback tables are unchanged. Both dependencies remain separately gated;
these definitions and certificates are UNCOMPILED source. -/
namespace Agent104.DFASafety.NativeRefinements.PositiveTrieThirdProfileCandidate0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def states : Nat := UniformThirdProfileArithmeticData0001.states + 26
def baseRuns : Array Nat := #[0, 252853364, 505712542, 221237968, 3343919974, 442481740, 4832141182, 158007176, 2651516575, 316084155, 3848660992, 600558730, 5552088161, 3253314310, 8044189693, 347699551, 4168712420, 6088403770, 63224975, 1137078096, 8201946926, 4826574313, 94840371, 1926317030, 11356482812, 17350197242]

def project (q : Nat) : Nat :=
  if q < 26 then baseRuns.getD q 0 else q - 26

def step (q symbol : Nat) : Nat :=
  if h : q < 26 then
    match CertifiedPositivePrefixIsolation0001.child ⟨q, h⟩ symbol with
    | some j => j.val
    | none => 26 + UniformThirdProfileArithmeticData0001.step (baseRuns.getD q 0) symbol
  else 26 + UniformThirdProfileArithmeticData0001.step (q - 26) symbol

def run : Nat → List Nat → Nat
  | q, [] => q
  | q, symbol :: rest => run (step q symbol) rest

theorem base_runs_checked :
    ∀ i : Fin 26, baseRuns.getD i.val 0 =
      UniformThirdProfileArithmeticData0001.run 0 (CertifiedPositivePrefixIsolation0001.prefixWord i) := by
  decide +kernel

theorem additive_state_count : states = 31356317480 := by
  decide +kernel

theorem first_alias_cut :
    run 0 [9, 3] = 10 ∧
    run 0 [2, 3, 7, 0] = 3848661018 ∧
    run 0 [9, 3] ≠ run 0 [2, 3, 7, 0] := by
  decide +kernel

#print axioms base_runs_checked
#print axioms additive_state_count
#print axioms first_alias_cut
end Agent104.DFASafety.NativeRefinements.PositiveTrieThirdProfileCandidate0001
