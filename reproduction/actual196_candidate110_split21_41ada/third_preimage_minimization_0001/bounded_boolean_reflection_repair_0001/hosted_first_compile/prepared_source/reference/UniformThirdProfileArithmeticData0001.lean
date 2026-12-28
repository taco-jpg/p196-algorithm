import P196.FoldedDFAMonitor.NativeRefinements.UniformProfileArithmeticData0001
import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimization0001

/-! One uniform depth-three refinement of the exact saved arithmetic/profile
candidate. The old quotient is retained as a coordinate; no physical row is
reproved. Both imported literal modules remain UNCOMPILED. -/
namespace Agent104.DFASafety.NativeRefinements.UniformThirdProfileArithmeticData0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def states : Nat := UniformProfileArithmeticData0001.states *
  ThirdPreimageMinimization0001.quotientStates

def oldOf (q : Nat) : Nat := q / ThirdPreimageMinimization0001.quotientStates
def thirdOf (q : Nat) : Nat := q % ThirdPreimageMinimization0001.quotientStates

def step (q symbol : Nat) : Nat :=
  UniformProfileArithmeticData0001.step (oldOf q) symbol *
    ThirdPreimageMinimization0001.quotientStates +
  (ThirdPreimageMinimization0001.quotientTransitions.getD (thirdOf q) #[]).getD symbol 0

def run : Nat → List Nat → Nat
  | q, [] => q
  | q, symbol :: rest => run (step q symbol) rest

/-- Exact new partition distinction for the last rejected quotient.
No seed reachability, physical-edge or closed-monitor conclusion is asserted. -/
theorem latest_alias_cut :
    run 0 [10, 6, 14] ≠ run 0 [2, 17, 11] := by
  decide +kernel

#print axioms latest_alias_cut
end Agent104.DFASafety.NativeRefinements.UniformThirdProfileArithmeticData0001
