import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOnePrefixTables

/-! Finite complete-prefix inverse table. Generated from the preserved exact
cell enumerator. Every finite coverage fact is a Lean decide goal; no native
execution or physical realization is asserted by source custody. -/
namespace UniformCapLeftTailDynamics.PhaseFourteenThirtySmallOneBackwardPrefixes
open PhaseFourteenThirtySmallOnePrefixInverse PhaseFourteenThirtySmallOnePrefixTables
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def phase30Input : DigitTrie := .node false [(6,.node false [(4,.node false [(5,.node false [(9,.node false [(9,.node false [(9,.node false [(9,.node false [(4,.node true [])])])])])])])])]

def phase30Config : PrefixConfig := {
  sourceInlet := 0
  residualInlet := 1
  sourceReverse := 1
  leadingPad := 5
  literalLeading := false
  seeds := [[10,6,5]]
  reflectedPorts := [0]
  prepend := [] }

def phase30Output : DigitTrie := .node false [(10,.node false [(6,.node false [(5,.node false [(4,.node false [(0,.node false [(14,.node false [(0,.node false [(1,.node true []),(6,.node true [])]),(4,.node false [(11,.node true []),(16,.node true [])])]),(18,.node false [(10,.node false [(1,.node true []),(5,.node true [])]),(14,.node false [(11,.node true []),(15,.node true [])])])]),(5,.node false [(4,.node false [(0,.node false [(11,.node true []),(16,.node true [])]),(5,.node false [(1,.node true []),(6,.node true [])])]),(8,.node false [(10,.node false [(11,.node true []),(15,.node true [])]),(15,.node false [(1,.node true []),(5,.node true [])])])])]),(8,.node false [(10,.node false [(13,.node false [(10,.node false [(1,.node true []),(5,.node true [])]),(14,.node false [(11,.node true []),(15,.node true [])])]),(18,.node false [(0,.node false [(1,.node true []),(6,.node true [])]),(4,.node false [(11,.node true []),(16,.node true [])])])]),(15,.node false [(3,.node false [(10,.node false [(11,.node true []),(15,.node true [])]),(15,.node false [(1,.node true []),(5,.node true [])])]),(8,.node false [(0,.node false [(11,.node true []),(16,.node true [])]),(5,.node false [(1,.node true []),(6,.node true [])])])])])])])])]

private def phase30Chunk0 : List (List Nat) := [[6,4,5,9,9,9,9,4]]

private theorem phase30_chunk0_checked :
    inverseCheck phase30Config phase30Chunk0 phase30Output=true := by
  decide

private theorem phase30_targets_split :
    trieWords 8 phase30Input=phase30Chunk0 := by
  decide

theorem phase30_prefix_check :
    inverseCheck phase30Config (trieWords 8 phase30Input) phase30Output=true := by
  exact Eq.mpr (congrArg (fun targets : List (List Nat) =>
    inverseCheck phase30Config targets phase30Output=true)
    phase30_targets_split) phase30_chunk0_checked

#print axioms UniformCapLeftTailDynamics.PhaseFourteenThirtySmallOneBackwardPrefixes.phase30_prefix_check
end UniformCapLeftTailDynamics.PhaseFourteenThirtySmallOneBackwardPrefixes
