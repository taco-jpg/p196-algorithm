import P196.FoldedDFAMonitor.NativeRefinements.TwoPairTrieCandidate0001

/-! The exact two-9 cycle found in saved product nodes 3514, 3552, and 3588.
No physical transition is reproved. This is a property of the rejected
numeric candidate only, and the entire dependency chain remains UNCOMPILED. -/
namespace Agent104.DFASafety.NativeRefinements.TwoPairNineCycle0001
open TwoPairTrieCandidate0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem saved_cycle :
    step 1742767213127 9 = 3329253643145 ∧
    step 3329253643145 9 = 1742767213127 := by
  decide +kernel

def nineBlocks : Nat → List Nat
  | 0 => []
  | k + 1 => 9 :: 9 :: nineBlocks k

theorem all_blocks_preserve_every_suffix (k : Nat) (suffix : List Nat) :
    run 1742767213127 (nineBlocks k ++ suffix) =
      run 1742767213127 suffix := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simpa only [nineBlocks, List.cons_append, run, saved_cycle.1, saved_cycle.2] using ih

#print axioms saved_cycle
#print axioms all_blocks_preserve_every_suffix
end Agent104.DFASafety.NativeRefinements.TwoPairNineCycle0001
