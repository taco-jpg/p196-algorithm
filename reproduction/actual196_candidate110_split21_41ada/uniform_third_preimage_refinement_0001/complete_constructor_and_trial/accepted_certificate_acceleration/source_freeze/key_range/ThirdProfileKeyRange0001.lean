import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core

namespace Agent104.DFASafety.NativeRefinements.ThirdProfileKeyRange0001
set_option Elab.async false
def stateCapacity : Nat := 31356317454
def maxSafeInteger : Nat := 9007199254740991

theorem individual_codes_fit :
    stateCapacity - 1 ≤ maxSafeInteger ∧
    stateCapacity * 11 - 1 ≤ maxSafeInteger := by
  decide +kernel

theorem numeric_pair_capacity_exceeds :
    maxSafeInteger < stateCapacity * stateCapacity - 1 := by
  decide +kernel

#print axioms individual_codes_fit
#print axioms numeric_pair_capacity_exceeds
end Agent104.DFASafety.NativeRefinements.ThirdProfileKeyRange0001
