import P196.X07FiveReturnFullGauge.GuardedFactorization

set_option pp.all true
set_option pp.fullNames true

#check (@X07FiveReturnFullGauge.guarded_factorization_unique :
  ∀ (h k q Q : Nat),
    X07GuardBridge.Guarded h q → X07GuardBridge.Guarded k Q →
    (10 ^ h - 1) * q = (10 ^ k - 1) * Q →
    h = k ∧ q = Q)
#print axioms X07FiveReturnFullGauge.guarded_factorization_unique

#check (@X07FiveReturnFullGauge.common_exit_state_no_full_five_source :
  ∀ (h k Q : Nat), 3 ≤ h → X07FiveReturnFullGauge.FamilySource k Q →
    (10 ^ (h+1) - 1) * (88 * 10 ^ (h-1) + 22) ≠
      (10 ^ k - 1) * Q)
#print axioms X07FiveReturnFullGauge.common_exit_state_no_full_five_source

#check (@X07FiveReturnFullGauge.common_exit_state_no_four_family_source :
  ∀ (h : Nat) (family : Bool) (m Q : Nat), 3 ≤ h →
    X07FiveReturnFullGauge.FourFamilySource family m Q →
    (10 ^ (h+1) - 1) * (88 * 10 ^ (h-1) + 22) ≠
      (10 ^ X07FourStep.originalWidth family m - 1) * Q)
#print axioms X07FiveReturnFullGauge.common_exit_state_no_four_family_source
