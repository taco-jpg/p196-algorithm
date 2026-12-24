import P196.X07FiveReturnFullGauge.GuardBoundaryIntake

set_option pp.all true
set_option pp.fullNames true

#check (@X07FiveReturnFullGauge.small_factorization_unique :
  ∀ (h k F Q : Nat),
    0 < F → F < 9 * 10 ^ h → F % 9 = 2 →
    X07GuardBridge.Guarded k Q →
    (10 ^ h - 1) * F = (10 ^ k - 1) * Q →
    h = k ∧ F = Q)

#check (@X07FiveReturnFullGauge.t11_next_state_no_full_five_source :
  ∀ (h t k q : Nat),
    (∀ j, j ≤ t → X07GuardBridge.Guarded (2*h)
      (X07GuardBridge.quotientOrbit 17039 j)) →
    X07FiveReturnFullGauge.FamilySource k q →
    Lychrel196.orbit ((10^(2*h)-1)*17039) (t+1) ≠ (10^k-1)*q)

#check (@X07FiveReturnFullGauge.t11_next_state_no_four_family_source :
  ∀ (h t : Nat) (family : Bool) (m q : Nat),
    (∀ j, j ≤ t → X07GuardBridge.Guarded (2*h)
      (X07GuardBridge.quotientOrbit 17039 j)) →
    X07FiveReturnFullGauge.FourFamilySource family m q →
    Lychrel196.orbit ((10^(2*h)-1)*17039) (t+1) ≠
      (10^X07FourStep.originalWidth family m-1)*q)

#print axioms X07FiveReturnFullGauge.small_factorization_unique
#print axioms X07FiveReturnFullGauge.t11_next_state_no_full_five_source
#print axioms X07FiveReturnFullGauge.t11_next_state_no_four_family_source
