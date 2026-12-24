import P196.X07FiveReturnFullGauge.GuardedT11Intake

set_option pp.all true
set_option pp.fullNames true

#check (@X07FiveReturnFullGauge.t11_guarded_orbit_no_full_five_source_any_exponent :
  ∀ (h t k q : Nat),
    (∀ j, j ≤ t → X07GuardBridge.Guarded (2*h)
      (X07GuardBridge.quotientOrbit 17039 j)) →
    X07FiveReturnFullGauge.FamilySource k q →
    Lychrel196.orbit ((10^(2*h)-1)*17039) t ≠ (10^k-1)*q)
#print axioms X07FiveReturnFullGauge.t11_guarded_orbit_no_full_five_source_any_exponent

#check (@X07FiveReturnFullGauge.t11_guarded_orbit_no_four_family_source :
  ∀ (h t : Nat) (family : Bool) (m q : Nat),
    (∀ j, j ≤ t → X07GuardBridge.Guarded (2*h)
      (X07GuardBridge.quotientOrbit 17039 j)) →
    X07FiveReturnFullGauge.FourFamilySource family m q →
    Lychrel196.orbit ((10^(2*h)-1)*17039) t ≠
      (10^X07FourStep.originalWidth family m-1)*q)
#print axioms X07FiveReturnFullGauge.t11_guarded_orbit_no_four_family_source
