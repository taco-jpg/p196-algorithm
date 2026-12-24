import P196.X07FiveReturnFullGauge.FourReturnIntake

set_option pp.all true
set_option pp.fullNames true

#check (@X07FiveReturnFullGauge.original_four_return_mod11 :
  ∀ (family : Bool) (m : Nat),
    X07FourStep.returnedQuotient family
      (X07FourStep.originalWidth family m) % 11 = (if family then 9 else 10))

#check (@X07FiveReturnFullGauge.original_four_return_scalar_no_even_family :
  ∀ (family : Bool) (m t k : Nat),
    k % 2 = 0 →
    ¬ X07FiveReturnFullGauge.FamilySource k
      (X07GuardBridge.quotientOrbit
        (X07FourStep.returnedQuotient family
          (X07FourStep.originalWidth family m)) t))

#check (@X07FiveReturnFullGauge.original_four_return_guarded_no_full_sources :
  ∀ (family : Bool) (m t : Nat),
    (∀ j : Nat, j ≤ t →
      X07GuardBridge.Guarded (X07FourStep.originalWidth family m + 1)
        (X07GuardBridge.quotientOrbit
          (X07FourStep.returnedQuotient family
            (X07FourStep.originalWidth family m)) j)) →
    (∀ (k Q : Nat), X07FiveReturnFullGauge.FamilySource k Q →
      Lychrel196.orbit
        ((10 ^ (X07FourStep.originalWidth family m + 1) - 1) *
          X07FourStep.returnedQuotient family
            (X07FourStep.originalWidth family m)) t ≠
        (10 ^ k - 1) * Q) ∧
    (∀ (target : Bool) (n Q : Nat),
      X07FiveReturnFullGauge.FourFamilySource target n Q →
      Lychrel196.orbit
        ((10 ^ (X07FourStep.originalWidth family m + 1) - 1) *
          X07FourStep.returnedQuotient family
            (X07FourStep.originalWidth family m)) t ≠
        (10 ^ X07FourStep.originalWidth target n - 1) * Q))

#check (@X07FiveReturnFullGauge.fourFamilySource_return_no_full_sources :
  ∀ (family : Bool) (m q : Nat),
    X07FiveReturnFullGauge.FourFamilySource family m q →
    (∀ (k Q : Nat), X07FiveReturnFullGauge.FamilySource k Q →
      Agent120.Neutral.orbit 10
        ((10 ^ X07FourStep.originalWidth family m - 1) * q) 4 ≠
        (10 ^ k - 1) * Q) ∧
    (∀ (target : Bool) (n Q : Nat),
      X07FiveReturnFullGauge.FourFamilySource target n Q →
      Agent120.Neutral.orbit 10
        ((10 ^ X07FourStep.originalWidth family m - 1) * q) 4 ≠
        (10 ^ X07FourStep.originalWidth target n - 1) * Q))

#print axioms X07FiveReturnFullGauge.original_four_return_mod11
#print axioms X07FiveReturnFullGauge.original_four_return_scalar_no_even_family
#print axioms X07FiveReturnFullGauge.original_four_return_guarded_no_full_sources
#print axioms X07FiveReturnFullGauge.fourFamilySource_return_no_full_sources
