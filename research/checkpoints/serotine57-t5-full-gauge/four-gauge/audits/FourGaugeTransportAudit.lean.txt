import P196.X07FiveReturnFullGauge.FourGaugeTransport

set_option pp.all true
set_option pp.fullNames true

#check (@X07FiveReturnFullGauge.fourFamilySource_first_sum :
  ∀ (family : Bool) (m q : Nat),
    X07FiveReturnFullGauge.FourFamilySource family m q →
    Agent120.Neutral.step 10 ((10 ^ X07FourStep.originalWidth family m - 1) * q) =
      Agent120.Neutral.step 10 (X07FourStep.originalSource family m))
#print axioms X07FiveReturnFullGauge.fourFamilySource_first_sum

#check (@X07FiveReturnFullGauge.fourFamilySource_orbit_after_one :
  ∀ (family : Bool) (m q : Nat),
    X07FiveReturnFullGauge.FourFamilySource family m q →
    ∀ (t : Nat),
      Agent120.Neutral.orbit 10
        ((10 ^ X07FourStep.originalWidth family m - 1) * q) (t+1) =
      Agent120.Neutral.orbit 10 (X07FourStep.originalSource family m) (t+1))
#print axioms X07FiveReturnFullGauge.fourFamilySource_orbit_after_one

#check (@X07FiveReturnFullGauge.fourFamilySource_four_step_certificate :
  ∀ (family : Bool) (m q : Nat),
    X07FiveReturnFullGauge.FourFamilySource family m q →
    Agent120.Neutral.orbit 10
        ((10 ^ X07FourStep.originalWidth family m - 1) * q) 4 =
      (10 ^ (X07FourStep.originalWidth family m + 1) - 1) *
        X07FourStep.returnedQuotient family (X07FourStep.originalWidth family m) ∧
    (∀ t, t ≤ 4 → ¬ Agent120.Neutral.IsPal 10
      (Agent120.Neutral.orbit 10
        ((10 ^ X07FourStep.originalWidth family m - 1) * q) t)) ∧
    (∀ t, t ≤ 4 →
      (Agent120.Neutral.digits 10 (Agent120.Neutral.orbit 10
        ((10 ^ X07FourStep.originalWidth family m - 1) * q) t)).length =
        2 * X07FourStep.originalWidth family m + (t+1)/2) ∧
    X07GuardBridge.Guarded (X07FourStep.originalWidth family m + 1)
      (X07FourStep.returnedQuotient family (X07FourStep.originalWidth family m)))
#print axioms X07FiveReturnFullGauge.fourFamilySource_four_step_certificate

#check (@X07FiveReturnFullGauge.fourFamilySource_familyA_continuation :
  ∀ (m q : Nat),
    X07FiveReturnFullGauge.FourFamilySource false m q →
    (∀ t, t ≤ 8 → ¬ Agent120.Neutral.IsPal 10
      (Agent120.Neutral.orbit 10
        ((10 ^ X07FourStep.originalWidth false m - 1) * q) t)) ∧
    (∀ k Q, 10 + 10*m < k → 0 < Q →
      Agent120.Neutral.orbit 10
        ((10 ^ X07FourStep.originalWidth false m - 1) * q) 8 ≠
        (10 ^ k - 1) * Q))
#print axioms X07FiveReturnFullGauge.fourFamilySource_familyA_continuation
