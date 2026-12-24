import P196.X07FiveReturnFullGauge.ResidueTimeAncestry

set_option pp.all true
set_option pp.fullNames true

#check (@X07FiveReturnFullGauge.even_family_source_time_residue_cases :
  ∀ (u t k : Nat),
    0 < u → u % 9 = 2 → k % 2 = 0 →
    X07FiveReturnFullGauge.FamilySource k
      (X07GuardBridge.quotientOrbit u t) →
    (t = 0 ∧ u % 11 = 5) ∨
    (t = 1 ∧ u % 11 = 8) ∨
    (t = 2 ∧ u % 11 = 4) ∨
    (t = 3 ∧ u % 11 = 2) ∨
    (t = 4 ∧ u % 11 = 1))

#check (@X07FiveReturnFullGauge.residue_nine_ten_no_even_family_source :
  ∀ (u t k : Nat),
    0 < u → u % 9 = 2 → (u % 11 = 9 ∨ u % 11 = 10) →
    k % 2 = 0 →
    ¬ X07FiveReturnFullGauge.FamilySource k
      (X07GuardBridge.quotientOrbit u t))

#print axioms X07FiveReturnFullGauge.even_family_source_time_residue_cases
#print axioms X07FiveReturnFullGauge.residue_nine_ten_no_even_family_source
