import P196.X07FiveReturnFullGauge.IncomingFourWidth

set_option pp.all true
set_option pp.fullNames true

#check (@X07FiveReturnFullGauge.complement_interval_of_positive_signed_head :
  ∀ (A : List Nat) (z : Int),
    (∀ a ∈ A, a < 10) → 0 < z →
    (PaperX07PalindromicSources.signedDifferences A).head? = some z →
    0 < A.length ∧
      10 ^ (A.length - 1) < 10 ^ A.length - Agent120.Neutral.val 10 A ∧
      10 ^ A.length - Agent120.Neutral.val 10 A < 10 ^ A.length)
#print axioms X07FiveReturnFullGauge.complement_interval_of_positive_signed_head

#check (@X07FiveReturnFullGauge.complement_length_of_positive_signed_head :
  ∀ (A : List Nat) (z : Int),
    (∀ a ∈ A, a < 10) → 0 < z →
    (PaperX07PalindromicSources.signedDifferences A).head? = some z →
    DecimalQuantitativeMass.decimalLength
      (10 ^ A.length - Agent120.Neutral.val 10 A) = A.length)
#print axioms X07FiveReturnFullGauge.complement_length_of_positive_signed_head

#check (@X07FiveReturnFullGauge.fourFamilySource_quotient_length :
  ∀ (family : Bool) (m q : Nat),
    X07FiveReturnFullGauge.FourFamilySource family m q →
    DecimalQuantitativeMass.decimalLength q =
      X07FourStep.originalWidth family m)
#print axioms X07FiveReturnFullGauge.fourFamilySource_quotient_length

#check (@X07FiveReturnFullGauge.common_exit_quotient_length :
  ∀ h : Nat, 3 ≤ h →
    DecimalQuantitativeMass.decimalLength (88 * 10 ^ (h-1) + 22) = h+1)
#print axioms X07FiveReturnFullGauge.common_exit_quotient_length

#check (@X07FiveReturnFullGauge.common_exit_no_four_family_source :
  ∀ (h : Nat) (family : Bool) (m : Nat), 3 ≤ h →
    ¬ X07FiveReturnFullGauge.FourFamilySource family m
      (88 * 10 ^ (h-1) + 22))
#print axioms X07FiveReturnFullGauge.common_exit_no_four_family_source

#check (@X07FiveReturnFullGauge.common_exit_no_full_five_source_any_width :
  ∀ (h k : Nat), 3 ≤ h →
    ¬ X07FiveReturnFullGauge.FamilySource k (88 * 10 ^ (h-1) + 22))
#print axioms X07FiveReturnFullGauge.common_exit_no_full_five_source_any_width
