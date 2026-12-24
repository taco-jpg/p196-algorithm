import P196.X07FiveReturnFullGauge.IncomingFourCore

set_option pp.all true
set_option pp.fullNames true

-- The definition type and complete imported body are audited separately
-- from the two theorem endpoints, whose axiom-output order is fixed below.
#check (@X07FiveReturnFullGauge.FourFamilySource : Bool → Nat → Nat → Prop)
#print X07FiveReturnFullGauge.FourFamilySource

#check (@X07FiveReturnFullGauge.original_four_signed_prefix :
  ∀ (family : Bool) (m : Nat),
    (PaperX07PalindromicSources.signedDifferences
      (X07FourStepSource.sourceA
        (X07FourStep.originalQuadrant family m))).take 2 =
      (if family then ([5, -5] : List Int) else [7, 9]))
#print axioms X07FiveReturnFullGauge.original_four_signed_prefix

#check (@X07FiveReturnFullGauge.next_exit_no_four_family_source :
  ∀ (h : Nat) (family : Bool) (m : Nat),
    X07FourStep.originalWidth family m = h+1 →
    ¬ X07FiveReturnFullGauge.FourFamilySource family m
      (88 * 10 ^ (h-1) + 22))
#print axioms X07FiveReturnFullGauge.next_exit_no_four_family_source
