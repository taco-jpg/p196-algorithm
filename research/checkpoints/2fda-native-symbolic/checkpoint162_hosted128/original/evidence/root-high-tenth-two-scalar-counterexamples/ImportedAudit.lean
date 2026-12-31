import P196.RootHighTenthReviewCounterexamples

open RootHighTenthReviewCounterexamples

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example :
    SuppliedScalarPremises 2 6 14 10 1 1 1 0 0 1 1 9 ∧
    ¬RejectedHighTenthPorts 2 9 1 :=
  RootHighTenthReviewCounterexamples.two_counterexample

example :
    SuppliedScalarPremises 7 16 14 10 1 1 1 0 1 1 1 11 ∧
    ¬RejectedHighTenthPorts 7 11 1 :=
  RootHighTenthReviewCounterexamples.seven_counterexample

#check @RootHighTenthReviewCounterexamples.two_counterexample
#print axioms RootHighTenthReviewCounterexamples.two_counterexample
#check @RootHighTenthReviewCounterexamples.seven_counterexample
#print axioms RootHighTenthReviewCounterexamples.seven_counterexample

#check @RootHighTenthReviewCounterexamples.two_counterexample
#check @RootHighTenthReviewCounterexamples.seven_counterexample
