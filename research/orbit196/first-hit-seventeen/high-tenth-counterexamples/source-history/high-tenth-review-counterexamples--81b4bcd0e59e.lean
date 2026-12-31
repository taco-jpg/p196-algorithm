import P196.Agent104P620Witness.PrefixInverse

/-!
Two supplied scalar-frame counterexamples to the unentered source
2cdf12f5edb7dbed4e18f19c4cd29cc0c7523bbc.
The rejected predicate is copied exactly apart from its local name.
These finite scalar records make no actual-orbit, time, or full-word claim.
This evidence source has not been executed.
-/
namespace RootHighTenthReviewCounterexamples

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def RejectedHighTenthPorts (i f9 fr10 : Nat) : Prop :=
  (i=3 ∧ f9=9 ∧ fr10=1) ∨
  (i=4 ∧ f9=10 ∧ fr10=0) ∨
  (i=5 ∧ f9=10 ∧ (fr10=0 ∨ fr10=1)) ∨
  (i=6 ∧ ((f9=10 ∧ (fr10=0 ∨ fr10=1)) ∨ (f9=11 ∧ fr10=0))) ∨
  (i=7 ∧ f9=11 ∧ fr10=0) ∨
  (i=8 ∧ f9=11 ∧ fr10=1) ∨
  (i=9 ∧ f9=10 ∧ fr10=0)

def SuppliedScalarPremises
    (i h g f u v w z hr10 gr10 fr10 f9 : Nat) : Prop :=
  i≤9 ∧ u≤1 ∧ v≤1 ∧ w≤1 ∧ z≤1 ∧
  SevenColumn.carry i u=0 ∧
  h=SevenColumn.lowDigit i 1+SevenColumn.lowDigit i u ∧
  g=SevenColumn.lowDigit h 1+SevenColumn.lowDigit h v ∧
  f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g w ∧
  hr10=SevenColumn.carry h v ∧
  gr10=SevenColumn.carry g w ∧
  fr10=SevenColumn.carry f z ∧
  f9=8+2*hr10+gr10 ∧ SevenColumn.carry f9 fr10=1

theorem two_counterexample :
    SuppliedScalarPremises 2 6 14 10 1 1 1 0 0 1 1 9 ∧
    ¬RejectedHighTenthPorts 2 9 1 := by
  unfold SuppliedScalarPremises RejectedHighTenthPorts SevenColumn.carry SevenColumn.lowDigit
  decide +kernel

theorem seven_counterexample :
    SuppliedScalarPremises 7 16 14 10 1 1 1 0 1 1 1 11 ∧
    ¬RejectedHighTenthPorts 7 11 1 := by
  unfold SuppliedScalarPremises RejectedHighTenthPorts SevenColumn.carry SevenColumn.lowDigit
  decide +kernel

#print axioms two_counterexample
#print axioms seven_counterexample

end RootHighTenthReviewCounterexamples
