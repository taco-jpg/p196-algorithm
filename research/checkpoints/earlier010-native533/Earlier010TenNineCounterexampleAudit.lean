import P196.Direct196Nongrowth.Earlier010TenNineCounterexample

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.Earlier010TenNineCounterexample

set_option autoImplicit false
set_option Elab.async false

example :
    Canonical 62521 sampleDigits 5 ∧
    (∀ i, i < 5 → columnSum sampleDigits 5 i = sampleU i) ∧
    Admissible 5 sampleU ∧ sampleU 0 = 7 ∧
    carry sampleU 5 = 0 ∧ carry sampleV 5 = 1 ∧ carry sampleR 6 = 0 ∧
    sampleG 0 = 10 ∧ sampleG 1 = 9 ∧ sampleG 2 = 1 :=
  actual_raw010_ten_nine_counterexample

example :
    step 62521 = 75047 ∧ step 75047 = 149104 ∧
    step 149104 = 551045 := sample_numeric_steps

#print axioms actual_raw010_ten_nine_counterexample
#print axioms sample_numeric_steps
