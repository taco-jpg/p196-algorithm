import P196.Direct196Nongrowth.Earlier000ZeroEpsilonFifthEighteen

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000ZeroEpsilonFifthEighteen
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000

example
    (f e c r : Nat → Nat) (M C : Nat)
    (hM : 6 ≤ M) (hMC : M + 1 = C)
    (hf : Admissible M f) (he : Admissible M e)
    (hc : Admissible C c) (hr : Admissible C r)
    (hFlatF : carry f M = 0) (hGrowE : carry e M = 1)
    (hFlatC : carry c C = 0)
    (hF5 : f 5 = 8) (hFL5 : carry f 5 = 1)
    (hFB6 : carry f (M - 6) = 1)
    (hE4 : e 4 = 0) (hEL5 : carry e 5 = 0)
    (hCL5 : carry c 5 = 0) (hRL5 : carry r 5 = 0)
    (hCB5 : carry c (C - 5) = 0)
    (hFE : ∀ i, i < M → nextColumns f M i = e i)
    (hEC : ∀ i, i < C → nextColumns e M i = c i)
    (hCR : ∀ i, i < C → nextColumns c C i = r i) :
    e 5 = 18 ∧ carry e (M - 5) = 1 ∧
    c 5 = 9 ∧ carry c (C - 6) = 0 ∧ r 5 = 18 ∧
    carry f 6 = 0 ∧ carry e 6 = 1 ∧ carry c 6 = 0 ∧ carry r 6 = 1 := by
  exact physical_eight_one_fifth_eighteen f e c r M C hM hMC hf he hc hr
    hFlatF hGrowE hFlatC hF5 hFL5 hFB6 hE4 hEL5 hCL5 hRL5 hCB5 hFE hEC hCR

#print axioms physical_eight_one_fifth_eighteen
