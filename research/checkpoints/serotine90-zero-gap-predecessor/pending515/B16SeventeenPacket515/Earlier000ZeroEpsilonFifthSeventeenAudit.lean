import P196.Direct196Nongrowth.Earlier000ZeroEpsilonFifthSeventeen

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000ZeroEpsilonFifthSeventeen
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000

example
    (e c r b : Nat → Nat) (M C : Nat)
    (hM : 7 ≤ M) (hMC : M + 1 = C)
    (he : Admissible M e) (hc : Admissible C c) (hr : Admissible C r)
    (hGrowE : carry e M = 1) (hFlatC : carry c C = 0)
    (hFlatR : carry r C = 0)
    (hE5 : e 5 = 18) (hEL6 : carry e 6 = 1)
    (hCL6 : carry c 6 = 0) (hCB6 : carry c (C - 6) = 0)
    (hR5 : r 5 = 18) (hRL5 : carry r 5 = 0)
    (hEC : ∀ i, i < C → nextColumns e M i = c i)
    (hCR : ∀ i, i < C → nextColumns c C i = r i)
    (hRB : ∀ i, i < C → nextColumns r C i = b i) :
    8 ≤ c 6 ∧ 16 ≤ r 6 ∧ carry r (C - 6) = 1 ∧ b 5 = 17 := by
  exact physical_eighteen_to_seventeen e c r b M C hM hMC he hc hr hGrowE hFlatC hFlatR
    hE5 hEL6 hCL6 hCB6 hR5 hRL5 hEC hCR hRB

#print axioms physical_eighteen_to_seventeen
