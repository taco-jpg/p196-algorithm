import P196.Direct196Nongrowth.Earlier000ZeroEpsilonNeutralNineObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000ZeroEpsilonNeutralNineObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

example
    (f6 e6 c5 c6 bE5 bE6 bC6 sF7 sE7 sC7 : Nat)
    (hBE5 : bE5 ≤ 1)
    (hEB5 : bE5 = (9 + bE6) / 10)
    (hEC5 : c5 = 9 + bE5 % 10)
    (hCB5 : 0 = (c5 + bC6) / 10)
    (hEB6 : bE6 = (e6 + sE7) / 10)
    (hCB6 : bC6 = (c6 + sC7) / 10)
    (hEC6 : c6 = e6 % 10 + (9 + bE6) % 10)
    (hFB6 : 0 = (f6 + sF7) / 10)
    (hFE6 : e6 = (f6 + 1) % 10 + (f6 + sF7) % 10) : False := by
  exact neutral_nine_sixth_scalars f6 e6 c5 c6 bE5 bE6 bC6 sF7 sE7 sC7
    hBE5 hEB5 hEC5 hCB5 hEB6 hCB6 hEC6 hFB6 hFE6

example
    (f e c : Nat → Nat) (M C : Nat)
    (hM : 7 ≤ M) (hMC : M + 1 = C)
    (hf : Admissible M f) (he : Admissible M e) (hc : Admissible C c)
    (hFlatF : carry f M = 0) (hGrowE : carry e M = 1)
    (hF5 : f 5 = 9) (hFL5 : carry f 5 = 1)
    (hFB6 : carry f (M - 6) = 0)
    (hE4 : e 4 = 0) (hEL5 : carry e 5 = 0)
    (hCB5 : carry c (C - 5) = 0)
    (hFE : ∀ i, i < M → nextColumns f M i = e i)
    (hEC : ∀ i, i < C → nextColumns e M i = c i) : False := by
  exact physical_neutral_nine_impossible f e c M C hM hMC hf he hc hFlatF hGrowE hF5 hFL5 hFB6 hE4 hEL5 hCB5 hFE hEC

#print axioms neutral_nine_sixth_scalars
#print axioms physical_neutral_nine_impossible
