import P196.Direct196Nongrowth.Earlier000ZeroEpsilonSixth

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.Earlier000ZeroEpsilonSixth
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 500000

example
    (g f e delta r s : Nat)
    (hDelta : delta ≤ 1) (hR : r ≤ 1) (hS : s ≤ 1)
    (hNextZero : delta = 0 → r = 0)
    (hGrow : f = (g + delta) % 10 + (9 + 9 * delta + r) % 10)
    (hBack : 0 = (f + s) / 10)
    (hFlat : e = (f + 1) % 10 + (f + s) % 10) :
    (f = 8 ∨ f = 9) ∧
    ((f = 8 ∧ (e = 17 ∨ e = 18)) ∨
      (f = 9 ∧ s = 0 ∧ e = 9)) := by
  exact zero_epsilon_sixth_scalars g f e delta r s hDelta hR hS hNextZero hGrow hBack hFlat

example
    (e c r s : Nat) (hR : r ≤ 1) (hS : s ≤ 1)
    (hE : e = 9 ∨ e = 17 ∨ e = 18)
    (hGrow : c = e % 10 + ((e + r) / 10) % 10)
    (hBack : 0 = (c + s) / 10) : c = 8 ∨ c = 9 := by
  exact low_zero_next_sixth_scalars e c r s hR hS hE hGrow hBack

example
    (g f e c : Nat → Nat) (J M C : Nat)
    (hJ : 6 ≤ J) (hJM : J + 1 = M) (hMC : M + 1 = C)
    (hg : Admissible J g) (hf : Admissible M f)
    (he : Admissible M e) (hc : Admissible C c)
    (hGrowG : carry g J = 1) (hFlatF : carry f M = 0)
    (hGrowE : carry e M = 1)
    (hGPorts : (g 0 = 15 ∧ carry g 1 = 1 ∧
  g 1 = 3+9*carry g (J-1) ∧ carry g 2 = carry g (J-1) ∧
  ((0 = 0 ∧
    g 2 = 9*carry g (J-2) ∧ carry g 3 = carry g (J-2) ∧
    carry g (J-2) ≤ carry g (J-1) ∧
    g 3 = 1+9*carry g (J-3) ∧ carry g 4 = carry g (J-3) ∧
    g 4 = 9+9*carry g (J-4) ∧ carry g 5 = carry g (J-4) ∧
    carry g (J-3) ≤ carry g (J-4) ∧
    (carry g (J-4) = 0 → carry g (J-5) = 0)) ∨
   (0 = 1 ∧
    g 2 = 4+9*carry g (J-2) ∧ carry g 3 = carry g (J-2) ∧
    g 3 = 7+9*carry g (J-3) ∧ carry g 4 = carry g (J-3) ∧
    g 4 = 2+9*carry g (J-4) ∧ carry g 5 = carry g (J-4)))))
    (hFPorts : (f 4 + 0 = 10 ∧ carry f 5 = 1 ∧ carry f (M - 5) = 0 ∧
      ((0 = 0 ∧ f 4 = 10) ∨ (0 = 1 ∧ f 4 = 9))))
    (hE4 : e 4 = 0) (hELow5 : carry e 5 = 0)
    (hCBack5 : carry c (C - 5) = 0)
    (hGF : ∀ i, i < M → nextColumns g J i = f i)
    (hFE : ∀ i, i < M → nextColumns f M i = e i)
    (hEC : ∀ i, i < C → nextColumns e M i = c i) :
    (g 0 = 15 ∧ carry g 1 = 1 ∧
  g 1 = 3+9*carry g (J-1) ∧ carry g 2 = carry g (J-1) ∧
  ((0 = 0 ∧
    g 2 = 9*carry g (J-2) ∧ carry g 3 = carry g (J-2) ∧
    carry g (J-2) ≤ carry g (J-1) ∧
    g 3 = 1+9*carry g (J-3) ∧ carry g 4 = carry g (J-3) ∧
    g 4 = 9+9*carry g (J-4) ∧ carry g 5 = carry g (J-4) ∧
    carry g (J-3) ≤ carry g (J-4) ∧
    (carry g (J-4) = 0 → carry g (J-5) = 0)) ∨
   (0 = 1 ∧
    g 2 = 4+9*carry g (J-2) ∧ carry g 3 = carry g (J-2) ∧
    g 3 = 7+9*carry g (J-3) ∧ carry g 4 = carry g (J-3) ∧
    g 4 = 2+9*carry g (J-4) ∧ carry g 5 = carry g (J-4)))) ∧
    (f 4 + 0 = 10 ∧ carry f 5 = 1 ∧ carry f (M - 5) = 0 ∧
      ((0 = 0 ∧ f 4 = 10) ∨ (0 = 1 ∧ f 4 = 9))) ∧
    (f 5 = 8 ∨ f 5 = 9) ∧
    ((f 5 = 8 ∧ (e 5 = 17 ∨ e 5 = 18)) ∨
      (f 5 = 9 ∧ carry f (M - 6) = 0 ∧ e 5 = 9)) ∧
    (c 5 = 8 ∨ c 5 = 9) := by
  exact physical_zero_epsilon_sixth g f e c J M C hJ hJM hMC hg hf he hc hGrowG hFlatF hGrowE hGPorts hFPorts hE4 hELow5 hCBack5 hGF hFE hEC

#print axioms zero_epsilon_sixth_scalars
#print axioms low_zero_next_sixth_scalars
#print axioms physical_zero_epsilon_sixth
