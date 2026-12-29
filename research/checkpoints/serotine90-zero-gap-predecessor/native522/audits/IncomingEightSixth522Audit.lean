import P196.Direct196Nongrowth.Earlier000ZeroEpsilonEightSixth

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000ZeroEpsilonEightSixth
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

example (g delta b s : Nat)
    (hg : g ≤ 18) (hd : delta ≤ 1) (hb : b ≤ 1)
    (hz : delta = 0 → b = 0)
    (hBack : b = (g + s) / 10)
    (hEmit : 8 = (g + delta) % 10 + (9 + 9 * delta + b) % 10) :
    delta = 1 ∧ b = 0 ∧ g = 9 ∧ s = 0 := by
  exact zero_epsilon_eight_scalars g delta b s hg hd hb hz hBack hEmit

example
    (g : Nat → Nat) (J : Nat) (hg : Admissible J g) (hJ : 6 ≤ J)
    (hGrow : carry g J = 1)
    (hRaw : (g 0 = 15 ∧ carry g 1 = 1 ∧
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
    (hOut : nextColumns g J 5 = 8) :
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
    carry g (J - 4) = 1 ∧ g 4 = 18 ∧ carry g 5 = 1 ∧
    g 5 = 9 ∧ carry g (J - 5) = 0 ∧ carry g (J - 6) = 0 ∧ carry g 6 = 1 := by
  exact physical_zero_epsilon_eight_ports g J hg hJ hGrow hRaw hOut

#print axioms zero_epsilon_eight_scalars
#print axioms physical_zero_epsilon_eight_ports
