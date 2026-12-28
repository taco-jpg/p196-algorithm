import P196.Direct196Nongrowth.GrowingSeventeenNineFutureObstruction
open DecimalDigits FoldedDecimal Direct196Nongrowth
set_option autoImplicit false
set_option Elab.async false

example (g : Nat → Nat) (W : Nat)
    (hg : Admissible W g) (hRoom : 4 ≤ W)
    (hGrow : carry g W = 1)
    (hPrefix : g 0 = 11 ∧ g 1 = 2 ∧ g 2 = 7)
    (hSeventeen : g 3 = 17) (hNine : g 4 = 9)
    (hGuard : DoubleLowGuard (nextColumns g W 4)
      (carry (nextColumns g W) 4 +
        carry (nextColumns g W) ((W + 1) - 5))
      (carry (nextColumns (nextColumns g W) (W + 1)) 4 +
        carry (nextColumns (nextColumns g W) (W + 1)) ((W + 1) - 5))) :
    False :=
  P196.Direct196Nongrowth.GrowingSeventeenNineFutureObstruction.growing_seventeen_nine_future_guard_impossible
    g W hg hRoom hGrow hPrefix hSeventeen hNine hGuard

#print axioms P196.Direct196Nongrowth.GrowingSeventeenNineFutureObstruction.growing_seventeen_nine_future_guard_impossible
