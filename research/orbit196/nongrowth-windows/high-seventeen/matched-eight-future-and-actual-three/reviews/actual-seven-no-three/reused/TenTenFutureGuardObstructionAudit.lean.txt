import P196.Direct196Nongrowth.TenTenFutureGuardObstruction

set_option autoImplicit false
open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
open P196.Direct196Nongrowth

example
    (d u r q s : Nat → Nat) (L i x y : Nat)
    (hd : Admissible L d) (hu : Admissible L u)
    (hr : Admissible L r) (hq : Admissible L q)
    (hi0 : 0<i) (hRoom : i+1<L)
    (hDNG : carry d L=0) (hUNG : carry u L=0)
    (hRNG : carry r L=0) (hQGrow : carry q L=1)
    (hDU : nextColumns d L i=u i)
    (hUR : nextColumns u L i=r i)
    (hRQ : nextColumns r L i=q i)
    (hQS : nextColumns q L i=s i)
    (hDUNext : nextColumns d L (i+1)=u (i+1))
    (hURNext : nextColumns u L (i+1)=r (i+1))
    (hLow : carry d i=0 ∧ carry u i=0 ∧ carry r i=1 ∧ carry q i=1)
    (hBack : backCarry d L i=1 ∧ backCarry u L i=0 ∧ backCarry r L i=0)
    (hD : d i=10) (hDNext : d (i+1)=10)
    (hQPrevious : q (i-1)=17) (hQBackPrevious : backCarry q L (i-1)=1)
    (hGuard : s i%5=0 ∨ (s i%5=1 ∧ 2*x+y≤5) ∨
      (s i%5=2 ∧ x=0 ∧ y≤1) ∨
      (s i%5=4 ∧ (x=2 ∨ (x=1 ∧ 1≤y))))  :
    False := by
  exact P196.Direct196Nongrowth.TenTenFutureGuardObstruction.ten_ten_current_guard_impossible d u r q s L i x y hd hu hr hq hi0 hRoom hDNG hUNG hRNG hQGrow hDU hUR hRQ hQS hDUNext hURNext hLow hBack hD hDNext hQPrevious hQBackPrevious hGuard

#print axioms P196.Direct196Nongrowth.TenTenFutureGuardObstruction.ten_ten_current_guard_impossible
