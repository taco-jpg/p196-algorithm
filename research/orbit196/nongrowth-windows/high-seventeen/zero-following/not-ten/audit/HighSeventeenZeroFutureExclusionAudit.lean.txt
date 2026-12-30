import P196.Direct196Nongrowth.HighSeventeenZeroFutureExclusion

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false

example
    (d u r q s : Nat → Nat) (N i : Nat)
    (hd : Admissible N d) (hu : Admissible N u)
    (hr : Admissible N r) (hq : Admissible N q)
    (hi : 0<i) (hRoom : i+1<N)
    (hDNG : carry d N=0) (hUNG : carry u N=0)
    (hRNG : carry r N=0) (hQG : carry q N=1)
    (hDU : ∀ j, j<N → nextColumns d N j=u j)
    (hUR : ∀ j, j<N → nextColumns u N j=r j)
    (hRQ : ∀ j, j<N → nextColumns r N j=q j)
    (hQS : ∀ j, j<N → nextColumns q N j=s j)
    (hQPrev : q (i-1)=17) (hDi : d i=0)
    (hLow : carry d i=1 ∧ carry u i=0 ∧ carry r i=1 ∧ carry q i=1)
    (hBack : backCarry u N i=0 ∧ backCarry r N i=0)
    (hResidue : s i%5≠2 ∧ s i%5≠3) :
    d (i+1)≠10 := by
  exact P196.Direct196Nongrowth.HighSeventeenZeroFutureExclusion.high_seventeen_zero_next_not_ten
    d u r q s N i hd hu hr hq hi hRoom hDNG hUNG hRNG hQG
    hDU hUR hRQ hQS hQPrev hDi hLow hBack hResidue

#print axioms P196.Direct196Nongrowth.HighSeventeenZeroFutureExclusion.high_seventeen_zero_next_not_ten
