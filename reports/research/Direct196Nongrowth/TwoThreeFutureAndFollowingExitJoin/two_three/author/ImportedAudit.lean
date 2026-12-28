import P196.Direct196Nongrowth.NongrowingTwoThreeTenSmallFuture

set_option autoImplicit false
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

example
    (d u r q s : Nat → Nat) (N i : Nat)
    (hd : Admissible N d) (hu : Admissible N u)
    (hr : Admissible N r) (hq : Admissible N q)
    (hi0 : 0<i) (hi : i<N)
    (hDNG : carry d N=0) (hUNG : carry u N=0)
    (hRNG : carry r N=0) (hQG : carry q N=1)
    (hDU : nextColumns d N i=u i) (hUR : nextColumns u N i=r i)
    (hRQ : nextColumns r N i=q i) (hQS : nextColumns q N i=s i)
    (hD : d i=2 ∨ d i=3)
    (hLow : carry d i=0 ∧ carry u i=1 ∧ carry r i=1 ∧ carry q i=1)
    (hBack : backCarry d N i=0 ∧ backCarry u N i=0 ∧ backCarry r N i=1)
    (hQPrev : q (i-1)=10) (hQBackPrev : backCarry q N (i-1)=1)
    (hSmall : s i≤4) (hNotThree : s i≠3) :
    (carry d (i+1))=0 ∧ (carry u (i+1))=0 ∧ (carry r (i+1))=1 ∧
    (((d i)=2 ∧ (carry q (i+1))=0 ∧ (backCarry q N i)=0 ∧
      (((u i)=4 ∧ (r i)=9 ∧ (q i)=0 ∧ (s i)=1 ∧ (backCarry d N (i+1))=0 ∧ (backCarry u N (i+1))=0 ∧ (backCarry r N (i+1))=1) ∨
       ((u i)=4 ∧ (r i)=10 ∧ (q i)=1 ∧ (s i)=2 ∧ (backCarry d N (i+1))=0 ∧ (backCarry u N (i+1))=1 ∧ (backCarry r N (i+1))=0) ∨
       ((u i)=5 ∧ (r i)=11 ∧ (q i)=3 ∧ (s i)=4 ∧ (backCarry d N (i+1))=1 ∧ (backCarry u N (i+1))=0 ∧ (backCarry r N (i+1))=0))) ∨
     ((d i)=3 ∧ (carry q (i+1))=1 ∧
      (((u i)=6 ∧ (r i)=14 ∧ (q i)=9 ∧ (s i)=0 ∧ (backCarry d N (i+1))=0 ∧ (backCarry u N (i+1))=1 ∧ (backCarry r N (i+1))=0 ∧ (backCarry q N i)=0 ∧ (backCarry q N (i+1))=0) ∨
       ((u i)=6 ∧ (r i)=14 ∧ (q i)=9 ∧ (s i)=1 ∧ (backCarry d N (i+1))=0 ∧ (backCarry u N (i+1))=1 ∧ (backCarry r N (i+1))=0 ∧ (backCarry q N i)=1 ∧ (backCarry q N (i+1))=1) ∨
       ((u i)=6 ∧ (r i)=14 ∧ (q i)=10 ∧ (s i)=2 ∧ (backCarry d N (i+1))=0 ∧ (backCarry u N (i+1))=1 ∧ (backCarry r N (i+1))=1 ∧ (backCarry q N i)=1) ∨
       ((u i)=7 ∧ (r i)=15 ∧ (q i)=12 ∧ (s i)=4 ∧ (backCarry d N (i+1))=1 ∧ (backCarry u N (i+1))=0 ∧ (backCarry r N (i+1))=1 ∧ (backCarry q N i)=1))))  := by
  exact P196.Direct196Nongrowth.NongrowingTwoThreeTenSmallFuture.two_three_ten_small_future_ports d u r q s N i hd hu hr hq hi0 hi hDNG hUNG hRNG hQG hDU hUR hRQ hQS hD hLow hBack hQPrev hQBackPrev hSmall hNotThree

#print axioms P196.Direct196Nongrowth.NongrowingTwoThreeTenSmallFuture.two_three_ten_small_future_ports
