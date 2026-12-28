import P196.Direct196Nongrowth.NongrowingGrowingNinePredecessor
set_option autoImplicit false
set_option Elab.async false
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

example
    (r q s : Nat → Nat) (N j : Nat)
    (hr : Admissible N r) (hq : Admissible N q)
    (hs : Admissible (N+1) s)
    (hj0 : 0<j) (hj : j<N)
    (hRNG : carry r N=0) (hQG : carry q N=1)
    (hRQ : ∀ k, k<N → nextColumns r N k=q k)
    (hQS : ∀ k, k<N → nextColumns q N k=s k)
    (hLR : carry r j=0) (hBR : backCarry r N j=1)
    (hLQ : carry q j=1) (hQP : q (j-1)=9)
    (hBQP : backCarry q N (j-1)=1)
    (hBS : backCarry s (N+1) j=1) : False := by
  exact P196.Direct196Nongrowth.NongrowingGrowingNinePredecessor.nine_predecessor_reflected_s_incompatible r q s N j hr hq hs hj0 hj hRNG hQG hRQ hQS hLR hBR hLQ hQP hBQP hBS

#print axioms P196.Direct196Nongrowth.NongrowingGrowingNinePredecessor.nine_predecessor_reflected_s_incompatible
