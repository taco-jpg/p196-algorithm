import P196.Direct196Nongrowth.SixNineNongrowingReturnProfiles
set_option autoImplicit false
set_option Elab.async false
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

theorem audit_six_nine_nongrowing_return_profiles
    (s v w : Nat → Nat) (L i : Nat)
    (hs : Admissible L s) (hv : Admissible L v)
    (hRoom : 1<i ∧ i<L)
    (hSNG : carry s L=0) (hVNG : carry v L=0)
    (hSBeforeMap : nextColumns s L (i-2)=v (i-2))
    (hSPrevMap : nextColumns s L (i-1)=v (i-1))
    (hSMap : nextColumns s L i=v i)
    (hVPrevMap : nextColumns v L (i-1)=w (i-1))
    (hVMap : nextColumns v L i=w i)
    (hSBefore : s (i-2)=6)
    (hSLPrev : carry s (i-1)=0)
    (hSBBefore : backCarry s L (i-2)=0)
    (hRows :
      (s (i-1)=4 ∧ s i=11 ∧ carry s i=0 ∧ carry s (i+1)=1 ∧
        backCarry s L (i-1)=0 ∧ backCarry s L i=1) ∨
      (s (i-1)=4 ∧ s i=12 ∧ carry s i=0 ∧ carry s (i+1)=1 ∧
        backCarry s L (i-1)=0 ∧ backCarry s L i=1 ∧
        backCarry s L (i+1)=0 ∧ carry v i+backCarry v L (i+1)≤1) ∨
      (s (i-1)=14 ∧ s i=9 ∧ carry s i=1 ∧ carry s (i+1)=1 ∧
        backCarry s L (i-1)=1 ∧ backCarry s L i=1 ∧
        backCarry s L (i+1)=1)) :
    carry v (i-1)=1 ∧ carry v i=1 ∧ carry v (i+1)=0 ∧
    backCarry v L (i-2)=1 ∧ backCarry v L (i-1)=0 ∧
    backCarry v L i=0 ∧ v (i-1)=9 ∧ w (i-1)=9 ∧
    ((s i=11 ∧ v (i-2)=12+carry s (i-2) ∧
      v i=2+backCarry s L (i+1) ∧
      w i=5+2*backCarry s L (i+1)+backCarry v L (i+1) ∧
      5≤w i ∧ w i≤8) ∨
     (s i=12 ∧ v (i-2)=12+carry s (i-2) ∧
      v i=4 ∧ backCarry v L (i+1)=0 ∧ w i=9) ∨
     (s i=9 ∧ v (i-2)=13+carry s (i-2) ∧
      v i=0 ∧ w i=1+backCarry v L (i+1) ∧
      1≤w i ∧ w i≤2))  := by
  exact P196.Direct196Nongrowth.SixNineNongrowingReturnProfiles.six_nine_nongrowing_return_profiles s v w L i hs hv hRoom hSNG hVNG hSBeforeMap hSPrevMap hSMap hVPrevMap hVMap hSBefore hSLPrev hSBBefore hRows

#print axioms P196.Direct196Nongrowth.SixNineNongrowingReturnProfiles.six_nine_nongrowing_return_profiles
