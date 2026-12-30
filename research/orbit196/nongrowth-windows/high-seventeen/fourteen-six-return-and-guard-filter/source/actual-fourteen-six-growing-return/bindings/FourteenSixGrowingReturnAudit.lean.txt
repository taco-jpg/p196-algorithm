import P196.Direct196Nongrowth.FourteenSixGrowingReturnProfiles
set_option autoImplicit false
set_option Elab.async false
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

theorem audit_fourteen_six_growing_return_profiles
    (q s : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hs : Admissible (N+1) s)
    (hRoom : 1<i ∧ i<N) (hGrow : carry q N=1)
    (hPrevMap : nextColumns q N (i-1)=s (i-1))
    (hMap : nextColumns q N i=s i)
    (hQBefore : q (i-2)=14) (hSBefore : s (i-2)=6)
    (hChoices :
      (q (i-1)=9 ∧ (q i=1 ∨ q i=2)) ∨
      (q (i-1)=17 ∧ q i=18) ∨
      (q (i-1)=18 ∧ q i=9)) :
    carry q (i-1)=1 ∧ carry q i=1 ∧
    backCarry q N (i-2)=1 ∧
    carry s (i-1)=0 ∧ backCarry s (N+1) (i-2)=0 ∧
    ((q (i-1)=9 ∧ (q i=1 ∨ q i=2) ∧
      carry q (i+1)=0 ∧ backCarry q N (i-1)=0 ∧
      backCarry q N i=0 ∧ s (i-1)=4 ∧ s i=q i+10 ∧
      carry s i=0 ∧ carry s (i+1)=1 ∧
      backCarry s (N+1) (i-1)=0 ∧ backCarry s (N+1) i=1) ∨
     (q (i-1)=17 ∧ q i=18 ∧
      carry q (i+1)=1 ∧ backCarry q N (i-1)=1 ∧
      backCarry q N i=1 ∧ s (i-1)=13 ∧ s i=17 ∧
      carry s i=1 ∧ carry s (i+1)=1 ∧
      backCarry s (N+1) (i-1)=1 ∧ backCarry s (N+1) i=1) ∨
     (q (i-1)=18 ∧ q i=9 ∧
      carry q (i+1)=1 ∧ backCarry q N (i-1)=1 ∧
      backCarry q N i=backCarry q N (i+1) ∧
      s (i-1)=14 ∧ s i=8+backCarry q N i ∧
      carry s i=1 ∧ carry s (i+1)=backCarry q N i ∧
      backCarry s (N+1) (i-1)=1 ∧
      ((backCarry q N i=0 ∧ backCarry q N (i+1)=0 ∧
        s i=8 ∧ carry s (i+1)=0 ∧ backCarry s (N+1) i=0) ∨
       (backCarry q N i=1 ∧ backCarry q N (i+1)=1 ∧
        s i=9 ∧ carry s (i+1)=1 ∧
        backCarry s (N+1) i=backCarry s (N+1) (i+1)))))  := by
  exact P196.Direct196Nongrowth.FourteenSixGrowingReturnProfiles.fourteen_six_growing_return_profiles q s N i hq hs hRoom hGrow hPrevMap hMap hQBefore hSBefore hChoices

#print axioms P196.Direct196Nongrowth.FourteenSixGrowingReturnProfiles.fourteen_six_growing_return_profiles
