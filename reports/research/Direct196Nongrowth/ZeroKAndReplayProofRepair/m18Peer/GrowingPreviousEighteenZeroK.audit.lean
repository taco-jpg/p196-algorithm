import P196.Direct196Nongrowth.GrowingPreviousEighteenZeroK
set_option autoImplicit false
set_option Elab.async false
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

theorem audit_growing_previous_eighteen_zero_k_profiles
    
    (m k j c b : Nat → Nat) (N i : Nat)
    (hm : Admissible N m) (hk : Admissible (N+1) k)
    (hj : Admissible (N+1) j) (hc : Admissible (N+1) c)
    (hb : Admissible (N+1) b)
    (hRoom : 0<i ∧ i<N)
    (hMGrow : carry m N=1)
    (hNG : carry k (N+1)=0 ∧ carry j (N+1)=0 ∧ carry c (N+1)=0)
    (hMaps : nextColumns m N i=k i ∧ nextColumns k (N+1) i=j i ∧
      nextColumns j (N+1) i=c i ∧ nextColumns c (N+1) i=b i)
    (hPrevious : m (i-1)=18 ∧ backCarry m N (i-1)=1)
    (hLow : carry m i=1 ∧ carry k i=1 ∧ carry j i=0 ∧ carry c i=0)
    (hBack : backCarry k (N+1) i=0 ∧
      ((backCarry j (N+1) i=1 ∧ backCarry c (N+1) i=1 ∧
        backCarry b (N+1) i=0) ∨ backCarry j (N+1) i=0))
    (hNextRoom : i+1<N)
    (hNextMaps : nextColumns m N (i+1)=k (i+1) ∧
      nextColumns k (N+1) (i+1)=j (i+1))  :
    k i=9 ∧ j i=9 ∧ carry k (i+1)=1 ∧
    backCarry k (N+1) (i+1)=0 ∧ carry j (i+1)=0 ∧
    backCarry j (N+1) (i+1)=backCarry j (N+1) i ∧
    ((m i=0 ∧ carry m (i+1)=0 ∧ backCarry m N i=0) ∨
     (m i=9 ∧ carry m (i+1)=1 ∧ backCarry m N i=1 ∧
      backCarry m N (i+1)=1)) ∧
    ((backCarry j (N+1) i=0 ∧ c i=18) ∨
     (backCarry j (N+1) i=1 ∧ c i=9)) := by
  exact P196.Direct196Nongrowth.GrowingPreviousEighteenZeroK.growing_previous_eighteen_zero_k_profiles m k j c b N i hm hk hj hc hb hRoom hMGrow hNG hMaps hPrevious hLow hBack hNextRoom hNextMaps

#print axioms P196.Direct196Nongrowth.GrowingPreviousEighteenZeroK.growing_previous_eighteen_zero_k_profiles
