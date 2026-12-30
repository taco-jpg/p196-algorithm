import P196.Orbit196.NongrowthWindows.OlderHigh.FourNongrowingNineTenElevenProfiles

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

example (k j c b f : Nat → Nat) (N i : Nat)
    (hk : Admissible N k) (hj : Admissible N j)
    (hc : Admissible N c) (hb : Admissible N b)
    (hi : i<N)
    (hKNG : carry k N=0) (hJNG : carry j N=0)
    (hCNG : carry c N=0) (hBNG : carry b N=0)
    (hKJ : nextColumns k N i=j i)
    (hJC : nextColumns j N i=c i)
    (hCB : nextColumns c N i=b i)
    (hBF : nextColumns b N i=f i)
    (hLow : carry k i=0 ∧ carry j i=1 ∧ carry c i=1 ∧ carry b i=0)
    (hBack : backCarry k N i=1 ∧ backCarry j N i=0 ∧
      backCarry c N i=0 ∧ backCarry b N i=1) :
    (k i=9 →
      j i=9 ∧ c i=9 ∧ b i=9 ∧ f i=9 ∧
      carry k (i+1)=0 ∧ carry j (i+1)=1 ∧
      carry c (i+1)=1 ∧ carry b (i+1)=0 ∧
      backCarry k N (i+1)=1 ∧ backCarry j N (i+1)=0 ∧
      backCarry c N (i+1)=0 ∧ backCarry b N (i+1)=1) ∧
    (k i=10 →
      j i=1 ∧ c i=4 ∧
      carry k (i+1)=1 ∧ carry j (i+1)=0 ∧ carry c (i+1)=0 ∧
      backCarry k N (i+1)=1 ∧ backCarry j N (i+1)=1 ∧
      ((b i=9 ∧ f i=9 ∧ carry b (i+1)=0 ∧
          backCarry c N (i+1)=0 ∧ backCarry b N (i+1)=1) ∨
       (b i=10 ∧ carry b (i+1)=1 ∧ backCarry c N (i+1)=1 ∧
          f i=backCarry b N (i+1)))) ∧
    (k i=11 → backCarry k N (i+1)=0 →
      j i=2 ∧ c i=5+backCarry j N (i+1) ∧
      b i=11+2*backCarry j N (i+1)+backCarry c N (i+1) ∧
      f i=2+4*backCarry j N (i+1)+2*backCarry c N (i+1)+backCarry b N (i+1) ∧
      carry k (i+1)=1 ∧ carry j (i+1)=0 ∧
      carry c (i+1)=0 ∧ carry b (i+1)=1 ∧
      backCarry k N (i+1)=0 ∧ 2≤f i ∧ f i≤9) := by
  exact P196.Direct196Nongrowth.SevenFourNextOlderProfiles.four_nongrowing_nine_ten_eleven_profiles k j c b f N i hk hj hc hb hi hKNG hJNG hCNG hBNG hKJ hJC hCB hBF hLow hBack

#print axioms P196.Direct196Nongrowth.SevenFourNextOlderProfiles.four_nongrowing_nine_ten_eleven_profiles
