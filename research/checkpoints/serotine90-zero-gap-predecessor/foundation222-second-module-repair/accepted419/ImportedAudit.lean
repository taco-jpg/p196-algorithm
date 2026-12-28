import P196.Direct196Nongrowth.HighSeventeenOneTwelfthMatched

set_option autoImplicit false
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

example
    (m k j c b f : Nat → Nat) (N i : Nat)
    (hm : Admissible N m) (hk : Admissible (N+1) k)
    (hj : Admissible (N+1) j) (hc : Admissible (N+1) c) (hb : Admissible (N+1) b)
    (hi : 0<i) (hRoom : i<N)
    (hMG : carry m N=1) (hKNG : carry k (N+1)=0)
    (hJNG : carry j (N+1)=0) (hCNG : carry c (N+1)=0) (hBNG : carry b (N+1)=0)
    (hMK : nextColumns m N i=k i) (hKJ : nextColumns k (N+1) i=j i)
    (hJC : nextColumns j (N+1) i=c i) (hCB : nextColumns c (N+1) i=b i)
    (hBF : nextColumns b (N+1) i=f i)
    (hMPrev : m (i-1)=8 ∨ m (i-1)=17)
    (hLow : carry k i=0 ∧ carry j i=1 ∧ carry c i=1 ∧ carry b i=0)
    (hBack : backCarry k (N+1) i=1 ∧ backCarry j (N+1) i=0 ∧
      backCarry c (N+1) i=1 ∧ backCarry b (N+1) i=0)
    (hF : f i=3 ∨ f i=4 ∨ f i=12 ∨ f i=13)  : k i=12 ∧ (m i=4 ∨ m i=13) ∧
    m i=4+9*backCarry m N i ∧ carry m (i+1)=backCarry m N i ∧
    carry k (i+1)=1 ∧ carry j (i+1)=0 ∧ carry c (i+1)=1 ∧ carry b (i+1)=0 ∧
    backCarry j (N+1) (i+1)=1 ∧
    ((f i=3 ∧ j i=4 ∧ c i=10 ∧ b i=1 ∧
      backCarry k (N+1) (i+1)=0 ∧ backCarry c (N+1) (i+1)=0 ∧
      backCarry b (N+1) (i+1)=1) ∨
     (f i=4 ∧ j i=4 ∧ c i=10 ∧ b i=2 ∧
      backCarry k (N+1) (i+1)=0 ∧ backCarry c (N+1) (i+1)=1 ∧
      backCarry b (N+1) (i+1)=0) ∨
     (f i=12 ∧ j i=5 ∧ c i=12 ∧ b i=6 ∧
      backCarry k (N+1) (i+1)=1 ∧ backCarry c (N+1) (i+1)=1 ∧
      backCarry b (N+1) (i+1)=0) ∨
     (f i=13 ∧ j i=5 ∧ c i=12 ∧ b i=6 ∧
      backCarry k (N+1) (i+1)=1 ∧ backCarry c (N+1) (i+1)=1 ∧
      backCarry b (N+1) (i+1)=1)) := by
  exact P196.Direct196Nongrowth.HighSeventeenOneTwelfthMatched.high_seventeen_one_twelfth_matched m k j c b f N i hm hk hj hc hb hi hRoom hMG hKNG hJNG hCNG hBNG hMK hKJ hJC hCB hBF hMPrev hLow hBack hF

#print axioms P196.Direct196Nongrowth.HighSeventeenOneTwelfthMatched.high_seventeen_one_twelfth_matched

example
    (m k j c b f : Nat → Nat) (N i : Nat)
    (hm : Admissible N m) (hk : Admissible (N+1) k)
    (hj : Admissible (N+1) j) (hc : Admissible (N+1) c) (hb : Admissible (N+1) b)
    (hi : 0<i) (hRoom : i<N)
    (hMG : carry m N=1) (hKNG : carry k (N+1)=0)
    (hJNG : carry j (N+1)=0) (hCNG : carry c (N+1)=0) (hBNG : carry b (N+1)=0)
    (hMK : nextColumns m N i=k i) (hKJ : nextColumns k (N+1) i=j i)
    (hJC : nextColumns j (N+1) i=c i) (hCB : nextColumns c (N+1) i=b i)
    (hBF : nextColumns b (N+1) i=f i)
    (hMPrev : m (i-1)=4 ∨ m (i-1)=13)
    (hLow : carry k i=1 ∧ carry j i=0 ∧ carry c i=1 ∧ carry b i=0)
    (hBack : backCarry k (N+1) i=1 ∧ backCarry j (N+1) i=1 ∧
      backCarry c (N+1) i=1)  : m (i-1)=4 ∧ m i=9 ∧ k i=14 ∧ j i=9 ∧ c i=9 ∧ b i=0 ∧
    (f i=0 ∨ f i=1) ∧
    carry m i=0 ∧ backCarry m N i=1 ∧
    carry m (i+1)=0 ∧ backCarry m N (i+1)=1 ∧
    backCarry b (N+1) i=0 ∧
    carry k (i+1)=1 ∧ carry j (i+1)=0 ∧ carry c (i+1)=1 ∧ carry b (i+1)=0 ∧
    backCarry k (N+1) (i+1)=0 ∧ backCarry j (N+1) (i+1)=1 ∧
    backCarry c (N+1) (i+1)=1 := by
  exact P196.Direct196Nongrowth.HighSeventeenOneTwelfthMatched.high_seventeen_one_high_twelfth_tail m k j c b f N i hm hk hj hc hb hi hRoom hMG hKNG hJNG hCNG hBNG hMK hKJ hJC hCB hBF hMPrev hLow hBack

#print axioms P196.Direct196Nongrowth.HighSeventeenOneTwelfthMatched.high_seventeen_one_high_twelfth_tail
