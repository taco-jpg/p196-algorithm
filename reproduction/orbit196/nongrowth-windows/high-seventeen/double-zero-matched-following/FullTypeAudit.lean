import P196.Orbit196.NongrowthWindows.HighSeventeen.DoubleZeroMatchedFollowing

set_option autoImplicit false
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

example
    (m k j c b f : Nat → Nat) (N i : Nat)
    (hm : Admissible N m) (hk : Admissible (N+1) k)
    (hj : Admissible (N+1) j) (hc : Admissible (N+1) c)
    (hb : Admissible (N+1) b) (hi : 0<i) (hRoom : i+1<N)
    (hMG : carry m N=1)
    (hKNG : carry k (N+1)=0) (hJNG : carry j (N+1)=0)
    (hCNG : carry c (N+1)=0) (hBNG : carry b (N+1)=0)
    (hMK : ∀ r, r<N → nextColumns m N r=k r)
    (hKJ : ∀ r, r<N+1 → nextColumns k (N+1) r=j r)
    (hJC : ∀ r, r<N+1 → nextColumns j (N+1) r=c r)
    (hCB : ∀ r, r<N+1 → nextColumns c (N+1) r=b r)
    (hBF : ∀ r, r<N+1 → nextColumns b (N+1) r=f r)
    (hMPrev : m (i-1)=6 ∨ m (i-1)=15)
    (hLow : carry k i=0 ∧ carry j i=1 ∧ carry c i=0 ∧ carry b i=1)
    (hBack : backCarry k (N+1) i=1 ∧ backCarry j (N+1) i=0 ∧
      backCarry c (N+1) i=1 ∧ backCarry b (N+1) i=1)
    (hF : f i=0) (hNext : f (i+1)=9 ∨ f (i+1)=18)  : f (i+1)=9 ∧ b i=9 ∧ b (i+1)=14 ∧ backCarry b (N+1) (i+2)=0 ∧
    ((k i=13 ∧ j i=6 ∧ c i=14 ∧ (m i=7 ∨ m i=16) ∧
      k (i+1)=8 ∧ j (i+1)=18 ∧ c (i+1)=16 ∧
      (m (i+1)=1 ∨ m (i+1)=10) ∧
      carry k (i+1)=1 ∧ carry j (i+1)=0 ∧ carry c (i+1)=1 ∧ carry b (i+1)=1 ∧
      backCarry k (N+1) (i+1)=0 ∧ backCarry j (N+1) (i+1)=1 ∧
      backCarry c (N+1) (i+1)=1 ∧ backCarry b (N+1) (i+1)=1 ∧
      backCarry k (N+1) (i+2)=1 ∧ backCarry j (N+1) (i+2)=0 ∧
      backCarry c (N+1) (i+2)=1) ∨
     (k i=14 ∧ j i=9 ∧ c i=9 ∧ (m i=8 ∨ m i=17) ∧
      k (i+1)=13 ∧ j (i+1)=8 ∧ c (i+1)=17 ∧
      (m (i+1)=5 ∨ m (i+1)=14) ∧
      carry k (i+1)=1 ∧ carry j (i+1)=1 ∧ carry c (i+1)=0 ∧ carry b (i+1)=1 ∧
      backCarry k (N+1) (i+1)=1 ∧ backCarry j (N+1) (i+1)=0 ∧
      backCarry c (N+1) (i+1)=1 ∧ backCarry b (N+1) (i+1)=1 ∧
      backCarry k (N+1) (i+2)=1 ∧ backCarry j (N+1) (i+2)=0 ∧
      backCarry c (N+1) (i+2)=0)) := by
  exact P196.Direct196Nongrowth.HighSeventeenDoubleZeroMatchedFollowing.high_seventeen_double_zero_matched_two_column m k j c b f N i hm hk hj hc hb hi hRoom hMG hKNG hJNG hCNG hBNG hMK hKJ hJC hCB hBF hMPrev hLow hBack hF hNext

#print axioms P196.Direct196Nongrowth.HighSeventeenDoubleZeroMatchedFollowing.high_seventeen_double_zero_matched_two_column

example
    (m k j c b f : Nat → Nat) (N i : Nat)
    (hm : Admissible N m) (hk : Admissible (N+1) k)
    (hj : Admissible (N+1) j) (hc : Admissible (N+1) c)
    (hb : Admissible (N+1) b) (hi : 0<i) (hRoom : i+2<N)
    (hMG : carry m N=1)
    (hKNG : carry k (N+1)=0) (hJNG : carry j (N+1)=0)
    (hCNG : carry c (N+1)=0) (hBNG : carry b (N+1)=0)
    (hMK : ∀ r, r<N → nextColumns m N r=k r)
    (hKJ : ∀ r, r<N+1 → nextColumns k (N+1) r=j r)
    (hJC : ∀ r, r<N+1 → nextColumns j (N+1) r=c r)
    (hCB : ∀ r, r<N+1 → nextColumns c (N+1) r=b r)
    (hBF : ∀ r, r<N+1 → nextColumns b (N+1) r=f r)
    (hMPrev : m (i-1)=6 ∨ m (i-1)=15)
    (hLow : carry k i=0 ∧ carry j i=1 ∧ carry c i=0 ∧ carry b i=1)
    (hBack : backCarry k (N+1) i=1 ∧ backCarry j (N+1) i=0 ∧
      backCarry c (N+1) i=1 ∧ backCarry b (N+1) i=1)
    (hF : f i=0) (hNext : f (i+1)=9 ∨ f (i+1)=18) 
    (hThird : f (i+2)=0 ∨ f (i+2)=1 ∨ f (i+2)=9)  : f (i+1)=9 ∧ (f (i+2)=1 ∨ f (i+2)=9) ∧
    ((k i=13 ∧ f (i+2)=1 ∧
      k (i+2)=9 ∧ j (i+2)=9 ∧ c (i+2)=9 ∧ b (i+2)=0 ∧
      (m (i+2)=8 ∨ m (i+2)=17) ∧
      carry k (i+2)=0 ∧ carry j (i+2)=1 ∧ carry c (i+2)=1 ∧ carry b (i+2)=1 ∧
      backCarry k (N+1) (i+3)=1 ∧ backCarry j (N+1) (i+3)=0 ∧
      backCarry c (N+1) (i+3)=1 ∧ backCarry b (N+1) (i+3)=0) ∨
     (k i=14 ∧ f (i+2)=9 ∧
      carry k (i+2)=1 ∧ carry j (i+2)=0 ∧ carry c (i+2)=1 ∧ carry b (i+2)=1 ∧
      ((k (i+2)=9 ∧ j (i+2)=0 ∧ c (i+2)=1 ∧ b (i+2)=4 ∧
        (m (i+2)=4 ∨ m (i+2)=13) ∧
        backCarry k (N+1) (i+3)=1 ∧ backCarry j (N+1) (i+3)=1 ∧
        backCarry c (N+1) (i+3)=1 ∧ backCarry b (N+1) (i+3)=0) ∨
       (k (i+2)=10 ∧ j (i+2)=2 ∧ c (i+2)=4 ∧ b (i+2)=9 ∧
        (m (i+2)=5 ∨ m (i+2)=14) ∧
        backCarry k (N+1) (i+3)=1 ∧ backCarry j (N+1) (i+3)=0 ∧
        backCarry c (N+1) (i+3)=0 ∧ backCarry b (N+1) (i+3)=0) ∨
       (k (i+2)=11 ∧ j (i+2)=4 ∧ c (i+2)=9 ∧ b (i+2)=9 ∧
        (m (i+2)=6 ∨ m (i+2)=15) ∧
        backCarry k (N+1) (i+3)=1 ∧ backCarry j (N+1) (i+3)=1 ∧
        backCarry c (N+1) (i+3)=0 ∧ backCarry b (N+1) (i+3)=0)))) := by
  exact P196.Direct196Nongrowth.HighSeventeenDoubleZeroMatchedFollowing.high_seventeen_double_zero_matched_third_column m k j c b f N i hm hk hj hc hb hi hRoom hMG hKNG hJNG hCNG hBNG hMK hKJ hJC hCB hBF hMPrev hLow hBack hF hNext hThird

#print axioms P196.Direct196Nongrowth.HighSeventeenDoubleZeroMatchedFollowing.high_seventeen_double_zero_matched_third_column
