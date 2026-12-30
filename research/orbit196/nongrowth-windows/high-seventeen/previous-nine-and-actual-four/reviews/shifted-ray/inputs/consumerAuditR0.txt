import P196.Direct196Nongrowth.SevenFourMatchedTwoExclusion
set_option autoImplicit false
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

example
    (m k j c b f : Nat → Nat) (N i h : Nat)
    (hm : Admissible N m) (hk : Admissible (N+1) k)
    (hj : Admissible (N+1) j) (hc : Admissible (N+1) c)
    (hb : Admissible (N+1) b)
    (hi0 : 0<i) (hNext : i+1<N)
    (hMGrow : carry m N=1) (hKNG : carry k (N+1)=0)
    (hJNG : carry j (N+1)=0) (hCNG : carry c (N+1)=0)
    (hBNG : carry b (N+1)=0)
    (hMK : ∀ r, r<N+1 → nextColumns m N r=k r)
    (hKJ : nextColumns k (N+1) i=j i)
    (hJC : nextColumns j (N+1) i=c i)
    (hCB : nextColumns c (N+1) i=b i)
    (hBF : nextColumns b (N+1) i=f i)
    (hLow : carry k i=0 ∧ carry j i=1 ∧ carry c i=1 ∧ carry b i=0)
    (hBack : backCarry k (N+1) i=0 ∧ backCarry j (N+1) i=0 ∧
      backCarry c (N+1) i=0 ∧ backCarry b (N+1) i=1)
    (hK : 2≤k i)
    (hMatched : m (i-1)=3+9*h ∧ carry m i=h ∧ backCarry m N (i-1)=h) :
    (c i=9 ∧ b i=9 ∧ f i=9 ∧
      carry k (i+1)=0 ∧ carry c (i+1)=1 ∧ carry b (i+1)=0 ∧
      backCarry j (N+1) (i+1)=0 ∧ backCarry c (N+1) (i+1)=0 ∧
      backCarry b (N+1) (i+1)=1 ∧
      ((k i=2 ∧ j i=4 ∧ carry j (i+1)=0 ∧ backCarry k (N+1) (i+1)=0) ∨
       (k i=4 ∧ j i=9 ∧ carry j (i+1)=1 ∧ backCarry k (N+1) (i+1)=1))) ∧
    (k i=4 ∧ j i=9 ∧ carry j (i+1)=1 ∧ backCarry k (N+1) (i+1)=1)  := by
  exact P196.Direct196Nongrowth.SevenFourMatchedTwoExclusion.four_nongrowing_one_back_matched_four m k j c b f N i h hm hk hj hc hb hi0 hNext hMGrow hKNG hJNG hCNG hBNG hMK hKJ hJC hCB hBF hLow hBack hK hMatched

#print axioms P196.Direct196Nongrowth.SevenFourMatchedTwoExclusion.four_nongrowing_one_back_matched_four
