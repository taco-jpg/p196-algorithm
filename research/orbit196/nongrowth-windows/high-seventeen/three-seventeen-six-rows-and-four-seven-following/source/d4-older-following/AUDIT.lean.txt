import P196.Direct196Nongrowth.SevenFourSevenOlderFollowing

set_option autoImplicit false
open DecimalDigits FoldedDecimal DecimalZeroGap

example
    (k j c b f : Nat → Nat) (W i : Nat)
    (hk : Admissible W k) (hj : Admissible W j)
    (hc : Admissible W c) (hb : Admissible W b)
    (hi : i<W)
    (hKNG : carry k W=0) (hJNG : carry j W=0)
    (hCNG : carry c W=0) (hBNG : carry b W=0)
    (hKJ : nextColumns k W i=j i) (hJC : nextColumns j W i=c i)
    (hCB : nextColumns c W i=b i) (hBF : nextColumns b W i=f i)
    (hLower : carry k i=1 ∧ carry j i=0 ∧ carry c i=0 ∧ carry b i=1)
    (hBack : backCarry k W i=0 ∧ backCarry j W i=1 ∧
      backCarry c W i=0 ∧ backCarry b W i=1)
    (hChoices : f i=2 ∨ f i=3 ∨ f i=11 ∨ f i=12) :
    carry k (i+1)=0 ∧ carry j (i+1)=1 ∧
    carry c (i+1)=0 ∧ carry b (i+1)=1 ∧
    ((f i=2 ∧ k i=5 ∧ j i=12 ∧ c i=5 ∧ b i=10 ∧
      backCarry k W (i+1)=1 ∧ backCarry j W (i+1)=1 ∧
      backCarry c W (i+1)=0 ∧ backCarry b W (i+1)=1) ∨
     (f i=3 ∧ k i=5 ∧ j i=12 ∧ c i=5 ∧ b i=11 ∧
      backCarry k W (i+1)=1 ∧ backCarry j W (i+1)=1 ∧
      backCarry c W (i+1)=1 ∧ backCarry b W (i+1)=0) ∨
     (f i=11 ∧ k i=6 ∧ j i=13 ∧ c i=7 ∧ b i=15 ∧
      backCarry k W (i+1)=0 ∧ backCarry j W (i+1)=1 ∧
      backCarry c W (i+1)=1 ∧ backCarry b W (i+1)=0) ∨
     (f i=12 ∧ k i=6 ∧ j i=13 ∧ c i=7 ∧ b i=15 ∧
      backCarry k W (i+1)=0 ∧ backCarry j W (i+1)=1 ∧
      backCarry c W (i+1)=1 ∧ backCarry b W (i+1)=1)) := by
  exact P196.Direct196Nongrowth.SevenFourSevenOlderFollowing.four_nongrowing_two_three_eleven_twelve_profiles k j c b f W i hk hj hc hb hi hKNG hJNG hCNG hBNG hKJ hJC hCB hBF hLower hBack hChoices

#print axioms P196.Direct196Nongrowth.SevenFourSevenOlderFollowing.four_nongrowing_two_three_eleven_twelve_profiles

example
    (m k : Nat → Nat) (N i : Nat)
    (hm : Admissible N m) (hRoom : 0<i ∧ i<N)
    (hGrow : carry m N=1) (hMK : nextColumns m N i=k i)
    (hPrevious : m (i-1)=9) (hLower : carry m i=0)
    (hPreviousBack : backCarry m N (i-1)=1)
    (hBack : backCarry m N i=1)
    (hChoices : k i=5 ∨ k i=6) :
    m i=k i+10 ∧ carry m (i+1)=1 ∧
    ((k i=5 ∧ m i=15) ∨ (k i=6 ∧ m i=16)) := by
  exact P196.Direct196Nongrowth.SevenFourSevenOlderFollowing.growing_nine_mixed_five_six_profile m k N i hm hRoom hGrow hMK hPrevious hLower hPreviousBack hBack hChoices

#print axioms P196.Direct196Nongrowth.SevenFourSevenOlderFollowing.growing_nine_mixed_five_six_profile

