import P196.Direct196Nongrowth.ThreeFiveSixFourteenFifteenOlder
set_option autoImplicit false
set_option Elab.async false
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

theorem audit_four_nongrowing_five_six_fourteen_fifteen_profiles
    (k j c b f : Nat → Nat) (W i : Nat)
    (hk : Admissible W k) (hj : Admissible W j)
    (hc : Admissible W c) (hb : Admissible W b)
    (hi : i<W)
    (hKNG : carry k W=0) (hJNG : carry j W=0)
    (hCNG : carry c W=0) (hBNG : carry b W=0)
    (hKJ : nextColumns k W i=j i) (hJC : nextColumns j W i=c i)
    (hCB : nextColumns c W i=b i) (hBF : nextColumns b W i=f i)
    (hLower : carry k i=1 ∧ carry j i=0 ∧ carry c i=0 ∧ carry b i=1)
    (hBack : backCarry k W i=0 ∧ backCarry j W i=0 ∧
      backCarry c W i=0 ∧ backCarry b W i=1)
    (hChoices : f i=5 ∨ f i=6 ∨ f i=14 ∨ f i=15) :
    carry k (i+1)=0 ∧ carry j (i+1)=0 ∧
    carry c (i+1)=0 ∧ carry b (i+1)=1 ∧ k i=1 ∧
    ((f i=5 ∧ j i=3 ∧ c i=6 ∧ b i=12 ∧
      backCarry k W (i+1)=0 ∧ backCarry j W (i+1)=0 ∧
      backCarry c W (i+1)=0 ∧ backCarry b W (i+1)=0) ∨
     (f i=6 ∧ j i=3 ∧ c i=6 ∧ b i=12 ∧
      backCarry k W (i+1)=0 ∧ backCarry j W (i+1)=0 ∧
      backCarry c W (i+1)=0 ∧ backCarry b W (i+1)=1) ∨
     (f i=14 ∧ j i=4 ∧ c i=8 ∧ b i=16 ∧
      backCarry k W (i+1)=1 ∧ backCarry j W (i+1)=0 ∧
      backCarry c W (i+1)=0 ∧ backCarry b W (i+1)=1) ∨
     (f i=15 ∧ j i=4 ∧ c i=8 ∧ b i=17 ∧
      backCarry k W (i+1)=1 ∧ backCarry j W (i+1)=0 ∧
      backCarry c W (i+1)=1 ∧ backCarry b W (i+1)=0))  := by
  exact P196.Direct196Nongrowth.ThreeFiveSixFourteenFifteenOlder.four_nongrowing_five_six_fourteen_fifteen_profiles k j c b f W i hk hj hc hb hi hKNG hJNG hCNG hBNG hKJ hJC hCB hBF hLower hBack hChoices

#print axioms P196.Direct196Nongrowth.ThreeFiveSixFourteenFifteenOlder.four_nongrowing_five_six_fourteen_fifteen_profiles

theorem audit_growing_nine_mixed_small_profile
    (m k : Nat → Nat) (N i : Nat)
    (hm : Admissible N m) (hRoom : 0<i ∧ i<N)
    (hGrow : carry m N=1) (hMK : nextColumns m N i=k i)
    (hPrevious : m (i-1)=9) (hLower : carry m i=0)
    (hPreviousBack : backCarry m N (i-1)=1)
    (hBack : backCarry m N i=1)
    (hSmall : k i≤8) :
    m i=k i+10 ∧ carry m (i+1)=1  := by
  exact P196.Direct196Nongrowth.ThreeFiveSixFourteenFifteenOlder.growing_nine_mixed_small_profile m k N i hm hRoom hGrow hMK hPrevious hLower hPreviousBack hBack hSmall

#print axioms P196.Direct196Nongrowth.ThreeFiveSixFourteenFifteenOlder.growing_nine_mixed_small_profile
