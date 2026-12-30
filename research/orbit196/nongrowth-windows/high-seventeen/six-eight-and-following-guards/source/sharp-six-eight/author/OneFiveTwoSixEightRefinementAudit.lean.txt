import P196.Direct196Nongrowth.OneFiveTwoSixEightRefinement

set_option autoImplicit false
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

example
    (k j c b f : Nat → Nat) (L i : Nat)
    (hk : Admissible L k) (hj : Admissible L j) (hc : Admissible L c) (hb : Admissible L b)
    (hi : i<L)
    (hKNG : carry k L=0) (hJNG : carry j L=0)
    (hCNG : carry c L=0) (hBNG : carry b L=0)
    (hKJ : nextColumns k L i=j i) (hJC : nextColumns j L i=c i)
    (hCB : nextColumns c L i=b i) (hBF : nextColumns b L i=f i)
    (hKBound : k i≤9)
    (hLow : carry k i=1 ∧ carry j i=0 ∧ carry c i=0 ∧ carry b i=0)
    (hBack : backCarry k L i=0 ∧ backCarry j L i=1 ∧
      backCarry c L i=1 ∧ backCarry b L i=1) 
    (hF : f i=6 ∨ f i=7 ∨ f i=8)  : k i=8 ∧ carry k (i+1)=0 ∧ carry j (i+1)=1 ∧ carry c (i+1)=1 ∧
    ((f i=6 ∧ j i=18 ∧ c i=16 ∧ b i=13 ∧ carry b (i+1)=1 ∧ backCarry k L (i+1)=1 ∧ backCarry j L (i+1)=0 ∧ backCarry c L (i+1)=1 ∧ backCarry b L (i+1)=0) ∨
     (f i=7 ∧ j i=18 ∧ c i=16 ∧ b i=13 ∧ carry b (i+1)=1 ∧ backCarry k L (i+1)=1 ∧ backCarry j L (i+1)=0 ∧ backCarry c L (i+1)=1 ∧ backCarry b L (i+1)=1) ∨
     (f i=8 ∧ j i=18 ∧ c i=17 ∧ b i=14 ∧ carry b (i+1)=1 ∧ backCarry k L (i+1)=1 ∧ backCarry j L (i+1)=1 ∧ backCarry c L (i+1)=0 ∧ backCarry b L (i+1)=0)) := by
  exact P196.Direct196Nongrowth.OneFiveTwoSixEightRefinement.six_seven_eight_profiles k j c b f L i hk hj hc hb hi hKNG hJNG hCNG hBNG hKJ hJC hCB hBF hKBound hLow hBack hF

#print axioms P196.Direct196Nongrowth.OneFiveTwoSixEightRefinement.six_seven_eight_profiles

example
    (m k j c b f : Nat → Nat) (N i : Nat)
    (hm : Admissible N m) (hk : Admissible (N+1) k)
    (hj : Admissible (N+1) j) (hc : Admissible (N+1) c) (hb : Admissible (N+1) b)
    (hi0 : 0<i) (hRoom : i+1<N)
    (hMG : carry m N=1)
    (hKNG : carry k (N+1)=0) (hJNG : carry j (N+1)=0)
    (hCNG : carry c (N+1)=0) (hBNG : carry b (N+1)=0)
    (hMK : ∀ r, r<N → nextColumns m N r=k r)
    (hKJ : ∀ r, r<N+1 → nextColumns k (N+1) r=j r)
    (hJC : nextColumns j (N+1) i=c i) (hCB : nextColumns c (N+1) i=b i)
    (hBF : nextColumns b (N+1) i=f i)
    (hKBound : k i≤9)
    (hLow : carry k i=1 ∧ carry j i=0 ∧ carry c i=0 ∧ carry b i=0)
    (hBack : backCarry k (N+1) i=0 ∧ backCarry j (N+1) i=1 ∧
      backCarry c (N+1) i=1 ∧ backCarry b (N+1) i=1)
    (hMPrev : m (i-1)=9) (hMLPrev : carry m (i-1)=0)
    (hMBPrev : backCarry m N (i-1)=1)
    (hF : f i=6 ∨ f i=7 ∨ f i=8)  : m i=18 ∧ carry m i=0 ∧ carry m (i+1)=1 ∧ backCarry m N i=1 ∧
    8≤k (i+1) ∧ k i=8 ∧ carry k (i+1)=0 ∧ carry j (i+1)=1 ∧ carry c (i+1)=1 ∧
    backCarry k (N+1) (i+1)=1 ∧
    ((f i=6 ∧ j i=18 ∧ c i=16 ∧ b i=13 ∧ carry b (i+1)=1 ∧ backCarry k (N+1) (i+1)=1 ∧ backCarry j (N+1) (i+1)=0 ∧ backCarry c (N+1) (i+1)=1 ∧ backCarry b (N+1) (i+1)=0) ∨
     (f i=7 ∧ j i=18 ∧ c i=16 ∧ b i=13 ∧ carry b (i+1)=1 ∧ backCarry k (N+1) (i+1)=1 ∧ backCarry j (N+1) (i+1)=0 ∧ backCarry c (N+1) (i+1)=1 ∧ backCarry b (N+1) (i+1)=1) ∨
     (f i=8 ∧ j i=18 ∧ c i=17 ∧ b i=14 ∧ carry b (i+1)=1 ∧ backCarry k (N+1) (i+1)=1 ∧ backCarry j (N+1) (i+1)=1 ∧ backCarry c (N+1) (i+1)=0 ∧ backCarry b (N+1) (i+1)=0)) := by
  exact P196.Direct196Nongrowth.OneFiveTwoSixEightRefinement.six_seven_eight_older_profiles m k j c b f N i hm hk hj hc hb hi0 hRoom hMG hKNG hJNG hCNG hBNG hMK hKJ hJC hCB hBF hKBound hLow hBack hMPrev hMLPrev hMBPrev hF

#print axioms P196.Direct196Nongrowth.OneFiveTwoSixEightRefinement.six_seven_eight_older_profiles
