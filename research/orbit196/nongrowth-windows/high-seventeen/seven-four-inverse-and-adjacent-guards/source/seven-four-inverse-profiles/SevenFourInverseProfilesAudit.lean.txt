import P196.Direct196Nongrowth.SevenFourInverseProfiles

set_option autoImplicit false
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

example
    (f a e d : Nat → Nat) (N i : Nat)
    (hf : Admissible N f) (ha : Admissible (N+1) a) (he : Admissible (N+2) e)
    (hi0 : 0<i) (hi : i<N)
    (hFG : carry f N=1) (hAG : carry a (N+1)=1) (hEG : carry e (N+2)=1)
    (hFA : nextColumns f N i=a i) (hAE : nextColumns a (N+1) i=e i)
    (hED : nextColumns e (N+2) i=d i)
    (hPrev : f (i-1)=7 ∧ a (i-1)=8 ∧ e (i-1)=11)
    (hLow : carry f i=0 ∧ carry a i=0 ∧ carry e i=1)
    (hBackPrev : backCarry f N (i-1)=0 ∧ backCarry a (N+1) (i-1)=0 ∧
      backCarry e (N+2) (i-1)=1)
    (hD : d i=9) :
    e i=16 ∧ carry e (i+1)=1 ∧ backCarry e (N+2) i=1 ∧
    ((a i=8 ∧ carry a (i+1)=0 ∧ backCarry a (N+1) i=0) ∨
      (a i=17 ∧ carry a (i+1)=1 ∧ backCarry a (N+1) i=1)) ∧
    ((f i=1 ∧ a i=8 ∧ carry f (i+1)=0 ∧ backCarry f N i=0) ∨
      (f i=9 ∧ a i=17 ∧ carry f (i+1)=0 ∧ backCarry f N i=1 ∧ backCarry f N (i+1)=1) ∨
      (f i=10 ∧ a i=8 ∧ carry f (i+1)=1 ∧ backCarry f N i=1))  := by
  exact P196.Direct196Nongrowth.SevenFourInverseProfiles.three_growing_seven_nine_inverse f a e d N i hf ha he hi0 hi hFG hAG hEG hFA hAE hED hPrev hLow hBackPrev hD

#print axioms P196.Direct196Nongrowth.SevenFourInverseProfiles.three_growing_seven_nine_inverse

example
    (k j c b f : Nat → Nat) (N i : Nat)
    (hk : Admissible N k) (hj : Admissible N j)
    (hc : Admissible N c) (hb : Admissible N b)
    (hi : i<N)
    (hKNG : carry k N=0) (hJNG : carry j N=0)
    (hCNG : carry c N=0) (hBNG : carry b N=0)
    (hKJ : nextColumns k N i=j i) (hJC : nextColumns j N i=c i)
    (hCB : nextColumns c N i=b i) (hBF : nextColumns b N i=f i)
    (hLow : carry k i=0 ∧ carry j i=1 ∧ carry c i=1 ∧ carry b i=1)
    (hBack : backCarry k N i=1 ∧ backCarry j N i=0 ∧
      backCarry c N i=1 ∧ backCarry b N i=1)
    (hF : f i=1 ∨ f i=9 ∨ f i=10) :
    k i=13 ∧ carry k (i+1)=1 ∧ carry j (i+1)=0 ∧
    carry c (i+1)=1 ∧ carry b (i+1)=1 ∧
    backCarry j N (i+1)=1 ∧ backCarry c N (i+1)=1 ∧
    ((f i=1 ∧ j i=6 ∧ c i=14 ∧ b i=10 ∧
        backCarry k N (i+1)=0 ∧ backCarry b N (i+1)=0) ∨
     (f i=9 ∧ j i=7 ∧ c i=16 ∧ b i=14 ∧
        backCarry k N (i+1)=1 ∧ backCarry b N (i+1)=0) ∨
     (f i=10 ∧ j i=7 ∧ c i=16 ∧ b i=14 ∧
        backCarry k N (i+1)=1 ∧ backCarry b N (i+1)=1))  := by
  exact P196.Direct196Nongrowth.SevenFourInverseProfiles.four_nongrowing_seven_inverse k j c b f N i hk hj hc hb hi hKNG hJNG hCNG hBNG hKJ hJC hCB hBF hLow hBack hF

#print axioms P196.Direct196Nongrowth.SevenFourInverseProfiles.four_nongrowing_seven_inverse

example
    (m k : Nat → Nat) (N i : Nat)
    (hm : Admissible N m) (hi0 : 0<i) (hi : i<N)
    (hMG : carry m N=1) (hMK : nextColumns m N i=k i)
    (hMPrev : m (i-1)=18) (hMLow : carry m i=1)
    (hMBackPrev : backCarry m N (i-1)=1) (hK : k i=13) :
    (m i=4 ∧ carry m (i+1)=0 ∧ backCarry m N i=0) ∨
    (m i=13 ∧ carry m (i+1)=1 ∧ backCarry m N i=1)  := by
  exact P196.Direct196Nongrowth.SevenFourInverseProfiles.eighteen_thirteen_matched_predecessor m k N i hm hi0 hi hMG hMK hMPrev hMLow hMBackPrev hK

#print axioms P196.Direct196Nongrowth.SevenFourInverseProfiles.eighteen_thirteen_matched_predecessor

