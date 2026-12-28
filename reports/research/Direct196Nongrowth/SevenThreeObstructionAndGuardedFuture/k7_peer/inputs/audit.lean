import P196.Direct196Nongrowth.SevenCorridorOlderInverse

set_option autoImplicit false
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

example
    (k j c b f : Nat → Nat) (N i : Nat)
    (hk : Admissible N k) (hj : Admissible N j)
    (hc : Admissible N c) (hb : Admissible N b)
    (hi : i<N)
    (hKNG : carry k N=0) (hJNG : carry j N=0)
    (hCNG : carry c N=0) (hBNG : carry b N=0)
    (hKJ : nextColumns k N i=j i)
    (hJC : nextColumns j N i=c i)
    (hCB : nextColumns c N i=b i)
    (hBF : nextColumns b N i=f i)
    (hLow : carry k i=1 ∧ carry j i=0 ∧ carry c i=1 ∧ carry b i=1)
    (hBack : backCarry k N i=0 ∧ backCarry j N i=1 ∧ backCarry c N i=1 ∧ backCarry b N i=0)
    (hF : (3≤f i ∧ f i≤5) ∨ (12≤f i ∧ f i≤14)) :
    k i=7 ∧ (j i=15 ∨ j i=16) ∧ (c i=10 ∨ c i=12) ∧
    (b i=1 ∨ b i=2 ∨ b i=5 ∨ b i=6) ∧
    carry k (i+1)=0 ∧ carry j (i+1)=1 ∧
    carry c (i+1)=1 ∧ carry b (i+1)=0 ∧
    j i=15+backCarry k N (i+1) ∧ backCarry j N (i+1)=0 ∧
    c i+20=2*j i ∧ b i+19=2*c i+backCarry c N (i+1) ∧
    f i=2*b i+1+backCarry b N (i+1)  := by
  exact P196.Direct196Nongrowth.SevenCorridorOlderInverse.four_nongrowing_six_value_corridor_inverse k j c b f N i hk hj hc hb hi hKNG hJNG hCNG hBNG hKJ hJC hCB hBF hLow hBack hF

#print axioms P196.Direct196Nongrowth.SevenCorridorOlderInverse.four_nongrowing_six_value_corridor_inverse
