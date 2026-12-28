import P196.Direct196Nongrowth.FourNongrowingFourteenHighPorts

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
    (hBack : backCarry k N i=1 ∧ backCarry j N i=1 ∧ backCarry c N i=1)
    (hK : k i≤14) :
    k i=14 ∧ j i=9 ∧ c i=9 ∧ b i=0 ∧
    carry k (i+1)=1 ∧ carry j (i+1)=0 ∧
    carry c (i+1)=1 ∧ carry b (i+1)=0 ∧
    backCarry k N (i+1)=0 ∧ backCarry j N (i+1)=1 ∧
    backCarry c N (i+1)=1 ∧ backCarry b N i=0 ∧
    ((f i=1 ∧ backCarry b N (i+1)=0) ∨
     (f i=2 ∧ backCarry b N (i+1)=1))  := by
  exact P196.Direct196Nongrowth.FourNongrowingFourteenHighPorts.four_nongrowing_fourteen_high_ports k j c b f N i hk hj hc hb hi hKNG hJNG hCNG hBNG hKJ hJC hCB hBF hLow hBack hK

#print axioms P196.Direct196Nongrowth.FourNongrowingFourteenHighPorts.four_nongrowing_fourteen_high_ports
