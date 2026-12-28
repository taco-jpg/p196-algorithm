import P196.Direct196Nongrowth.SevenFourForwardContinuation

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
    (hLow : carry k i=0 ∧ carry j i=1 ∧ carry c i=1 ∧ carry b i=0)
    (hBack : backCarry k N i=0 ∧ backCarry j N i=0 ∧ backCarry c N i=0 ∧ backCarry b N i=1)
    (hK : 2≤k i) :
    c i=9 ∧ b i=9 ∧ f i=9 ∧
    carry k (i+1)=0 ∧ carry c (i+1)=1 ∧ carry b (i+1)=0 ∧
    backCarry j N (i+1)=0 ∧ backCarry c N (i+1)=0 ∧ backCarry b N (i+1)=1 ∧
    ((k i=2 ∧ j i=4 ∧ carry j (i+1)=0 ∧ backCarry k N (i+1)=0) ∨
     (k i=4 ∧ j i=9 ∧ carry j (i+1)=1 ∧ backCarry k N (i+1)=1)) := by
  exact P196.Direct196Nongrowth.SevenFourForwardContinuation.four_nongrowing_one_back_nine k j c b f N i hk hj hc hb hi hKNG hJNG hCNG hBNG hKJ hJC hCB hBF hLow hBack hK

#print axioms P196.Direct196Nongrowth.SevenFourForwardContinuation.four_nongrowing_one_back_nine

example
    (f a e d : Nat → Nat) (N i : Nat)
    (hf : Admissible N f) (ha : Admissible (N+1) a)
    (he : Admissible (N+2) e)
    (hi0 : 0<i) (hi : i<N)
    (hFG : carry f N=1) (hAG : carry a (N+1)=1)
    (hEG : carry e (N+2)=1)
    (hFA : nextColumns f N i=a i)
    (hAE : nextColumns a (N+1) i=e i)
    (hED : nextColumns e (N+2) i=d i)
    (hPrev : f (i-1)=4 ∧ a (i-1)=5 ∧ e (i-1)=13)
    (hLow : carry f i=0 ∧ carry a i=0 ∧ carry e i=1)
    (hBackPrev : backCarry f N (i-1)=0 ∧ backCarry a (N+1) (i-1)=0 ∧ backCarry e (N+2) (i-1)=1)
    (hF : f i=9) :
    carry f (i+1)=0 ∧ backCarry a (N+1) i=1 ∧
    carry a (i+1)=1 ∧ carry e (i+1)=1 ∧
    a i=13+backCarry f N i ∧ e i+4=a i ∧
    backCarry f N i=backCarry f N (i+1) ∧
    ((a i=13 ∧ e i=9 ∧ d i=3 ∧ backCarry f N i=0 ∧
        backCarry e (N+2) i=0 ∧ backCarry e (N+2) (i+1)=0) ∨
     (a i=13 ∧ e i=9 ∧ d i=4 ∧ backCarry f N i=0 ∧
        backCarry e (N+2) i=1 ∧ backCarry e (N+2) (i+1)=1) ∨
     (a i=14 ∧ e i=10 ∧ d i=5 ∧ backCarry f N i=1 ∧
        backCarry e (N+2) i=1)) := by
  exact P196.Direct196Nongrowth.SevenFourForwardContinuation.three_growing_four_five_thirteen_corridor f a e d N i hf ha he hi0 hi hFG hAG hEG hFA hAE hED hPrev hLow hBackPrev hF

#print axioms P196.Direct196Nongrowth.SevenFourForwardContinuation.three_growing_four_five_thirteen_corridor

example
    (q w : Nat → Nat) (L i h : Nat)
    (hq : Admissible L q)
    (hRoom : 0<i ∧ i<L)
    (hGrow : carry q L=1)
    (hMap : nextColumns q L i=w i)
    (hMatched : q (i-1)=3+9*h ∧ carry q i=h ∧ backCarry q L (i-1)=h)
    (hOutput : w i=2) :
    h=1 ∧ q i=9 ∧ carry q (i+1)=1 ∧
    backCarry q L i=0 ∧ backCarry q L (i+1)=0 := by
  exact P196.Direct196Nongrowth.SevenFourForwardContinuation.growing_matched_three_output_two_inverse q w L i h hq hRoom hGrow hMap hMatched hOutput

#print axioms P196.Direct196Nongrowth.SevenFourForwardContinuation.growing_matched_three_output_two_inverse

