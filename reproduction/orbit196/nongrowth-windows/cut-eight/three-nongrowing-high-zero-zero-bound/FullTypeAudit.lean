import P196.Orbit196.NongrowthWindows.CutEight.ThreeNongrowingHighZeroZeroBound

set_option autoImplicit false
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

example
    (k j c b : Nat → Nat) (L i : Nat)
    (hk : Admissible L k) (hj : Admissible L j) (hc : Admissible L c)
    (hi : i<L)
    (hKNG : carry k L=0) (hJNG : carry j L=0) (hCNG : carry c L=0)
    (hKJ : nextColumns k L i=j i)
    (hJC : nextColumns j L i=c i)
    (hCB : nextColumns c L i=b i)
    (hKBound : k i≤10)
    (hLow : carry k i=0 ∧ carry j i=0 ∧ carry c i=1)
    (hBack : backCarry k L i=1 ∧ backCarry j L i=0 ∧ backCarry c L i=0)  : k i=10 ∧ j i≤1 ∧ c i≤3 ∧ b i≤8 := by
  exact P196.Direct196Nongrowth.ThreeNongrowingHighZeroZeroBound.three_nongrowing_high_zero_zero_bound k j c b L i hk hj hc hi hKNG hJNG hCNG hKJ hJC hCB hKBound hLow hBack

#print axioms P196.Direct196Nongrowth.ThreeNongrowingHighZeroZeroBound.three_nongrowing_high_zero_zero_bound
