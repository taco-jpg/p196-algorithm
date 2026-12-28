import P196.Direct196Nongrowth.NongrowingOneBackMinimum
set_option autoImplicit false
set_option Elab.async false
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

theorem audit_nongrowing_one_back_minimum
    (k j c : Nat → Nat) (L i : Nat)
    (hk : Admissible L k) (hj : Admissible L j) (hc : Admissible L c)
    (hi : i<L)
    (hKNG : carry k L=0) (hJNG : carry j L=0)
    (hKJ : nextColumns k L i=j i) (hJC : nextColumns j L i=c i)
    (hLow : carry k i=1 ∧ carry j i=0)
    (hBackK : backCarry k L i=1)
    (hBackJC : backCarry j L i=1 ∨ backCarry c L i=1) :
    10≤k i := by
  exact P196.Direct196Nongrowth.NongrowingOneBackMinimum.nongrowing_one_back_minimum k j c L i hk hj hc hi hKNG hJNG hKJ hJC hLow hBackK hBackJC

#print axioms P196.Direct196Nongrowth.NongrowingOneBackMinimum.nongrowing_one_back_minimum
