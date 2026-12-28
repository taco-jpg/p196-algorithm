import P196.Direct196Nongrowth.GrowingMatchedOneElevenScalar

set_option autoImplicit false

example (v b bn n h o : Nat)
    (hv : v≤18) (hb : b≤1) (hbn : bn≤1)
    (hBackLow : 10*b≤v+bn) (_hBackHigh : v+bn≤10*b+9)
    (hGrow : 11+10*n=v+1+b) (hColumn : o+10*n=v+h)
    (hOutput : o≤9) :
    h=0 ∧ v=9 ∧ n=0 ∧ b=1 ∧ bn=1 := by
  exact P196.Direct196Nongrowth.GrowingMatchedOneElevenScalar.one_eleven_scalar v b bn n h o hv hb hbn hBackLow _hBackHigh hGrow hColumn hOutput

#print axioms P196.Direct196Nongrowth.GrowingMatchedOneElevenScalar.one_eleven_scalar
