import P196.Direct196Nongrowth.GrowingMatchedOneEleven

set_option autoImplicit false
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

example
    (q : Nat → Nat) (L i h : Nat)
    (hq : Admissible L q)
    (hRoom : 0<i ∧ i<L)
    (hGrow : carry q L=1)
    (hMatched : q (i-1)=1+9*h ∧ carry q i=h ∧
      backCarry q L (i-1)=h)
    (hOutput : nextColumns q L i=11) :
    h=0 ∧ q i=9 ∧ carry q i=0 ∧ carry q (i+1)=0 ∧
    backCarry q L i=1 ∧ backCarry q L (i+1)=1 := by
  exact P196.Direct196Nongrowth.GrowingMatchedOneEleven.growing_matched_one_eleven_frame q L i h hq hRoom hGrow hMatched hOutput

#print axioms P196.Direct196Nongrowth.GrowingMatchedOneEleven.growing_matched_one_eleven_frame
