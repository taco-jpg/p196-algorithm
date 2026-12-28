import P196.Direct196Nongrowth.GrowingMatchedOffset

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap

example (q : Nat → Nat) (L i base c h : Nat)
    (hq : Admissible L q)
    (hRoom : 0<i ∧ i<L)
    (hGrow : carry q L=1)
    (hPrevious : q (i-1)=base+9*h)
    (hLow : carry q i=h)
    (hBackPrevious : backCarry q L (i-1)=h)
    (hNext : nextColumns q L i=base+c)
    (hOffset : 1≤c ∧ c≤8) :
    q i=c+9*backCarry q L i ∧
    carry q (i+1)=backCarry q L i := by
  exact P196.Direct196Nongrowth.GrowingMatchedOffset.physical_matched_growing_offset q L i base c h hq hRoom hGrow hPrevious hLow hBackPrevious hNext hOffset

#print axioms P196.Direct196Nongrowth.GrowingMatchedOffset.physical_matched_growing_offset
