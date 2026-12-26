import P196.Direct196Nongrowth.ElevenFiveFourZeroPreviousQColumnFilter
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (q : Nat → Nat) (L r : Nat)
    (hq : Admissible L q) (hr0 : 0<r) (hrL : r<L)
    (hQg : carry q L=1)
    (hS0 : carry (nextColumns q L) (L+1)=0)
    (hZ0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hPrevious : q (r-1)=0) (hQL : carry q r=0)
    (hPreviousBack : carry q (L-(r-1))=0)
    (hSL : carry (nextColumns q L) r=0)
    (hZL : carry (nextColumns (nextColumns q L) (L+1)) r=1)
    (hQBound : q r≤12)
    (hSmall : nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) r≤9) :
    q r=0 ∨ q r=1 ∨ q r=2 ∨ q r=4 ∨ q r=5 ∨
      q r=6 ∨ q r=7 ∨ q r=9 ∨ q r=10 ∨ q r=11 :=
  P196.Direct196Nongrowth.ElevenFiveFourZeroPreviousQColumnFilter.physical_zero_previous_q_column_filter
    q L r hq hr0 hrL hQg hS0 hZ0 hPrevious hQL hPreviousBack hSL hZL hQBound hSmall

#print axioms P196.Direct196Nongrowth.ElevenFiveFourZeroPreviousQColumnFilter.physical_zero_previous_q_column_filter
