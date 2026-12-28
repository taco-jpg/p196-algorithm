import P196.Direct196Nongrowth.GrowingLeadingColumns

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

example
    (f a : Nat → Nat) (L : Nat)
    (hf : Admissible L f) (ha : Admissible (L+1) a)
    (hFG : carry f L=1) (hAG : carry a (L+1)=1)
    (hFA : ∀ j, j<L → nextColumns f L j=a j) :
    (f 0=9 ∧ a 0=10 ∧ carry f 1=0) ∨
    (f 0=18 ∧ a 0=9 ∧ carry f 1=1) :=
  P196.Direct196Nongrowth.GrowingLeadingColumns.two_growing_leading_columns
    f a L hf ha hFG hAG hFA

example
    (f a e : Nat → Nat) (L : Nat)
    (hf : Admissible L f) (ha : Admissible (L+1) a)
    (he : Admissible (L+2) e)
    (hFG : carry f L=1) (hAG : carry a (L+1)=1)
    (hEG : carry e (L+2)=1)
    (hFA : ∀ j, j<L → nextColumns f L j=a j)
    (hAE : ∀ j, j<L+1 → nextColumns a (L+1) j=e j) :
    f 0=18 ∧ a 0=9 ∧ e 0=10 ∧
    carry f 1=1 ∧ carry a 1=0 ∧ carry e 1=1 :=
  P196.Direct196Nongrowth.GrowingLeadingColumns.three_growing_leading_columns
    f a e L hf ha he hFG hAG hEG hFA hAE

#print axioms P196.Direct196Nongrowth.GrowingLeadingColumns.two_growing_leading_columns
#print axioms P196.Direct196Nongrowth.GrowingLeadingColumns.three_growing_leading_columns
