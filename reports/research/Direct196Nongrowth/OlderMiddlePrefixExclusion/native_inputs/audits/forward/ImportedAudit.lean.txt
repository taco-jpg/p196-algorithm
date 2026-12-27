import P196.Direct196Nongrowth.NongrowingSixThirteenPrefix

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open DecimalDigits FoldedDecimal

example
    (h : Nat → Nat) (W : Nat) (hh : Admissible W h)
    (hW : 6≤W) (hNG : carry h W=0)
    (hThird : h 3=16) (hFourth : h 4=6)
    (hNext : nextColumns h W 4=13) :
    h 5≤9 ∧ carry h (W-5)=0 ∧ carry h 4=1 := by
  exact P196.Direct196Nongrowth.NongrowingSixThirteenPrefix.nongrowing_six_to_thirteen_forces_next_upper_nine h W hh hW hNG hThird hFourth hNext

#print axioms P196.Direct196Nongrowth.NongrowingSixThirteenPrefix.nongrowing_six_to_thirteen_forces_next_upper_nine

example
    (h : Nat → Nat) (W : Nat) (hh : Admissible W h)
    (hW : 6≤W) (hNG : carry h W=0)
    (hThird : h 3=16) (hFourth : h 4=6)
    (hFifth : h 5=18) :
    nextColumns h W 4=14 := by
  exact P196.Direct196Nongrowth.NongrowingSixThirteenPrefix.nongrowing_six_with_eighteen_forces_fourteen h W hh hW hNG hThird hFourth hFifth

#print axioms P196.Direct196Nongrowth.NongrowingSixThirteenPrefix.nongrowing_six_with_eighteen_forces_fourteen
