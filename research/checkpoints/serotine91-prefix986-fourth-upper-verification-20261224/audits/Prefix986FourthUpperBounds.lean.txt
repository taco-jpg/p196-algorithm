import P196.Direct196Nongrowth.Prefix986FourthUpperBounds

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false

example
    (q : Nat → Nat) (W : Nat) (ha : Admissible W q) (hW : 4 ≤ W)
    (hz : carry q W = 0)
    (h0 : nextColumns q W 0 = 9) (h1 : nextColumns q W 1 = 8)
    (h2 : nextColumns q W 2 = 6) :
    nextColumns q W 3 ≤ 17 :=
  P196.Direct196Nongrowth.Prefix986FourthUpperBounds.output_fourth_upper q W ha hW hz h0 h1 h2

example
    (n : Nat) (c b : Nat → Nat) (Y X : Nat)
    (hc : Canonical n c Y) (hb : Canonical (step n) b X)
    (hX : 4 ≤ X) (hz : carry (columnSum c Y) Y = 0)
    (h0 : columnSum b X 0 = 9) (h1 : columnSum b X 1 = 8)
    (h2 : columnSum b X 2 = 6) :
    columnSum b X 3 ≤ 17 :=
  P196.Direct196Nongrowth.Prefix986FourthUpperBounds.canonical_fourth_upper n c b Y X hc hb hX hz h0 h1 h2

#print axioms P196.Direct196Nongrowth.Prefix986FourthUpperBounds.output_fourth_upper
#print axioms P196.Direct196Nongrowth.Prefix986FourthUpperBounds.canonical_fourth_upper
