import P196.Direct196Nongrowth.PrefixOneFourFourthLowerBounds

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false

example
    (q : Nat → Nat) (W v : Nat) (ha : Admissible W q)
    (hN : 4 ≤ nextWidth q W)
    (h0 : nextColumns q W 0 = 1) (h1 : nextColumns q W 1 = 4)
    (h2 : nextColumns q W 2 = v) (hv0 : 10 ≤ v) (hv1 : v ≤ 11) :
    v ≤ nextColumns q W 3 + 4 :=
  P196.Direct196Nongrowth.PrefixOneFourFourthLowerBounds.output_fourth_lower q W v ha hN h0 h1 h2 hv0 hv1

example
    (n : Nat) (e d : Nat → Nat) (W L v : Nat)
    (he : Canonical n e W) (hd : Canonical (step n) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 1) (h1 : columnSum d L 1 = 4)
    (h2 : columnSum d L 2 = v) (hv0 : 10 ≤ v) (hv1 : v ≤ 11) :
    v ≤ columnSum d L 3 + 4 :=
  P196.Direct196Nongrowth.PrefixOneFourFourthLowerBounds.canonical_fourth_lower n e d W L v he hd hL h0 h1 h2 hv0 hv1

example
    (n t v : Nat) (hn : 0 < n) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 1) (h1 : columnSum d L 1 = 4)
    (h2 : columnSum d L 2 = v) (hv0 : 10 ≤ v) (hv1 : v ≤ 11) :
    v ≤ columnSum d L 3 + 4 :=
  P196.Direct196Nongrowth.PrefixOneFourFourthLowerBounds.numeric_after_one_fourth_lower n t v hn ht d L hd hL h0 h1 h2 hv0 hv1

#print axioms P196.Direct196Nongrowth.PrefixOneFourFourthLowerBounds.output_fourth_lower
#print axioms P196.Direct196Nongrowth.PrefixOneFourFourthLowerBounds.canonical_fourth_lower
#print axioms P196.Direct196Nongrowth.PrefixOneFourFourthLowerBounds.numeric_after_one_fourth_lower
