import P196.Direct196Nongrowth.Prefix2518Exclusion

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false

example
    (q : Nat → Nat) (W : Nat) (ha : Admissible W q) (hW : 3 ≤ W)
    (h0 : nextColumns q W 0 = 2) (h1 : nextColumns q W 1 = 5)
    (h2 : nextColumns q W 2 = 18) : False :=
  P196.Direct196Nongrowth.Prefix2518Exclusion.output_no_two_five_eighteen q W ha hW h0 h1 h2

example
    (n : Nat) (a d : Nat → Nat) (W L : Nat)
    (ha : Canonical n a W) (hd : Canonical (step n) d L) (hL : 3 ≤ L)
    (h0 : columnSum d L 0 = 2) (h1 : columnSum d L 1 = 5)
    (h2 : columnSum d L 2 = 18) : False :=
  P196.Direct196Nongrowth.Prefix2518Exclusion.canonical_no_two_five_eighteen n a d W L ha hd hL h0 h1 h2

example
    (n t : Nat) (hn : 0 < n) (ht : 1 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L) (hL : 3 ≤ L)
    (h0 : columnSum d L 0 = 2) (h1 : columnSum d L 1 = 5)
    (h2 : columnSum d L 2 = 18) : False :=
  P196.Direct196Nongrowth.Prefix2518Exclusion.numeric_after_one_no_two_five_eighteen n t hn ht d L hd hL h0 h1 h2

example
    (q : Nat → Nat) (W : Nat) (ha : Admissible W q) (hW : 4 ≤ W)
    (h0 : nextColumns q W 0 = 4) (h1 : nextColumns q W 1 = 11)
    (h2 : nextColumns q W 2 = 17)
    (h3 : nextColumns q W 3 = 16 ∨ nextColumns q W 3 = 18) :
    carry q W = 0 ∧ q 0 = 2 ∧ q 1 = 5 ∧ q 2 = 18 ∧
      carry q 1 = 0 ∧ carry q 2 = 0 ∧ carry q 3 = 1 ∧
      carry q (W-1) = 0 ∧ carry q (W-2) = 1 ∧ carry q (W-3) = 1 :=
  P196.Direct196Nongrowth.Prefix2518Exclusion.output_four_eleven_seventeen_inverse q W ha hW h0 h1 h2 h3

example
    (n t : Nat) (hn : 0 < n) (ht : 2 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 4) (h1 : columnSum d L 1 = 11)
    (h2 : columnSum d L 2 = 17)
    (h3 : columnSum d L 3 = 16 ∨ columnSum d L 3 = 18) : False :=
  P196.Direct196Nongrowth.Prefix2518Exclusion.numeric_after_two_no_four_eleven_seventeen n t hn ht d L hd hL h0 h1 h2 h3

#print axioms P196.Direct196Nongrowth.Prefix2518Exclusion.output_no_two_five_eighteen
#print axioms P196.Direct196Nongrowth.Prefix2518Exclusion.canonical_no_two_five_eighteen
#print axioms P196.Direct196Nongrowth.Prefix2518Exclusion.numeric_after_one_no_two_five_eighteen
#print axioms P196.Direct196Nongrowth.Prefix2518Exclusion.output_four_eleven_seventeen_inverse
#print axioms P196.Direct196Nongrowth.Prefix2518Exclusion.numeric_after_two_no_four_eleven_seventeen
