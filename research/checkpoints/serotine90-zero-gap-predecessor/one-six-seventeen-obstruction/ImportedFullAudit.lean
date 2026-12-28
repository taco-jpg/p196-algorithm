import P196.Direct196Nongrowth.OneSixSeventeenObstruction

open DecimalDigits FoldedDecimal Lychrel196 DecimalPrefixObstruction

example (q : Nat → Nat) (L : Nat) (ha : Admissible L q) :
    ¬ Prefix (nextColumns q L) (nextWidth q L) 1 6 17 :=
  P196.Direct196Nongrowth.OneSixSeventeenObstruction.no_output_prefix_one_six_seventeen
    q L ha

example (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (hp : Prefix (nextColumns q L) (nextWidth q L) 1 6 17) : False :=
  P196.Direct196Nongrowth.OneSixSeventeenObstruction.no_output_prefix_one_six_seventeen
    q L ha hp

example (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (hp : Prefix (nextColumns q L) (nextWidth q L) 2 13 15) :
    carry q L = 0 ∧ Prefix q L 1 6 17 :=
  P196.Direct196Nongrowth.OneSixSeventeenObstruction.prefix_two_thirteen_fifteen_inverse
    q L ha hp

example (n t : Nat) (hn : 0 < n) (ht : 2 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hp : Prefix (columnSum d L) L 2 13 15) : False :=
  P196.Direct196Nongrowth.OneSixSeventeenObstruction.numeric_no_prefix_two_thirteen_fifteen
    n t hn ht d L hd hp

#print axioms P196.Direct196Nongrowth.OneSixSeventeenObstruction.no_output_prefix_one_six_seventeen
#print axioms P196.Direct196Nongrowth.OneSixSeventeenObstruction.prefix_two_thirteen_fifteen_inverse
#print axioms P196.Direct196Nongrowth.OneSixSeventeenObstruction.numeric_no_prefix_two_thirteen_fifteen
