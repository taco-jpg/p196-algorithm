import P196.Direct196Nongrowth.Prefix10695Ancestry

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hp : (4 ≤ (nextWidth q L) ∧ (nextColumns q L) 0 = 5 ∧ (nextColumns q L) 1 = 3 ∧ (nextColumns q L) 2 = 4 ∧ (nextColumns q L) 3 = 12)) :
    carry q L = 0 ∧ (4 ≤ L ∧ q 0 = 2 ∧ q 1 = 11 ∧ q 2 = 11 ∧ q 3 = 15) :=
  P196.Direct196Nongrowth.Prefix10695Ancestry.prefix_53412_inverse q L ha hp

example
    (n t : Nat) (hn : 0 < n) (ht : 3 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) :
    ¬ (4 ≤ L ∧ (columnSum d L) 0 = 5 ∧ (columnSum d L) 1 = 3 ∧ (columnSum d L) 2 = 4 ∧ (columnSum d L) 3 = 12) :=
  P196.Direct196Nongrowth.Prefix10695Ancestry.numeric_after_three_no_53412 n t hn ht d L hd

example (q : Nat → Nat) (W : Nat)
    (ha : Admissible W q)
    (hp : (4 ≤ (nextWidth q W) ∧ (nextColumns q W) 0 = 10 ∧ (nextColumns q W) 1 = 6 ∧ (nextColumns q W) 2 = 9 ∧ (nextColumns q W) 3 = 5)) :
    (7 ≤ W ∧ (nextWidth q W) = W ∧ carry q W = 0 ∧
  q 0 = 5 ∧ q 1 = 3 ∧ q 2 = 4 ∧ q 3 = 12 ∧
  carry q 1 = 0 ∧ carry q 2 = 0 ∧ carry q 3 = 0 ∧ carry q 4 = 1 ∧
  carry q (W-1) = 0 ∧ carry q (W-2) = 0 ∧
  carry q (W-3) = 1 ∧ carry q (W-4) = 1) ∨
      (7 ≤ W ∧ (nextWidth q W) = W+1 ∧ carry q W = 1 ∧
  q 0 = 9 ∧ q 1 = 16 ∧
  carry q 1 = 0 ∧ carry q 2 = 1 ∧ carry q (W-1) = 1 ∧
  ((q 2 = 2 ∧ carry q 3 = 0 ∧ carry q (W-2) = 0) ∨
   (q 2 = 11 ∧ carry q 3 = 1 ∧ carry q (W-2) = 1)) ∧
  ((q 3 = 3 ∧ carry q 4 = 0 ∧ carry q (W-3) = 0) ∨
   (q 3 = 12 ∧ carry q 4 = 1 ∧ carry q (W-3) = 1))) :=
  P196.Direct196Nongrowth.Prefix10695Ancestry.prefix_10695_inverse q W ha hp

example
    (n t : Nat) (hn : 0 < n) (ht : 4 ≤ t)
    (e d : Nat → Nat) (W L : Nat)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L)
    (hp : (4 ≤ L ∧ (columnSum d L) 0 = 10 ∧ (columnSum d L) 1 = 6 ∧ (columnSum d L) 2 = 9 ∧ (columnSum d L) 3 = 5)) :
    (7 ≤ W ∧ L = W+1 ∧ carry (columnSum e W) W = 1 ∧
  (columnSum e W) 0 = 9 ∧ (columnSum e W) 1 = 16 ∧
  carry (columnSum e W) 1 = 0 ∧ carry (columnSum e W) 2 = 1 ∧ carry (columnSum e W) (W-1) = 1 ∧
  (((columnSum e W) 2 = 2 ∧ carry (columnSum e W) 3 = 0 ∧ carry (columnSum e W) (W-2) = 0) ∨
   ((columnSum e W) 2 = 11 ∧ carry (columnSum e W) 3 = 1 ∧ carry (columnSum e W) (W-2) = 1)) ∧
  (((columnSum e W) 3 = 3 ∧ carry (columnSum e W) 4 = 0 ∧ carry (columnSum e W) (W-3) = 0) ∨
   ((columnSum e W) 3 = 12 ∧ carry (columnSum e W) 4 = 1 ∧ carry (columnSum e W) (W-3) = 1))) :=
  P196.Direct196Nongrowth.Prefix10695Ancestry.numeric_after_four_growth n t hn ht e d W L he hd hp

example
    (t : Nat) (e d : Nat → Nat) (W L : Nat)
    (he : Canonical (orbit 196 (t-1)) e W)
    (hd : Canonical (orbit 196 t) d L)
    (hp : (4 ≤ L ∧ (columnSum d L) 0 = 10 ∧ (columnSum d L) 1 = 6 ∧ (columnSum d L) 2 = 9 ∧ (columnSum d L) 3 = 5)) :
    (7 ≤ W ∧ L = W+1 ∧ carry (columnSum e W) W = 1 ∧
  (columnSum e W) 0 = 9 ∧ (columnSum e W) 1 = 16 ∧
  carry (columnSum e W) 1 = 0 ∧ carry (columnSum e W) 2 = 1 ∧ carry (columnSum e W) (W-1) = 1 ∧
  (((columnSum e W) 2 = 2 ∧ carry (columnSum e W) 3 = 0 ∧ carry (columnSum e W) (W-2) = 0) ∨
   ((columnSum e W) 2 = 11 ∧ carry (columnSum e W) 3 = 1 ∧ carry (columnSum e W) (W-2) = 1)) ∧
  (((columnSum e W) 3 = 3 ∧ carry (columnSum e W) 4 = 0 ∧ carry (columnSum e W) (W-3) = 0) ∨
   ((columnSum e W) 3 = 12 ∧ carry (columnSum e W) 4 = 1 ∧ carry (columnSum e W) (W-3) = 1))) :=
  P196.Direct196Nongrowth.Prefix10695Ancestry.actual196_growth t e d W L he hd hp

example
    (t : Nat) (a e d : Nat → Nat) (V W L : Nat)
    (ha : Canonical (orbit 196 (t-2)) a V)
    (he : Canonical (orbit 196 (t-1)) e W)
    (hd : Canonical (orbit 196 t) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 1) (h1 : columnSum d L 1 = 7)
    (h2 : columnSum d L 2 = 15) (h3 : columnSum d L 3 = 14) :
    (4 ≤ W ∧ L = W+1 ∧ carry (columnSum e W) W = 1 ∧
  (columnSum e W) 0 = 10 ∧ (columnSum e W) 1 = 6 ∧ (columnSum e W) 2 = 9 ∧ (columnSum e W) 3 + 9 = 14 ∧
  carry (columnSum e W) 1 = 1 ∧ carry (columnSum e W) 2 = 0 ∧ carry (columnSum e W) 3 = 0 ∧ carry (columnSum e W) 4 = 0 ∧
  carry (columnSum e W) (W-1) = 0 ∧ carry (columnSum e W) (W-2) = 0 ∧ carry (columnSum e W) (W-3) = 0) ∧
      columnSum e W 3 = 5 ∧
      (7 ≤ V ∧ W = V+1 ∧ carry (columnSum a V) V = 1 ∧
  (columnSum a V) 0 = 9 ∧ (columnSum a V) 1 = 16 ∧
  carry (columnSum a V) 1 = 0 ∧ carry (columnSum a V) 2 = 1 ∧ carry (columnSum a V) (V-1) = 1 ∧
  (((columnSum a V) 2 = 2 ∧ carry (columnSum a V) 3 = 0 ∧ carry (columnSum a V) (V-2) = 0) ∨
   ((columnSum a V) 2 = 11 ∧ carry (columnSum a V) 3 = 1 ∧ carry (columnSum a V) (V-2) = 1)) ∧
  (((columnSum a V) 3 = 3 ∧ carry (columnSum a V) 4 = 0 ∧ carry (columnSum a V) (V-3) = 0) ∨
   ((columnSum a V) 3 = 12 ∧ carry (columnSum a V) 4 = 1 ∧ carry (columnSum a V) (V-3) = 1))) ∧ L = V+2 :=
  P196.Direct196Nongrowth.Prefix10695Ancestry.actual196_fourteen_history t a e d V W L ha he hd hL h0 h1 h2 h3

#print axioms P196.Direct196Nongrowth.Prefix10695Ancestry.prefix_53412_inverse
#print axioms P196.Direct196Nongrowth.Prefix10695Ancestry.numeric_after_three_no_53412
#print axioms P196.Direct196Nongrowth.Prefix10695Ancestry.prefix_10695_inverse
#print axioms P196.Direct196Nongrowth.Prefix10695Ancestry.numeric_after_four_growth
#print axioms P196.Direct196Nongrowth.Prefix10695Ancestry.actual196_growth
#print axioms P196.Direct196Nongrowth.Prefix10695Ancestry.actual196_fourteen_history
