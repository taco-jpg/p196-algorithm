import P196.Direct196Nongrowth.FourteenAncestorThirdGrowth

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false

example
    (n t r : Nat) (hn : 0 < n) (ht : 3 ≤ t) (hr : r ≤ 1)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L) :
    ¬ (4 ≤ L ∧ columnSum d L 0 = 4 ∧ columnSum d L 1 = 18 ∧ columnSum d L 2 = 0 ∧ columnSum d L 3 = (11+5*r)) :=
  P196.Direct196Nongrowth.FourteenAncestorThirdGrowth.numeric_after_three_no_4180 n t r hn ht hr d L hd

example
    (n t r : Nat) (hn : 0 < n) (ht : 3 ≤ t) (hr : r ≤ 1)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L) :
    ¬ (4 ≤ L ∧ columnSum d L 0 = 4 ∧ columnSum d L 1 = 18 ∧ columnSum d L 2 = 5 ∧ columnSum d L 3 = (1+5*r)) :=
  P196.Direct196Nongrowth.FourteenAncestorThirdGrowth.numeric_after_three_no_4185 n t r hn ht hr d L hd

example
    (n t r : Nat) (hn : 0 < n) (ht : 4 ≤ t) (hr : r ≤ 1)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L) :
    ¬ (4 ≤ L ∧ columnSum d L 0 = 9 ∧ columnSum d L 1 = 16 ∧ columnSum d L 2 = 2 ∧ columnSum d L 3 = (3+9*r)) :=
  P196.Direct196Nongrowth.FourteenAncestorThirdGrowth.numeric_after_four_no_9162 n t r hn ht hr d L hd

example
    (n t r : Nat) (hn : 0 < n) (ht : 4 ≤ t) (hr : r ≤ 1)
    (f a : Nat → Nat) (U V : Nat)
    (hf : Canonical (orbit n (t-1)) f U)
    (ha : Canonical (orbit n t) a V)
    (hp : (4 ≤ V ∧ columnSum a V 0 = 9 ∧ columnSum a V 1 = 16 ∧ columnSum a V 2 = 11 ∧ columnSum a V 3 = (3+9*r))) :
    carry (columnSum f U) U = 1 ∧ V = U+1 ∧ columnSum f U 0 = 18 :=
  P196.Direct196Nongrowth.FourteenAncestorThirdGrowth.numeric_after_four_91611_growth n t r hn ht hr f a U V hf ha hp

example
    (t : Nat) (f a e d : Nat → Nat) (U V W L : Nat)
    (hf : Canonical (orbit 196 (t-3)) f U)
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
   ((columnSum a V) 3 = 12 ∧ carry (columnSum a V) 4 = 1 ∧ carry (columnSum a V) (V-3) = 1))) ∧ L = V+2 ∧
      columnSum a V 2 = 11 ∧
      carry (columnSum a V) 3 = 1 ∧ carry (columnSum a V) (V-2) = 1 ∧
      6 ≤ U ∧ carry (columnSum f U) U = 1 ∧ V = U+1 ∧
      columnSum f U 0 = 18 ∧ L = U+3 :=
  P196.Direct196Nongrowth.FourteenAncestorThirdGrowth.actual196_fourteen_third_growth t f a e d U V W L hf ha he hd hL h0 h1 h2 h3

#print axioms P196.Direct196Nongrowth.FourteenAncestorThirdGrowth.numeric_after_three_no_4180
#print axioms P196.Direct196Nongrowth.FourteenAncestorThirdGrowth.numeric_after_three_no_4185
#print axioms P196.Direct196Nongrowth.FourteenAncestorThirdGrowth.numeric_after_four_no_9162
#print axioms P196.Direct196Nongrowth.FourteenAncestorThirdGrowth.numeric_after_four_91611_growth
#print axioms P196.Direct196Nongrowth.FourteenAncestorThirdGrowth.actual196_fourteen_third_growth
