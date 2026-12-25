import P196.Direct196Nongrowth.Prefix10695FifthBounds

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false

example
    (n : Nat) (a e : Nat → Nat) (V W : Nat)
    (ha : Canonical n a V) (he : Canonical (step n) e W)
    (hg : (7 ≤ V ∧ W = V+1 ∧ carry (columnSum a V) V = 1 ∧
  (columnSum a V) 0 = 9 ∧ (columnSum a V) 1 = 16 ∧
  carry (columnSum a V) 1 = 0 ∧ carry (columnSum a V) 2 = 1 ∧ carry (columnSum a V) (V-1) = 1 ∧
  (((columnSum a V) 2 = 2 ∧ carry (columnSum a V) 3 = 0 ∧ carry (columnSum a V) (V-2) = 0) ∨
   ((columnSum a V) 2 = 11 ∧ carry (columnSum a V) 3 = 1 ∧ carry (columnSum a V) (V-2) = 1)) ∧
  (((columnSum a V) 3 = 3 ∧ carry (columnSum a V) 4 = 0 ∧ carry (columnSum a V) (V-3) = 0) ∨
   ((columnSum a V) 3 = 12 ∧ carry (columnSum a V) 4 = 1 ∧ carry (columnSum a V) (V-3) = 1)))) :
    2 ≤ columnSum e W 4 ∧ columnSum e W 4 ≤ 13 :=
  P196.Direct196Nongrowth.Prefix10695FifthBounds.numeric_growth_fifth_range n a e V W ha he hg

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
   ((columnSum a V) 3 = 12 ∧ carry (columnSum a V) 4 = 1 ∧ carry (columnSum a V) (V-3) = 1))) ∧ L = V+2 ∧
      (2 ≤ columnSum e W 4 ∧ columnSum e W 4 ≤ 13) ∧
      (6 ≤ columnSum d L 4 ∧ columnSum d L 4 ≤ 15) :=
  P196.Direct196Nongrowth.Prefix10695FifthBounds.actual196_fourteen_fifth_history t a e d V W L ha he hd hL h0 h1 h2 h3

#print axioms P196.Direct196Nongrowth.Prefix10695FifthBounds.numeric_growth_fifth_range
#print axioms P196.Direct196Nongrowth.Prefix10695FifthBounds.actual196_fourteen_fifth_history
