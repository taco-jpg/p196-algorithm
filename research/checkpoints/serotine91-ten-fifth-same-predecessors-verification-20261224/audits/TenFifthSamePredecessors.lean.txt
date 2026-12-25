import P196.Direct196Nongrowth.TenFifthSamePredecessors

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
set_option autoImplicit false
set_option Elab.async false

example
    (n t : Nat) (hn : 0 < n) (ht : 5 ≤ t)
    (a e d : Nat → Nat) (V W L r : Nat)
    (ha : Canonical (orbit n (t-2)) a V)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L)
    (hL : 6 ≤ L) (hr0 : 6 ≤ r) (hr1 : r ≤ 9)
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4] = [1,7,15,10,r]) :
    6 ≤ V ∧ 7 ≤ W ∧ W = V+1 ∧ L = W+1 ∧
  [columnSum e W 0,columnSum e W 1,columnSum e W 2,
    columnSum e W 3,columnSum e W 4] = [10,6,9,1,r+8] ∧
  [columnSum a V 0,columnSum a V 1,columnSum a V 2,
    columnSum a V 3,columnSum a V 4] = [9,16,11,9,r-2] ∧
  carry (columnSum a V) V = 1 ∧ carry (columnSum e W) W = 1 ∧
  carry (columnSum a V) 1 = 0 ∧ carry (columnSum a V) 2 = 1 ∧
  carry (columnSum a V) 3 = 1 ∧ carry (columnSum a V) 4 = 1 ∧
  carry (columnSum a V) 5 = 0 ∧
  carry (columnSum a V) (V-1) = 1 ∧ carry (columnSum a V) (V-2) = 1 ∧
  carry (columnSum a V) (V-3) = 0 ∧ carry (columnSum a V) (V-4) = 0 ∧
  carry (columnSum e W) 1 = 1 ∧ carry (columnSum e W) 2 = 0 ∧
  carry (columnSum e W) 3 = 0 ∧ carry (columnSum e W) 4 = 0 ∧
  carry (columnSum e W) 5 = 1 ∧
  carry (columnSum e W) (W-1) = 0 ∧ carry (columnSum e W) (W-2) = 0 ∧
  carry (columnSum e W) (W-3) = 0 ∧ carry (columnSum e W) (W-4) = 1 :=
  P196.Direct196Nongrowth.TenFifthSamePredecessors.numeric_after_five n t hn ht a e d V W L r ha he hd hL hr0 hr1 hcurrent

example
    (n t : Nat) (hn : 0 < n) (ht : 5 ≤ t)
    (d : Nat → Nat) (L r : Nat)
    (hd : Canonical (orbit n t) d L)
    (hL : 6 ≤ L) (hr0 : 6 ≤ r) (hr1 : r ≤ 9)
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4] = [1,7,15,10,r]) :
    ∃ (a e : Nat → Nat) (V W : Nat),
      Canonical (orbit n (t-2)) a V ∧ Canonical (orbit n (t-1)) e W ∧
      6 ≤ V ∧ 7 ≤ W ∧ W = V+1 ∧ L = W+1 ∧
  [columnSum e W 0,columnSum e W 1,columnSum e W 2,
    columnSum e W 3,columnSum e W 4] = [10,6,9,1,r+8] ∧
  [columnSum a V 0,columnSum a V 1,columnSum a V 2,
    columnSum a V 3,columnSum a V 4] = [9,16,11,9,r-2] ∧
  carry (columnSum a V) V = 1 ∧ carry (columnSum e W) W = 1 ∧
  carry (columnSum a V) 1 = 0 ∧ carry (columnSum a V) 2 = 1 ∧
  carry (columnSum a V) 3 = 1 ∧ carry (columnSum a V) 4 = 1 ∧
  carry (columnSum a V) 5 = 0 ∧
  carry (columnSum a V) (V-1) = 1 ∧ carry (columnSum a V) (V-2) = 1 ∧
  carry (columnSum a V) (V-3) = 0 ∧ carry (columnSum a V) (V-4) = 0 ∧
  carry (columnSum e W) 1 = 1 ∧ carry (columnSum e W) 2 = 0 ∧
  carry (columnSum e W) 3 = 0 ∧ carry (columnSum e W) 4 = 0 ∧
  carry (columnSum e W) 5 = 1 ∧
  carry (columnSum e W) (W-1) = 0 ∧ carry (columnSum e W) (W-2) = 0 ∧
  carry (columnSum e W) (W-3) = 0 ∧ carry (columnSum e W) (W-4) = 1 :=
  P196.Direct196Nongrowth.TenFifthSamePredecessors.numeric_after_five_exists n t hn ht d L r hd hL hr0 hr1 hcurrent

example
    (t : Nat) (a e d : Nat → Nat) (V W L r : Nat)
    (ha : Canonical (orbit 196 (t-2)) a V)
    (he : Canonical (orbit 196 (t-1)) e W)
    (hd : Canonical (orbit 196 t) d L)
    (hL : 6 ≤ L) (hr0 : 6 ≤ r) (hr1 : r ≤ 9)
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4] = [1,7,15,10,r]) :
    6 ≤ V ∧ 7 ≤ W ∧ W = V+1 ∧ L = W+1 ∧
  [columnSum e W 0,columnSum e W 1,columnSum e W 2,
    columnSum e W 3,columnSum e W 4] = [10,6,9,1,r+8] ∧
  [columnSum a V 0,columnSum a V 1,columnSum a V 2,
    columnSum a V 3,columnSum a V 4] = [9,16,11,9,r-2] ∧
  carry (columnSum a V) V = 1 ∧ carry (columnSum e W) W = 1 ∧
  carry (columnSum a V) 1 = 0 ∧ carry (columnSum a V) 2 = 1 ∧
  carry (columnSum a V) 3 = 1 ∧ carry (columnSum a V) 4 = 1 ∧
  carry (columnSum a V) 5 = 0 ∧
  carry (columnSum a V) (V-1) = 1 ∧ carry (columnSum a V) (V-2) = 1 ∧
  carry (columnSum a V) (V-3) = 0 ∧ carry (columnSum a V) (V-4) = 0 ∧
  carry (columnSum e W) 1 = 1 ∧ carry (columnSum e W) 2 = 0 ∧
  carry (columnSum e W) 3 = 0 ∧ carry (columnSum e W) 4 = 0 ∧
  carry (columnSum e W) 5 = 1 ∧
  carry (columnSum e W) (W-1) = 0 ∧ carry (columnSum e W) (W-2) = 0 ∧
  carry (columnSum e W) (W-3) = 0 ∧ carry (columnSum e W) (W-4) = 1 :=
  P196.Direct196Nongrowth.TenFifthSamePredecessors.actual196_history t a e d V W L r ha he hd hL hr0 hr1 hcurrent

#print axioms P196.Direct196Nongrowth.TenFifthSamePredecessors.numeric_after_five
#print axioms P196.Direct196Nongrowth.TenFifthSamePredecessors.numeric_after_five_exists
#print axioms P196.Direct196Nongrowth.TenFifthSamePredecessors.actual196_history
