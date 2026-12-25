import P196.Direct196Nongrowth.ElevenIncomingSixthCorridor

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction

set_option autoImplicit false
set_option Elab.async false

example
    (q : Nat → Nat) (W r : Nat)
    (ha : Admissible W q) (hW : 6 ≤ W)
    (hg : carry q W = 1) (hq4 : q 4 = r-2)
    (hc5 : carry q 5 = 0) (hb4 : carry q (W-4) = 0) :
    nextColumns q W 5 = output q 5 + (r-2) + carry q (W-5) :=
  P196.Direct196Nongrowth.ElevenIncomingSixthCorridor.overflow_sixth_identity q W r ha hW hg hq4 hc5 hb4

example
    (n t : Nat) (hn : 0 < n) (ht : 5 ≤ t)
    (a e d : Nat → Nat) (V W L r : Nat)
    (ha : Canonical (orbit n (t-2)) a V)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L)
    (hL : 6 ≤ L) (hr0 : 5 ≤ r) (hr1 : r ≤ 8)
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4] = [1,7,15,11,r]) :
    (5 ≤ V ∧ 6 ≤ W ∧ W = V+1 ∧ L = W+1 ∧
  P196.Direct196Nongrowth.Prefix1715SamePredecessor.Incoming
    (columnSum e W) W L 11 ∧
  [columnSum e W 0,columnSum e W 1,columnSum e W 2,
    columnSum e W 3,columnSum e W 4] = [10,6,9,2,r-2] ∧
  carry (columnSum a V) V = 1 ∧
  carry (columnSum e W) 5 = 0 ∧ carry (columnSum e W) (W-4) = 0 ∧
  [columnSum a V 0,columnSum a V 1,columnSum a V 2,
    columnSum a V 3,columnSum a V 4] ∈
      [[9,16,2,0,r-2],[9,16,2,0,r+7],
       [9,16,11,0,r-2],[9,16,11,0,r+7],[9,16,11,9,r+7]]) ∧
    columnSum d L 5 =
      output (columnSum e W) 5 + (r-2) + carry (columnSum e W) (W-5) ∧
    r ≤ columnSum d L 5 + 2 ∧ columnSum d L 5 ≤ r+8 :=
  P196.Direct196Nongrowth.ElevenIncomingSixthCorridor.numeric_sixth_corridor n t hn ht a e d V W L r ha he hd hL hr0 hr1 hcurrent

example
    (t : Nat) (d : Nat → Nat) (L r : Nat)
    (hd : Canonical (orbit 196 t) d L)
    (hL : 6 ≤ L) (hr0 : 5 ≤ r) (hr1 : r ≤ 8)
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4] = [1,7,15,11,r]) :
    ∃ (a e : Nat → Nat) (V W : Nat),
      Canonical (orbit 196 (t-2)) a V ∧
      Canonical (orbit 196 (t-1)) e W ∧
      (5 ≤ V ∧ 6 ≤ W ∧ W = V+1 ∧ L = W+1 ∧
  P196.Direct196Nongrowth.Prefix1715SamePredecessor.Incoming
    (columnSum e W) W L 11 ∧
  [columnSum e W 0,columnSum e W 1,columnSum e W 2,
    columnSum e W 3,columnSum e W 4] = [10,6,9,2,r-2] ∧
  carry (columnSum a V) V = 1 ∧
  carry (columnSum e W) 5 = 0 ∧ carry (columnSum e W) (W-4) = 0 ∧
  [columnSum a V 0,columnSum a V 1,columnSum a V 2,
    columnSum a V 3,columnSum a V 4] ∈
      [[9,16,2,0,r-2],[9,16,2,0,r+7],
       [9,16,11,0,r-2],[9,16,11,0,r+7],[9,16,11,9,r+7]]) ∧
      columnSum d L 5 =
        output (columnSum e W) 5 + (r-2) + carry (columnSum e W) (W-5) ∧
      r ≤ columnSum d L 5 + 2 ∧ columnSum d L 5 ≤ r+8 :=
  P196.Direct196Nongrowth.ElevenIncomingSixthCorridor.actual196_sixth_corridor t d L r hd hL hr0 hr1 hcurrent

#print axioms P196.Direct196Nongrowth.ElevenIncomingSixthCorridor.overflow_sixth_identity
#print axioms P196.Direct196Nongrowth.ElevenIncomingSixthCorridor.numeric_sixth_corridor
#print axioms P196.Direct196Nongrowth.ElevenIncomingSixthCorridor.actual196_sixth_corridor
