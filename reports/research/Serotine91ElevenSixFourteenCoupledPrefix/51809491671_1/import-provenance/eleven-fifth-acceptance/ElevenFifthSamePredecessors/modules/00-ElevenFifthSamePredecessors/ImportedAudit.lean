import P196.Direct196Nongrowth.ElevenFifthSamePredecessors

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
open P196.Direct196Nongrowth.Prefix10690Ancestry
set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hp : PrefixFour (nextColumns q L) (nextWidth q L) 5 3 4 11) :
    carry q L = 0 ∧ PrefixFour q L 2 11 11 15 :=
  P196.Direct196Nongrowth.ElevenFifthSamePredecessors.prefix_53411_inverse q L ha hp

example (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hp : PrefixFour (nextColumns q L) (nextWidth q L) 2 11 11 15) :
    carry q L = 0 ∧ PrefixFour q L 1 5 15 17 :=
  P196.Direct196Nongrowth.ElevenFifthSamePredecessors.prefix_2111115_inverse q L ha hp

example
    (n t : Nat) (hn : 0 < n) (ht : 3 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) :
    ¬ PrefixFour (columnSum d L) L 5 3 4 11 :=
  P196.Direct196Nongrowth.ElevenFifthSamePredecessors.numeric_after_three_no_53411 n t hn ht d L hd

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
       [9,16,11,0,r-2],[9,16,11,0,r+7],[9,16,11,9,r+7]]) :=
  P196.Direct196Nongrowth.ElevenFifthSamePredecessors.numeric_after_five n t hn ht a e d V W L r ha he hd hL hr0 hr1 hcurrent

example
    (n t : Nat) (hn : 0 < n) (ht : 5 ≤ t)
    (d : Nat → Nat) (L r : Nat)
    (hd : Canonical (orbit n t) d L)
    (hL : 6 ≤ L) (hr0 : 5 ≤ r) (hr1 : r ≤ 8)
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4] = [1,7,15,11,r]) :
    ∃ (a e : Nat → Nat) (V W : Nat),
      Canonical (orbit n (t-2)) a V ∧ Canonical (orbit n (t-1)) e W ∧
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
       [9,16,11,0,r-2],[9,16,11,0,r+7],[9,16,11,9,r+7]]) :=
  P196.Direct196Nongrowth.ElevenFifthSamePredecessors.numeric_after_five_exists n t hn ht d L r hd hL hr0 hr1 hcurrent

example
    (t : Nat) (a e d : Nat → Nat) (V W L r : Nat)
    (ha : Canonical (orbit 196 (t-2)) a V)
    (he : Canonical (orbit 196 (t-1)) e W)
    (hd : Canonical (orbit 196 t) d L)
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
       [9,16,11,0,r-2],[9,16,11,0,r+7],[9,16,11,9,r+7]]) :=
  P196.Direct196Nongrowth.ElevenFifthSamePredecessors.actual196_history t a e d V W L r ha he hd hL hr0 hr1 hcurrent

#print axioms P196.Direct196Nongrowth.ElevenFifthSamePredecessors.prefix_53411_inverse
#print axioms P196.Direct196Nongrowth.ElevenFifthSamePredecessors.prefix_2111115_inverse
#print axioms P196.Direct196Nongrowth.ElevenFifthSamePredecessors.numeric_after_three_no_53411
#print axioms P196.Direct196Nongrowth.ElevenFifthSamePredecessors.numeric_after_five
#print axioms P196.Direct196Nongrowth.ElevenFifthSamePredecessors.numeric_after_five_exists
#print axioms P196.Direct196Nongrowth.ElevenFifthSamePredecessors.actual196_history
