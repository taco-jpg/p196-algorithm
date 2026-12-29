import P196.Direct196Nongrowth.ElevenFifthSamePredecessors
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Direct196Nongrowth.ElevenFifthSamePredecessors
set_option autoImplicit false
set_option Elab.async false

example (n t : Nat) (hn : 0 < n) (ht : 5 ≤ t)
    (a e d : Nat → Nat) (V W L r : Nat)
    (ha : Canonical (orbit n (t-2)) a V)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L)
    (hL : 6 ≤ L) (hBoundary : r = 4 ∨ r = 9)
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4] = [1,7,15,11,r]) :
    FifthHistory a e V W L r := by
  exact numeric_after_five_four_or_nine n t hn ht a e d V W L r ha he hd hL hBoundary hcurrent

#print axioms P196.Direct196Nongrowth.ElevenFifthSamePredecessors.numeric_after_five_four_or_nine


/- Complete imported applications of the six unchanged prior public interfaces. -/
open DecimalPrefixObstruction
open P196.Direct196Nongrowth.Prefix10690Ancestry

example (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hp : PrefixFour (nextColumns q L) (nextWidth q L) 5 3 4 11) :
    carry q L = 0 ∧ PrefixFour q L 2 11 11 15 := by
  exact P196.Direct196Nongrowth.ElevenFifthSamePredecessors.prefix_53411_inverse q L ha hp

#print axioms P196.Direct196Nongrowth.ElevenFifthSamePredecessors.prefix_53411_inverse

example (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hp : PrefixFour (nextColumns q L) (nextWidth q L) 2 11 11 15) :
    carry q L = 0 ∧ PrefixFour q L 1 5 15 17 := by
  exact P196.Direct196Nongrowth.ElevenFifthSamePredecessors.prefix_2111115_inverse q L ha hp

#print axioms P196.Direct196Nongrowth.ElevenFifthSamePredecessors.prefix_2111115_inverse

example
    (n t : Nat) (hn : 0 < n) (ht : 3 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) :
    ¬ PrefixFour (columnSum d L) L 5 3 4 11 := by
  exact P196.Direct196Nongrowth.ElevenFifthSamePredecessors.numeric_after_three_no_53411 n t hn ht d L hd

#print axioms P196.Direct196Nongrowth.ElevenFifthSamePredecessors.numeric_after_three_no_53411

example
    (n t : Nat) (hn : 0 < n) (ht : 5 ≤ t)
    (a e d : Nat → Nat) (V W L r : Nat)
    (ha : Canonical (orbit n (t-2)) a V)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L)
    (hL : 6 ≤ L) (hr0 : 5 ≤ r) (hr1 : r ≤ 8)
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4] = [1,7,15,11,r]) :
    FifthHistory a e V W L r := by
  exact P196.Direct196Nongrowth.ElevenFifthSamePredecessors.numeric_after_five n t hn ht a e d V W L r ha he hd hL hr0 hr1 hcurrent

#print axioms P196.Direct196Nongrowth.ElevenFifthSamePredecessors.numeric_after_five

example
    (n t : Nat) (hn : 0 < n) (ht : 5 ≤ t)
    (d : Nat → Nat) (L r : Nat)
    (hd : Canonical (orbit n t) d L)
    (hL : 6 ≤ L) (hr0 : 5 ≤ r) (hr1 : r ≤ 8)
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4] = [1,7,15,11,r]) :
    ∃ (a e : Nat → Nat) (V W : Nat),
      Canonical (orbit n (t-2)) a V ∧ Canonical (orbit n (t-1)) e W ∧
      FifthHistory a e V W L r := by
  exact P196.Direct196Nongrowth.ElevenFifthSamePredecessors.numeric_after_five_exists n t hn ht d L r hd hL hr0 hr1 hcurrent

#print axioms P196.Direct196Nongrowth.ElevenFifthSamePredecessors.numeric_after_five_exists

example
    (t : Nat) (a e d : Nat → Nat) (V W L r : Nat)
    (ha : Canonical (orbit 196 (t-2)) a V)
    (he : Canonical (orbit 196 (t-1)) e W)
    (hd : Canonical (orbit 196 t) d L)
    (hL : 6 ≤ L) (hr0 : 5 ≤ r) (hr1 : r ≤ 8)
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4] = [1,7,15,11,r]) :
    FifthHistory a e V W L r := by
  exact P196.Direct196Nongrowth.ElevenFifthSamePredecessors.actual196_history t a e d V W L r ha he hd hL hr0 hr1 hcurrent

#print axioms P196.Direct196Nongrowth.ElevenFifthSamePredecessors.actual196_history

