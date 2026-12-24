import P196.Direct196Nongrowth.OuterOne1715NeighborSixth
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
set_option autoImplicit false
set_option Elab.async false

example : ∀
    (q : Nat → Nat) (L w v : Nat)
    (_ha : Admissible L q) (_hN : 4 ≤ nextWidth q L)
    (_h0 : nextColumns q L 0 = 1) (_h1 : nextColumns q L 1 = 7)
    (_h2 : nextColumns q L 2 = 15) (_h3 : nextColumns q L 3 = w)
    (_h4 : nextColumns q L 4 = v)
    (_hwlo : 10 ≤ w) (_hwhi : w ≤ 14)
    (_hvlo : w ≤ v+8) (_hvhi : v < w),
    carry q L = 1 ∧ 7 ≤ L ∧ carry q 5 = carry q (L-4) ∧
      extended q L (L-5)+w+carry q (L-4) = v+9+carry q (L-5) ∧
      v+8 ≤ w+nextColumns q L 5 ∧ w+nextColumns q L 5 ≤ v+19 :=
  P196.Direct196Nongrowth.OuterOne1715NeighborSixth.output_prefix_1715_neighbor_sixth_bounds

example : ∀
    (n : Nat) (d e : Nat → Nat) (W N w v : Nat)
    (_hsource : Canonical n d W) (_htarget : Canonical (step n) e N)
    (_hN : 4 ≤ N) (_h0 : columnSum e N 0 = 1) (_h1 : columnSum e N 1 = 7)
    (_h2 : columnSum e N 2 = 15) (_h3 : columnSum e N 3 = w)
    (_h4 : columnSum e N 4 = v)
    (_hwlo : 10 ≤ w) (_hwhi : w ≤ 14)
    (_hvlo : w ≤ v+8) (_hvhi : v < w),
    8 ≤ N ∧ v+8 ≤ w+columnSum e N 5 ∧ w+columnSum e N 5 ≤ v+19 :=
  P196.Direct196Nongrowth.OuterOne1715NeighborSixth.canonical_prefix_1715_neighbor_sixth_bounds

example : ∀
    (n t w v : Nat) (_hn : 0 < n) (_ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)
    (_hd : Canonical (orbit n t) d L) (_hL : 4 ≤ L)
    (_h0 : columnSum d L 0 = 1) (_h1 : columnSum d L 1 = 7)
    (_h2 : columnSum d L 2 = 15) (_h3 : columnSum d L 3 = w)
    (_h4 : columnSum d L 4 = v)
    (_hwlo : 10 ≤ w) (_hwhi : w ≤ 14)
    (_hvlo : w ≤ v+8) (_hvhi : v < w),
    8 ≤ L ∧ v+8 ≤ w+columnSum d L 5 ∧ w+columnSum d L 5 ≤ v+19 :=
  P196.Direct196Nongrowth.OuterOne1715NeighborSixth.numeric_after_one_prefix_1715_neighbor_sixth_bounds

example : ∀
    (t w v : Nat) (d : Nat → Nat) (L : Nat)
    (_hd : Canonical (orbit 196 t) d L) (_hL : 4 ≤ L)
    (_h0 : columnSum d L 0 = 1) (_h1 : columnSum d L 1 = 7)
    (_h2 : columnSum d L 2 = 15) (_h3 : columnSum d L 3 = w)
    (_h4 : columnSum d L 4 = v)
    (_hwlo : 10 ≤ w) (_hwhi : w ≤ 14)
    (_hvlo : w ≤ v+8) (_hvhi : v < w),
    8 ≤ L ∧ v+8 ≤ w+columnSum d L 5 ∧ w+columnSum d L 5 ≤ v+19 :=
  P196.Direct196Nongrowth.OuterOne1715NeighborSixth.actual196_prefix_1715_neighbor_sixth_bounds

#print axioms P196.Direct196Nongrowth.OuterOne1715NeighborSixth.output_prefix_1715_neighbor_sixth_bounds
#print axioms P196.Direct196Nongrowth.OuterOne1715NeighborSixth.canonical_prefix_1715_neighbor_sixth_bounds
#print axioms P196.Direct196Nongrowth.OuterOne1715NeighborSixth.numeric_after_one_prefix_1715_neighbor_sixth_bounds
#print axioms P196.Direct196Nongrowth.OuterOne1715NeighborSixth.actual196_prefix_1715_neighbor_sixth_bounds
