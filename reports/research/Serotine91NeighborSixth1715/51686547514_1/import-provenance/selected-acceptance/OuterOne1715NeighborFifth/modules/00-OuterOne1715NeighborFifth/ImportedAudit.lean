import P196.Direct196Nongrowth.OuterOne1715NeighborFifth
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false

example : ∀
    (q : Nat → Nat) (L w : Nat)
    (_ha : Admissible L q) (_hN : 4 ≤ nextWidth q L)
    (_h0 : nextColumns q L 0 = 1) (_h1 : nextColumns q L 1 = 7)
    (_h2 : nextColumns q L 2 = 15) (_h3 : nextColumns q L 3 = w)
    (_hwlo : 10 ≤ w) (_hwhi : w ≤ 14),
    carry q L = 1 ∧ 7 ≤ L ∧ q 0 = 10 ∧
      ((q 1 = 6 ∧ carry q 2 = 0 ∧ carry q (L-1) = 0) ∨
       (q 1 = 15 ∧ carry q 2 = 1 ∧ carry q (L-1) = 1)) ∧
      ((q 2 = 9 ∧ carry q 3 = 0 ∧ carry q (L-2) = 0 ∧
          carry q (L-3) = 0) ∨
       (q 2 = 18 ∧ carry q 3 = 1 ∧ carry q (L-2) = 1)) ∧
      ((q 3 + 9 = w ∧ carry q 4 = 0) ∨
       (q 3 = w ∧ carry q 4 = 1)) ∧
      w ≤ nextColumns q L 4 + 10 ∧ nextColumns q L 4 ≤ w + 1 :=
  P196.Direct196Nongrowth.OuterOne1715NeighborFifth.output_prefix_1715_neighbor_fifth_bounds

example : ∀
    (n : Nat) (d e : Nat → Nat) (W N w : Nat)
    (_hsource : Canonical n d W) (_htarget : Canonical (step n) e N)
    (_hN : 4 ≤ N) (_h0 : columnSum e N 0 = 1) (_h1 : columnSum e N 1 = 7)
    (_h2 : columnSum e N 2 = 15) (_h3 : columnSum e N 3 = w)
    (_hwlo : 10 ≤ w) (_hwhi : w ≤ 14),
    8 ≤ N ∧ w ≤ columnSum e N 4 + 10 ∧ columnSum e N 4 ≤ w + 1 :=
  P196.Direct196Nongrowth.OuterOne1715NeighborFifth.canonical_prefix_1715_neighbor_fifth_bounds

example : ∀
    (n t w : Nat) (_hn : 0 < n) (_ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)
    (_hd : Canonical (orbit n t) d L) (_hL : 4 ≤ L)
    (_h0 : columnSum d L 0 = 1) (_h1 : columnSum d L 1 = 7)
    (_h2 : columnSum d L 2 = 15) (_h3 : columnSum d L 3 = w)
    (_hwlo : 10 ≤ w) (_hwhi : w ≤ 14),
    8 ≤ L ∧ w ≤ columnSum d L 4 + 10 ∧ columnSum d L 4 ≤ w + 1 :=
  P196.Direct196Nongrowth.OuterOne1715NeighborFifth.numeric_after_one_prefix_1715_neighbor_fifth_bounds

example : ∀
    (t w : Nat) (d : Nat → Nat) (L : Nat)
    (_hd : Canonical (orbit 196 t) d L) (_hL : 4 ≤ L)
    (_h0 : columnSum d L 0 = 1) (_h1 : columnSum d L 1 = 7)
    (_h2 : columnSum d L 2 = 15) (_h3 : columnSum d L 3 = w)
    (_hwlo : 10 ≤ w) (_hwhi : w ≤ 14),
    8 ≤ L ∧ w ≤ columnSum d L 4 + 10 ∧ columnSum d L 4 ≤ w + 1 :=
  P196.Direct196Nongrowth.OuterOne1715NeighborFifth.actual196_prefix_1715_neighbor_fifth_bounds

#print axioms P196.Direct196Nongrowth.OuterOne1715NeighborFifth.output_prefix_1715_neighbor_fifth_bounds
#print axioms P196.Direct196Nongrowth.OuterOne1715NeighborFifth.canonical_prefix_1715_neighbor_fifth_bounds
#print axioms P196.Direct196Nongrowth.OuterOne1715NeighborFifth.numeric_after_one_prefix_1715_neighbor_fifth_bounds
#print axioms P196.Direct196Nongrowth.OuterOne1715NeighborFifth.actual196_prefix_1715_neighbor_fifth_bounds
