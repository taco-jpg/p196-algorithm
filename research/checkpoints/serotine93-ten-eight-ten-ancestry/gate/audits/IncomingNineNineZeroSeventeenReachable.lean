import P196.Actual196NongrowthAdjacency.IncomingNineNineZeroSeventeenReachable

/-!
UNCOMPILED IMPORTED-TYPE AUDIT. No new native acceptance is claimed.
Source Git blob: d948d901fe7bb5376d508ae9f2ae820c6ca6d2c2.
Source SHA256: e1d9519859384e4c1e4dcfc3d37b60ac7903dc9b4e45c7f576f30e471dfd6dc7.

All four endpoint types are explicit. Both canonical transports retain
the actual complete adjacent rows at their own physical widths.
The numeric and original196 consumers retain canonical earlier iterates,
the two exact transitions, the surviving (4,9,10,8) prefix, nongrowth,
and the same actual reflected cuts (1,0,0). No local predicate alias
or omitted reachability hypothesis is used in these expected types.
-/

namespace P196.Actual196NongrowthAdjacency.IncomingNineNineZeroSeventeenReachableAudit

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory

set_option autoImplicit false
set_option Elab.async false

#check (P196.Actual196NongrowthAdjacency.IncomingNineNineZeroSeventeenReachable.no_output_four_fourteen_nine_eighteen :
  ∀ (q : Nat → Nat) (L : Nat) (_ha : Admissible L q),
    ¬ (4 ≤ nextWidth q L ∧
      nextColumns q L 0 = 4 ∧ nextColumns q L 1 = 14 ∧
      nextColumns q L 2 = 9 ∧ nextColumns q L 3 = 18))
#print axioms P196.Actual196NongrowthAdjacency.IncomingNineNineZeroSeventeenReachable.no_output_four_fourteen_nine_eighteen

#check (P196.Actual196NongrowthAdjacency.IncomingNineNineZeroSeventeenReachable.canonical_two_step_nine_nine_zero_seventeen :
  ∀ (n : Nat) (d0 d1 d2 : Nat → Nat) (V W L : Nat)
    (_hd0 : Canonical n d0 V)
    (_hd1 : Canonical (step n) d1 W)
    (_hd2 : Canonical (step (step n)) d2 L)
    (_hp : 4 ≤ L ∧ columnSum d2 L 0 = 9 ∧ columnSum d2 L 1 = 9 ∧
      columnSum d2 L 2 = 0 ∧ columnSum d2 L 3 = 17),
    W = nextWidth (columnSum d0 V) V ∧
    (∀ i, i < W →
      columnSum d1 W i = nextColumns (columnSum d0 V) V i) ∧
    L = nextWidth (columnSum d1 W) W ∧
    (∀ i, i < L →
      columnSum d2 L i = nextColumns (columnSum d1 W) W i) ∧
    carry (columnSum d1 W) W = 0 ∧ L = W ∧ 8 ≤ W ∧
    columnSum d1 W 0 = 4 ∧ columnSum d1 W 1 = 9 ∧
    columnSum d1 W 2 = 10 ∧ columnSum d1 W 3 = 8 ∧
    carry (columnSum d1 W) (W - 2) = 1 ∧
    carry (columnSum d1 W) (W - 3) = 0 ∧
    carry (columnSum d1 W) (W - 4) = 0)
#print axioms P196.Actual196NongrowthAdjacency.IncomingNineNineZeroSeventeenReachable.canonical_two_step_nine_nine_zero_seventeen

#check (P196.Actual196NongrowthAdjacency.IncomingNineNineZeroSeventeenReachable.numeric_after_two_nine_nine_zero_seventeen :
  ∀ (n t : Nat) (_hn : 0 < n) (_ht : 2 ≤ t)
    (d : Nat → Nat) (L : Nat)
    (_hd : Canonical (orbit n t) d L)
    (_hp : 4 ≤ L ∧ columnSum d L 0 = 9 ∧ columnSum d L 1 = 9 ∧
      columnSum d L 2 = 0 ∧ columnSum d L 3 = 17),
    ∃ d0 d1 V W,
      Canonical (orbit n (t - 2)) d0 V ∧
      Canonical (orbit n (t - 1)) d1 W ∧
      W = nextWidth (columnSum d0 V) V ∧
      (∀ i, i < W →
        columnSum d1 W i = nextColumns (columnSum d0 V) V i) ∧
      L = nextWidth (columnSum d1 W) W ∧
      (∀ i, i < L →
        columnSum d L i = nextColumns (columnSum d1 W) W i) ∧
      carry (columnSum d1 W) W = 0 ∧ L = W ∧ 8 ≤ W ∧
      columnSum d1 W 0 = 4 ∧ columnSum d1 W 1 = 9 ∧
      columnSum d1 W 2 = 10 ∧ columnSum d1 W 3 = 8 ∧
      carry (columnSum d1 W) (W - 2) = 1 ∧
      carry (columnSum d1 W) (W - 3) = 0 ∧
      carry (columnSum d1 W) (W - 4) = 0)
#print axioms P196.Actual196NongrowthAdjacency.IncomingNineNineZeroSeventeenReachable.numeric_after_two_nine_nine_zero_seventeen

#check (P196.Actual196NongrowthAdjacency.IncomingNineNineZeroSeventeenReachable.actual196_after_two_nine_nine_zero_seventeen :
  ∀ (t : Nat) (_ht : 2 ≤ t) (d : Nat → Nat) (L : Nat)
    (_hd : Canonical (orbit 196 t) d L)
    (_hp : 4 ≤ L ∧ columnSum d L 0 = 9 ∧ columnSum d L 1 = 9 ∧
      columnSum d L 2 = 0 ∧ columnSum d L 3 = 17),
    ∃ d0 d1 V W,
      Canonical (orbit 196 (t - 2)) d0 V ∧
      Canonical (orbit 196 (t - 1)) d1 W ∧
      W = nextWidth (columnSum d0 V) V ∧
      (∀ i, i < W →
        columnSum d1 W i = nextColumns (columnSum d0 V) V i) ∧
      L = nextWidth (columnSum d1 W) W ∧
      (∀ i, i < L →
        columnSum d L i = nextColumns (columnSum d1 W) W i) ∧
      carry (columnSum d1 W) W = 0 ∧ L = W ∧ 8 ≤ W ∧
      columnSum d1 W 0 = 4 ∧ columnSum d1 W 1 = 9 ∧
      columnSum d1 W 2 = 10 ∧ columnSum d1 W 3 = 8 ∧
      carry (columnSum d1 W) (W - 2) = 1 ∧
      carry (columnSum d1 W) (W - 3) = 0 ∧
      carry (columnSum d1 W) (W - 4) = 0)
#print axioms P196.Actual196NongrowthAdjacency.IncomingNineNineZeroSeventeenReachable.actual196_after_two_nine_nine_zero_seventeen

end P196.Actual196NongrowthAdjacency.IncomingNineNineZeroSeventeenReachableAudit
