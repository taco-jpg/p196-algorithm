import P196.Direct196Nongrowth.GroupThreeUNineFuture

set_option autoImplicit false
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

example
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 9 ≤ L)
    (hp : [u 0, u 1, u 2, u 3, u 4, u 5, u 6, u 7, u 8] = [2, 15, 11, 3, 14, 8, 6, 9, 12])  : let r := nextColumns u L
    let q := nextColumns r L
    carry u L = 0 ∧ nextWidth u L = L ∧ Admissible L r ∧
    carry r L = 0 ∧ nextWidth r L = L ∧ Admissible L q ∧
    carry q L = 1 ∧ nextWidth q L = L + 1 ∧
    [q 0, q 1, q 2, q 3, q 4, q 5, q 6] = [11, 2, 7, 16, 17, 15, 7] ∧ nextColumns q L 6 = 13 := by
  exact P196.Direct196Nongrowth.GroupThreeUNineFuture.u_nine_prefix_forces_thirteen u L hu hL hp

#print axioms P196.Direct196Nongrowth.GroupThreeUNineFuture.u_nine_prefix_forces_thirteen

example
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 9 ≤ L)
    (hp : [u 0, u 1, u 2, u 3, u 4, u 5, u 6, u 7] = [2, 15, 11, 3, 14, 8, 6, 9])
    (h8lo : 10 ≤ u 8) (h8hi : u 8 ≤ 13)  : let r := nextColumns u L
    let q := nextColumns r L
    carry u L = 0 ∧ nextWidth u L = L ∧ Admissible L r ∧
    carry r L = 0 ∧ nextWidth r L = L ∧ Admissible L q ∧
    carry q L = 1 ∧ nextWidth q L = L + 1 ∧
    [q 0, q 1, q 2, q 3, q 4, q 5, q 6] = [11, 2, 7, 16, 17, 15, 7] ∧ nextColumns q L 6 = 13 := by
  exact P196.Direct196Nongrowth.GroupThreeUNineFuture.u_eight_prefix_bounded_ninth_forces_thirteen u L hu hL hp h8lo h8hi

#print axioms P196.Direct196Nongrowth.GroupThreeUNineFuture.u_eight_prefix_bounded_ninth_forces_thirteen
