import P196.Direct196Nongrowth.GroupThreeBackZeroFuture

set_option autoImplicit false
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

example
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 7 ≤ L)
    (hp : [q 0, q 1, q 2, q 3, q 4, q 5, q 6] = [11, 2, 7, 16, 17, 14, 16]) :
    let N := L + 1
    let s := nextColumns q L
    let t := nextColumns s N
    let w := nextColumns t N
    carry q L = 1 ∧ nextWidth q L = N ∧ Admissible N s ∧
    carry s N = 0 ∧ nextWidth s N = N ∧ Admissible N t ∧
    carry t N = 0 ∧ nextWidth t N = N ∧ Admissible N w ∧
    carry w N = 0 ∧ nextWidth w N = N ∧
    [s 0, s 1, s 2, s 3, s 4, s 5, s 6] = [2, 4, 9, 14, 15, 13, 12] ∧
    [t 0, t 1, t 2, t 3, t 4, t 5] = [4, 9, 9, 9, 12, 8] ∧
    [w 0, w 1, w 2, w 3, w 4] = [9, 9, 9, 9, 4] ∧
    s 5 = 13 ∧ s 6 = 12 := by
  exact P196.Direct196Nongrowth.GroupThreeBackZeroFuture.q_fourteen_prefix_forces_fifth_thirteen q L hq hL hp

example
    (f : Nat → Nat) (L : Nat) (hf : Admissible L f) (hL : 13 ≤ L)
    (hp : [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11, f 12] =
      [18, 16, 13, 5, 17, 6, 9, 9, 9, 9, 9, 9, 9])
    (hBack6 : backCarry f L 6 = 0) :
    let a := nextColumns f L
    let e := nextColumns a (L + 1)
    let d := nextColumns e (L + 2)
    let u := nextColumns d (L + 3)
    let r := nextColumns u (L + 3)
    let q := nextColumns r (L + 3)
    let s := nextColumns q (L + 3)
    let t := nextColumns s (L + 4)
    let w := nextColumns t (L + 4)
    carry f L = 1 ∧ carry a (L + 1) = 1 ∧ carry e (L + 2) = 1 ∧
    carry d (L + 3) = 0 ∧ carry u (L + 3) = 0 ∧ carry r (L + 3) = 0 ∧
    carry q (L + 3) = 1 ∧ iterPairs f L 7 = (L + 4, s) ∧
    Admissible (L + 4) s ∧ carry s (L + 4) = 0 ∧
    carry t (L + 4) = 0 ∧ carry w (L + 4) = 0 ∧ s 5 = 13 ∧ s 6 = 12 ∧
    [q 0, q 1, q 2, q 3, q 4, q 5, q 6] = [11, 2, 7, 16, 17, 14, 16] ∧
    [s 0, s 1, s 2, s 3, s 4, s 5, s 6] = [2, 4, 9, 14, 15, 13, 12] ∧
    [t 0, t 1, t 2, t 3, t 4, t 5] = [4, 9, 9, 9, 12, 8] ∧
    [w 0, w 1, w 2, w 3, w 4] = [9, 9, 9, 9, 4] ∧
    r 8 = 3 + backCarry u (L + 3) 9 ∧ r 8 ≤ 4 := by
  exact P196.Direct196Nongrowth.GroupThreeBackZeroFuture.six_back_zero_forces_fifth_thirteen f L hf hL hp hBack6

#print axioms P196.Direct196Nongrowth.GroupThreeBackZeroFuture.q_fourteen_prefix_forces_fifth_thirteen
#print axioms P196.Direct196Nongrowth.GroupThreeBackZeroFuture.six_back_zero_forces_fifth_thirteen
