import P196.Direct196Nongrowth.CurrentSixZeroDepartureThirdPrefix
open DecimalDigits FoldedDecimal DecimalZeroGap
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (d : Nat → Nat) (L : Nat)
    (hd : Admissible L d) (hL : 8 ≤ L)
    (hPrefix : [d 0,d 1,d 2,d 3,d 4,d 5,d 6,d 7] = [1,7,15,11,6,14,9,1]) :
    let u := nextColumns d L
    let r := nextColumns u L
    let q := nextColumns r L
    carry d L = 0 ∧ Admissible L u ∧ carry u L = 0 ∧
    Admissible L r ∧ carry r L = 0 ∧ Admissible L q ∧ carry q L = 1 ∧
    [u 0,u 1,u 2,u 3,u 4,u 5,u 6] = [2,15,11,3,14,8,9] ∧
    u 7 = 3 + backCarry d L 8 ∧ 3 ≤ u 7 ∧ u 7 ≤ 4 ∧
    [r 0,r 1,r 2,r 3,r 4,r 5,r 6] = [5,11,3,8,8,17,18] ∧
    [q 0,q 1,q 2,q 3,q 4,q 5] = [11,2,7,16,17,15] := by
  exact P196.Direct196Nongrowth.CurrentSixZeroDepartureThirdPrefix.physical_current_eight_third_prefix d L hd hL hPrefix

#print axioms P196.Direct196Nongrowth.CurrentSixZeroDepartureThirdPrefix.physical_current_eight_third_prefix

example
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (Lychrel196.orbit 196 t) d L) (hL : 8 ≤ L)
    (hPrefix : [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,
      columnSum d L 4,columnSum d L 5,columnSum d L 6,columnSum d L 7] =
      [1,7,15,11,6,14,9,1]) :
    let D := columnSum d L
    let U := nextColumns D L
    let R := nextColumns U L
    let Q := nextColumns R L
    ∃ u r q,
      Canonical (Lychrel196.orbit 196 (t+1)) u L ∧
      Canonical (Lychrel196.orbit 196 (t+2)) r L ∧
      Canonical (Lychrel196.orbit 196 (t+3)) q L ∧
      carry D L = 0 ∧ carry (columnSum u L) L = 0 ∧
      carry (columnSum r L) L = 0 ∧ carry (columnSum q L) L = 1 ∧
      [columnSum u L 0,columnSum u L 1,columnSum u L 2,columnSum u L 3,
        columnSum u L 4,columnSum u L 5,columnSum u L 6] = [2,15,11,3,14,8,9] ∧
      [columnSum r L 0,columnSum r L 1,columnSum r L 2,columnSum r L 3,
        columnSum r L 4,columnSum r L 5,columnSum r L 6] = [5,11,3,8,8,17,18] ∧
      [columnSum q L 0,columnSum q L 1,columnSum q L 2,columnSum q L 3,
        columnSum q L 4,columnSum q L 5] = [11,2,7,16,17,15] ∧
      (∀ i, i < L → columnSum u L i = U i) ∧
      (∀ i, i < L → columnSum r L i = R i) ∧
      (∀ i, i < L → columnSum q L i = Q i) := by
  exact P196.Direct196Nongrowth.CurrentSixZeroDepartureThirdPrefix.actual196_current_eight_third_prefix t d L hd hL hPrefix

#print axioms P196.Direct196Nongrowth.CurrentSixZeroDepartureThirdPrefix.actual196_current_eight_third_prefix

example
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 6 ≤ L)
    (hPrefix : [q 0,q 1,q 2,q 3,q 4,q 5] = [11,2,7,16,17,15]) :
    (
      let N := L+1
      let s := nextColumns q L
      let t := nextColumns s N
      let w := nextColumns t N
      let beta := backCarry s N 6
      let gamma := backCarry t N 5
      carry q L = 1 ∧ nextWidth q L = N ∧
      Admissible N s ∧ carry s N = 0 ∧ nextWidth s N = N ∧
      Admissible N t ∧ carry t N = 0 ∧ nextWidth t N = N ∧
      Admissible N w ∧ carry w N = 0 ∧ nextWidth w N = N ∧
      [s 0,s 1,s 2,s 3,s 4,s 5] = [2,4,9,14,15,14] ∧
      [t 0,t 1,t 2,t 3,t 4,t 5] = [4,9,9,9,12,9+beta] ∧
      [w 0,w 1,w 2,w 3,w 4] = [9,9,9,9,4+gamma] ∧
      [carry q 0,carry q 1,carry q 2,carry q 3,carry q 4,carry q 5,carry q 6] =
        [0,1,0,0,1,1,1] ∧
      [backCarry q L 0,backCarry q L 1,backCarry q L 2,
        backCarry q L 3,backCarry q L 4,backCarry q L 5] = [1,0,0,1,1,1] ∧
      [carry s 0,carry s 1,carry s 2,carry s 3,carry s 4,carry s 5,carry s 6] =
        [0,0,0,0,1,1,1] ∧
      [backCarry s N 0,backCarry s N 1,backCarry s N 2,
        backCarry s N 3,backCarry s N 4,backCarry s N 5] = [0,0,1,1,1,1] ∧
      [carry t 0,carry t 1,carry t 2,carry t 3,carry t 4,carry t 5,carry t 6] =
        [0,0,0,0,0,1,1] ∧
      [backCarry t N 0,backCarry t N 1,backCarry t N 2,
        backCarry t N 3,backCarry t N 4,backCarry t N 5] = [0,1,1,1,1,gamma] ∧
      [carry w 0,carry w 1,carry w 2,carry w 3,carry w 4,carry w 5] =
        [0,0,0,0,0,0] ∧
      [backCarry w N 0,backCarry w N 1,backCarry w N 2,
        backCarry w N 3,backCarry w N 4] = [0,0,0,0,0] ∧
      beta ≤ 1 ∧ gamma ≤ 1 ∧ beta ≤ gamma ∧
      (beta=0 → gamma=backCarry t N 6) ∧ (beta=1 → gamma=1)
) := by
  exact P196.Direct196Nongrowth.CurrentSixZeroDepartureThirdPrefix.physical_q1127161715_forward_cascade q L hq hL hPrefix

#print axioms P196.Direct196Nongrowth.CurrentSixZeroDepartureThirdPrefix.physical_q1127161715_forward_cascade

example
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (Lychrel196.orbit 196 t) d L) (hL : 8 ≤ L)
    (hPrefix : [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,
      columnSum d L 4,columnSum d L 5,columnSum d L 6,columnSum d L 7] =
      [1,7,15,11,6,14,9,1]) :
    let D := columnSum d L
    let U := nextColumns D L
    let R := nextColumns U L
    let Q := nextColumns R L
    ∃ u r q,
      (Canonical (Lychrel196.orbit 196 (t+1)) u L ∧
      Canonical (Lychrel196.orbit 196 (t+2)) r L ∧
      Canonical (Lychrel196.orbit 196 (t+3)) q L ∧
      carry D L = 0 ∧ carry (columnSum u L) L = 0 ∧
      carry (columnSum r L) L = 0 ∧ carry (columnSum q L) L = 1 ∧
      [columnSum u L 0,columnSum u L 1,columnSum u L 2,columnSum u L 3,
        columnSum u L 4,columnSum u L 5,columnSum u L 6] = [2,15,11,3,14,8,9] ∧
      [columnSum r L 0,columnSum r L 1,columnSum r L 2,columnSum r L 3,
        columnSum r L 4,columnSum r L 5,columnSum r L 6] = [5,11,3,8,8,17,18] ∧
      [columnSum q L 0,columnSum q L 1,columnSum q L 2,columnSum q L 3,
        columnSum q L 4,columnSum q L 5] = [11,2,7,16,17,15] ∧
      (∀ i, i < L → columnSum u L i = U i) ∧
      (∀ i, i < L → columnSum r L i = R i) ∧
      (∀ i, i < L → columnSum q L i = Q i)) ∧
      (
      let N := L+1
      let s := nextColumns (columnSum q L) L
      let t := nextColumns s N
      let w := nextColumns t N
      let beta := backCarry s N 6
      let gamma := backCarry t N 5
      carry (columnSum q L) L = 1 ∧ nextWidth (columnSum q L) L = N ∧
      Admissible N s ∧ carry s N = 0 ∧ nextWidth s N = N ∧
      Admissible N t ∧ carry t N = 0 ∧ nextWidth t N = N ∧
      Admissible N w ∧ carry w N = 0 ∧ nextWidth w N = N ∧
      [s 0,s 1,s 2,s 3,s 4,s 5] = [2,4,9,14,15,14] ∧
      [t 0,t 1,t 2,t 3,t 4,t 5] = [4,9,9,9,12,9+beta] ∧
      [w 0,w 1,w 2,w 3,w 4] = [9,9,9,9,4+gamma] ∧
      [carry (columnSum q L) 0,carry (columnSum q L) 1,carry (columnSum q L) 2,carry (columnSum q L) 3,carry (columnSum q L) 4,carry (columnSum q L) 5,carry (columnSum q L) 6] =
        [0,1,0,0,1,1,1] ∧
      [backCarry (columnSum q L) L 0,backCarry (columnSum q L) L 1,backCarry (columnSum q L) L 2,
        backCarry (columnSum q L) L 3,backCarry (columnSum q L) L 4,backCarry (columnSum q L) L 5] = [1,0,0,1,1,1] ∧
      [carry s 0,carry s 1,carry s 2,carry s 3,carry s 4,carry s 5,carry s 6] =
        [0,0,0,0,1,1,1] ∧
      [backCarry s N 0,backCarry s N 1,backCarry s N 2,
        backCarry s N 3,backCarry s N 4,backCarry s N 5] = [0,0,1,1,1,1] ∧
      [carry t 0,carry t 1,carry t 2,carry t 3,carry t 4,carry t 5,carry t 6] =
        [0,0,0,0,0,1,1] ∧
      [backCarry t N 0,backCarry t N 1,backCarry t N 2,
        backCarry t N 3,backCarry t N 4,backCarry t N 5] = [0,1,1,1,1,gamma] ∧
      [carry w 0,carry w 1,carry w 2,carry w 3,carry w 4,carry w 5] =
        [0,0,0,0,0,0] ∧
      [backCarry w N 0,backCarry w N 1,backCarry w N 2,
        backCarry w N 3,backCarry w N 4] = [0,0,0,0,0] ∧
      beta ≤ 1 ∧ gamma ≤ 1 ∧ beta ≤ gamma ∧
      (beta=0 → gamma=backCarry t N 6) ∧ (beta=1 → gamma=1)
) ∧
      (let N := L+1
       let S := nextColumns (columnSum q L) L
       let T := nextColumns S N
       let W := nextColumns T N
       ∃ s a w,
         Canonical (Lychrel196.orbit 196 (t+4)) s N ∧
         Canonical (Lychrel196.orbit 196 (t+5)) a N ∧
         Canonical (Lychrel196.orbit 196 (t+6)) w N ∧
         carry (columnSum s N) N = 0 ∧
         carry (columnSum a N) N = 0 ∧
         carry (columnSum w N) N = 0 ∧
         (∀ i, i < N → columnSum s N i = S i) ∧
         (∀ i, i < N → columnSum a N i = T i) ∧
         (∀ i, i < N → columnSum w N i = W i)) := by
  exact P196.Direct196Nongrowth.CurrentSixZeroDepartureThirdPrefix.actual196_current_eight_forward_cascade t d L hd hL hPrefix

#print axioms P196.Direct196Nongrowth.CurrentSixZeroDepartureThirdPrefix.actual196_current_eight_forward_cascade

