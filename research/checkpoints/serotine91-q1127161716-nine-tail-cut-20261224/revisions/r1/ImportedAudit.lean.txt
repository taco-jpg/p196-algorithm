import P196.Direct196Nongrowth.Q1127161716NineTailCut
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hL : 11 ≤ L)
    (hg : carry q L = 1)
    (hs0 : carry (nextColumns q L) (L+1) = 0)
    (ht0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1) = 0)
    (hp : [q 0,q 1,q 2,q 3,q 4,q 5,q 6,q 7,q 8,q 9] =
      [11,2,7,16,17,16,9,9,9,9]) :
    let s := nextColumns q L
    let t := nextColumns s (L+1)
    let r := nextColumns t (L+1)
    r 0 = 9 ∧ ((∀ i, i < L+1 → r i ≤ 9) →
      carry q (L-6) = 0 ∧ carry s (L+1-7) = 1 ∧ carry t (L+1-7) = 0 ∧
      carry q (L-10) = 0 ∧ carry s (L+1-10) = 1 ∧ carry t (L+1-10) = 0 ∧
      (q 10 = 0 ∨ q 10 = 1 ∨ q 10 = 2 ∨ q 10 = 4 ∨ q 10 = 9) ∧
      (q 10 = 2 → carry s (L+1-11) = 0 ∧ carry t (L+1-11) = 0) ∧
      (q 10 = 4 → carry s (L+1-11) = 1 ∧ carry t (L+1-11) = 0) ∧
      (q 10 = 9 → carry q (L-11) = 0 ∧ carry s (L+1-11) = 1 ∧
        carry t (L+1-11) = 0 ∧ s 10 = 9 ∧ t 10 = 9 ∧ r 10 = 9 ∧
        carry q 11 = 1 ∧ carry s 11 = 0 ∧ carry t 11 = 1)) :=
  P196.Direct196Nongrowth.Q1127161716NineTailCut.growth_two_nongrowths_nine_tail_cut q L hq hL hg hs0 ht0 hp

example
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical n d L) (hL : 11 ≤ L)
    (hg : carry (columnSum d L) L = 1)
    (hs0 : carry (nextColumns (columnSum d L) L) (L+1) = 0)
    (ht0 : carry (nextColumns (nextColumns (columnSum d L) L) (L+1)) (L+1) = 0)
    (hp : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4,columnSum d L 5,
      columnSum d L 6,columnSum d L 7,columnSum d L 8,columnSum d L 9] =
      [11,2,7,16,17,16,9,9,9,9])
    (hpal : Palindrome (orbit n 4)) :
    let q := columnSum d L
    let s := nextColumns q L
    let t := nextColumns s (L+1)
    let r := nextColumns t (L+1)
    r 0 = 9 ∧ (∀ i, i < L+1 → r i ≤ 9) ∧
      carry q (L-6) = 0 ∧ carry s (L+1-7) = 1 ∧ carry t (L+1-7) = 0 ∧
      carry q (L-10) = 0 ∧ carry s (L+1-10) = 1 ∧ carry t (L+1-10) = 0 ∧
      (q 10 = 0 ∨ q 10 = 1 ∨ q 10 = 2 ∨ q 10 = 4 ∨ q 10 = 9) ∧
      (q 10 = 2 → carry s (L+1-11) = 0 ∧ carry t (L+1-11) = 0) ∧
      (q 10 = 4 → carry s (L+1-11) = 1 ∧ carry t (L+1-11) = 0) ∧
      (q 10 = 9 → carry q (L-11) = 0 ∧ carry s (L+1-11) = 1 ∧
        carry t (L+1-11) = 0 ∧ s 10 = 9 ∧ t 10 = 9 ∧ r 10 = 9 ∧
        carry q 11 = 1 ∧ carry s 11 = 0 ∧ carry t 11 = 1) :=
  P196.Direct196Nongrowth.Q1127161716NineTailCut.numeric_fourth_palindrome_tail_cut n d L hd hL hg hs0 ht0 hp hpal

#print axioms P196.Direct196Nongrowth.Q1127161716NineTailCut.growth_two_nongrowths_nine_tail_cut
#print axioms P196.Direct196Nongrowth.Q1127161716NineTailCut.numeric_fourth_palindrome_tail_cut
