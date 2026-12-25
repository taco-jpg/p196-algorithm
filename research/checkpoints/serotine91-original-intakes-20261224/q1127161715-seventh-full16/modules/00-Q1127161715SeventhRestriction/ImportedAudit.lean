import P196.Direct196Nongrowth.Q1127161715SeventhRestriction
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hL : 7 ≤ L)
    (hg : carry q L = 1)
    (hs0 : carry (nextColumns q L) (L+1) = 0)
    (ht0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1) = 0)
    (hp : [q 0,q 1,q 2,q 3,q 4,q 5] = [11,2,7,16,17,15]) :
    let s := nextColumns q L
    let t := nextColumns s (L+1)
    let r := nextColumns t (L+1)
    r 0 = 9 ∧ ((∀ i, i < L+1 → r i ≤ 9) →
      13 ≤ L ∧
      (q 6=0 ∨ q 6=3 ∨ q 6=4 ∨ q 6=5 ∨ q 6=8 ∨ q 6=9 ∨
        q 6=12 ∨ q 6=13 ∨ q 6=14 ∨ q 6=17 ∨ q 6=18) ∧
      (s 6=5 ∨ s 6=6 ∨ s 6=9 ∨ s 6=10 ∨ s 6=11 ∨ s 6=14 ∨ s 6=15) ∧
      (t 6≤4 ∨ t 6=9 ∨ (10≤t 6 ∧ t 6≤14))) :=
  P196.Direct196Nongrowth.Q1127161715SeventhRestriction.growth_two_nongrowths_seventh_restriction q L hq hL hg hs0 ht0 hp

example
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical n d L) (hL : 7 ≤ L)
    (hg : carry (columnSum d L) L = 1)
    (hs0 : carry (nextColumns (columnSum d L) L) (L+1) = 0)
    (ht0 : carry (nextColumns (nextColumns (columnSum d L) L) (L+1)) (L+1) = 0)
    (hp : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4,columnSum d L 5] = [11,2,7,16,17,15])
    (hpal : Palindrome (orbit n 4)) :
    let q := columnSum d L
    let s := nextColumns q L
    let t := nextColumns s (L+1)
    let r := nextColumns t (L+1)
    r 0 = 9 ∧ (∀ i, i < L+1 → r i ≤ 9) ∧
      13 ≤ L ∧
      (q 6=0 ∨ q 6=3 ∨ q 6=4 ∨ q 6=5 ∨ q 6=8 ∨ q 6=9 ∨
        q 6=12 ∨ q 6=13 ∨ q 6=14 ∨ q 6=17 ∨ q 6=18) ∧
      (s 6=5 ∨ s 6=6 ∨ s 6=9 ∨ s 6=10 ∨ s 6=11 ∨ s 6=14 ∨ s 6=15) ∧
      (t 6≤4 ∨ t 6=9 ∨ (10≤t 6 ∧ t 6≤14)) :=
  P196.Direct196Nongrowth.Q1127161715SeventhRestriction.numeric_fourth_palindrome_seventh_restriction n d L hd hL hg hs0 ht0 hp hpal

#print axioms P196.Direct196Nongrowth.Q1127161715SeventhRestriction.growth_two_nongrowths_seventh_restriction
#print axioms P196.Direct196Nongrowth.Q1127161715SeventhRestriction.numeric_fourth_palindrome_seventh_restriction
