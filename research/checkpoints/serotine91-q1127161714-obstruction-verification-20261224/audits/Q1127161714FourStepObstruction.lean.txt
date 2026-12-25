import P196.Direct196Nongrowth.Q1127161714FourStepObstruction
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hL : 6 ≤ L)
    (hg : carry q L = 1)
    (hs0 : carry (nextColumns q L) (L+1) = 0)
    (ht0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1) = 0)
    (hp : [q 0,q 1,q 2,q 3,q 4,q 5] = [11,2,7,16,17,14]) :
    let s := nextColumns q L
    let t := nextColumns s (L+1)
    let r := nextColumns t (L+1)
    [r 0,r 1,r 2,r 3,r 4] = [9,9,9,9,4] ∧ 15 ≤ r 5 ∧ r 5 ≤ 18 :=
  P196.Direct196Nongrowth.Q1127161714FourStepObstruction.growth_two_nongrowths_force_late_large q L hq hL hg hs0 ht0 hp

example
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical n d L) (hL : 6 ≤ L)
    (hg : carry (columnSum d L) L = 1)
    (hs0 : carry (nextColumns (columnSum d L) L) (L+1) = 0)
    (ht0 : carry (nextColumns (nextColumns (columnSum d L) L) (L+1)) (L+1) = 0)
    (hp : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4,columnSum d L 5] = [11,2,7,16,17,14]) :
    ¬ Palindrome (orbit n 4) :=
  P196.Direct196Nongrowth.Q1127161714FourStepObstruction.numeric_fourth_not_palindrome n d L hd hL hg hs0 ht0 hp

#print axioms P196.Direct196Nongrowth.Q1127161714FourStepObstruction.growth_two_nongrowths_force_late_large
#print axioms P196.Direct196Nongrowth.Q1127161714FourStepObstruction.numeric_fourth_not_palindrome
