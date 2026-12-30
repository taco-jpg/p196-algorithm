import P196.Direct196Nongrowth.OThreeRemainingPParents

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalZeroGap SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

open P196.Direct196Nongrowth.OThreeRemainingPParents

example
    (q : Nat → Nat) (N : Nat) (hq : Admissible N q) (hN : 5 ≤ N)
    (hGrow : carry q N = 1)
    (hWord : nextColumns q N 0=10 ∧ nextColumns q N 1=0 ∧
      nextColumns q N 2=2 ∧ nextColumns q N 3=0 ∧
      (nextColumns q N 4=9 ∨ nextColumns q N 4=17 ∨ nextColumns q N 4=18)) :
    q 0=9 ∧ q 1=10 ∧ q 2=10 ∧ q 3=9 ∧
    carry q 1=0 ∧ carry q 2=1 ∧ carry q 3=1 ∧ carry q 4=1 ∧
    backCarry q N 1=1 ∧ backCarry q N 2=1 ∧
    backCarry q N 3=0 ∧ backCarry q N 4=0 ∧ backCarry q N 5≤1 ∧
    ((nextColumns q N 4=9 ∧ q 4=9 ∧ carry q 5=1 ∧ backCarry q N 5=0) ∨
     (nextColumns q N 4=17 ∧ q 4=7 ∧ carry q 5=0) ∨
     (nextColumns q N 4=18 ∧ q 4=8 ∧ carry q 5=0)) := by
  exact P196.Direct196Nongrowth.OThreeRemainingPParents.o_three_growing_profile q N hq hN hGrow hWord

#print axioms P196.Direct196Nongrowth.OThreeRemainingPParents.o_three_growing_profile

example
    (q : Nat → Nat) (N : Nat) (hq : Admissible N q) (hN : 5 ≤ N)
    (hZero : carry q N = 0)
    (hWord : nextColumns q N 0=10 ∧ nextColumns q N 1=0 ∧
      nextColumns q N 2=2 ∧ nextColumns q N 3=0 ∧
      (nextColumns q N 4=9 ∨ nextColumns q N 4=17 ∨ nextColumns q N 4=18)) :
    q 0=5 ∧ q 1=0 ∧ q 2=1 ∧ q 3=0 ∧
    carry q 1=0 ∧ carry q 2=0 ∧ carry q 3=0 ∧ carry q 4=0 ∧
    backCarry q N 1=0 ∧ backCarry q N 2=0 ∧
    backCarry q N 3=0 ∧ backCarry q N 4=0 ∧
    ((nextColumns q N 4=9 ∧ q 4=4 ∧ carry q 5=0 ∧ backCarry q N 5=1) ∨
     (nextColumns q N 4=17 ∧ q 4=8 ∧ carry q 5=0 ∧ backCarry q N 5=1) ∨
     (nextColumns q N 4=18 ∧ q 4=9 ∧ carry q 5=0 ∧ backCarry q N 5=0)) := by
  exact P196.Direct196Nongrowth.OThreeRemainingPParents.o_three_nongrowing_profile q N hq hN hZero hWord

#print axioms P196.Direct196Nongrowth.OThreeRemainingPParents.o_three_nongrowing_profile

example
    (n t : Nat) (hn : 0 < n) (ht : 4 ≤ t)
    (p o : Nat → Nat) (P O : Nat)
    (hp : Canonical (orbit n (t-1)) p P)
    (ho : Canonical (orbit n t) o O) (hO : 5 ≤ O)
    (hWord : columnSum o O 0=10 ∧ columnSum o O 1=0 ∧
      columnSum o O 2=2 ∧ columnSum o O 3=0 ∧
      (columnSum o O 4=9 ∨ columnSum o O 4=17 ∨ columnSum o O 4=18)) :
    let q := columnSum p P
    let u := columnSum o O
    9 ≤ O ∧ 8 ≤ P ∧ carry q P=1 ∧ O=P+1 ∧ nextWidth q P=O ∧
    (∀ i, i<O → nextColumns q P i=u i) ∧
    q 0=9 ∧ q 1=10 ∧ q 2=10 ∧ q 3=9 ∧
    carry q 1=0 ∧ carry q 2=1 ∧ carry q 3=1 ∧ carry q 4=1 ∧
    backCarry q P 1=1 ∧ backCarry q P 2=1 ∧
    backCarry q P 3=0 ∧ backCarry q P 4=0 ∧ backCarry q P 5≤1 ∧
    ((u 4=9 ∧ q 4=9 ∧ carry q 5=1 ∧ backCarry q P 5=0) ∨
     (u 4=17 ∧ q 4=7 ∧ carry q 5=0) ∨
     (u 4=18 ∧ q 4=8 ∧ carry q 5=0)) := by
  exact P196.Direct196Nongrowth.OThreeRemainingPParents.o_three_remaining_p_parents n t hn ht p o P O hp ho hO hWord

#print axioms P196.Direct196Nongrowth.OThreeRemainingPParents.o_three_remaining_p_parents

