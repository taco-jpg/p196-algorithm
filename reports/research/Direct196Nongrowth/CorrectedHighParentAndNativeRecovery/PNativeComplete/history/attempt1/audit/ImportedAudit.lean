import P196.Direct196Nongrowth.TenNineElevenZeroHighParents
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (N : Nat)
    (hq : Admissible N q) (hN : 5 ≤ N) (hNG : carry q N = 0)
    (hWord : nextColumns q N 0 = 10 ∧ nextColumns q N 1 = 9 ∧
      nextColumns q N 2 = 11 ∧ nextColumns q N 3 = 0 ∧
      (nextColumns q N 4 = 8 ∨ nextColumns q N 4 = 9)) :
    q 0 = 5 ∧ q 1 = 4 ∧ q 2 = 15 ∧ q 3 = 9 ∧
      carry q 1 = 0 ∧ carry q 2 = 0 ∧ carry q 3 = 1 ∧
      carry q 4 = 1 ∧ carry q 5 = 1 ∧
      backCarry q N 1 = 0 ∧ backCarry q N 2 = 1 ∧
      backCarry q N 3 = 1 ∧ backCarry q N 4 = 1 ∧
      ((nextColumns q N 4 = 8 ∧ q 4 = 13 ∧ backCarry q N 5 = 1) ∨
       (nextColumns q N 4 = 9 ∧ q 4 = 14 ∧ backCarry q N 5 = 0)) :=
  P196.Direct196Nongrowth.TenNineElevenZeroHighParents.ten_nine_eleven_zero_eight_nine_nongrowing_profile q N hq hN hNG hWord

example (n t : Nat) (hn : 0 < n) (ht : 1 ≤ t)
    (p o : Nat → Nat) (P O : Nat)
    (hp : Canonical (orbit n (t - 1)) p P)
    (ho : Canonical (orbit n t) o O) (hO : 5 ≤ O)
    (hWord : columnSum o O 0 = 10 ∧ columnSum o O 1 = 9 ∧
      columnSum o O 2 = 11 ∧ columnSum o O 3 = 0 ∧
      (columnSum o O 4 = 8 ∨ columnSum o O 4 = 9)) :
    5 ≤ P ∧ carry (columnSum p P) P = 0 ∧ P = O ∧
      nextWidth (columnSum p P) P = O ∧
      (∀ i, i < O → nextColumns (columnSum p P) P i = columnSum o O i) ∧
      columnSum p P 0 = 5 ∧ columnSum p P 1 = 4 ∧
      columnSum p P 2 = 15 ∧ columnSum p P 3 = 9 ∧
      carry (columnSum p P) 1 = 0 ∧ carry (columnSum p P) 2 = 0 ∧
      carry (columnSum p P) 3 = 1 ∧ carry (columnSum p P) 4 = 1 ∧
      carry (columnSum p P) 5 = 1 ∧
      backCarry (columnSum p P) P 1 = 0 ∧
      backCarry (columnSum p P) P 2 = 1 ∧
      backCarry (columnSum p P) P 3 = 1 ∧
      backCarry (columnSum p P) P 4 = 1 ∧
      ((columnSum o O 4 = 8 ∧ columnSum p P 4 = 13 ∧
          backCarry (columnSum p P) P 5 = 1) ∨
       (columnSum o O 4 = 9 ∧ columnSum p P 4 = 14 ∧
          backCarry (columnSum p P) P 5 = 0)) :=
  P196.Direct196Nongrowth.TenNineElevenZeroHighParents.numeric_ten_nine_eleven_zero_eight_nine_parents n t hn ht p o P O hp ho hO hWord

#print axioms P196.Direct196Nongrowth.TenNineElevenZeroHighParents.ten_nine_eleven_zero_eight_nine_nongrowing_profile
#print axioms P196.Direct196Nongrowth.TenNineElevenZeroHighParents.numeric_ten_nine_eleven_zero_eight_nine_parents
