import P196.Direct196Nongrowth.ThreeTwelveFiveObstruction
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction P196.Direct196Nongrowth.ThreeTwelveFiveObstruction
set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (N : Nat)
    (hq : Admissible N q) (hN : 2 ≤ N) (hGrow : carry q N = 1)
    (h0 : nextColumns q N 0 = 1) : nextColumns q N 1 ≤ 10 :=
  overflow_outer_one_second_le_ten q N hq hN hGrow h0

example (q : Nat → Nat) (N : Nat) (hq : Admissible N q) :
    ¬ Prefix (nextColumns q N) (nextWidth q N) 1 16 2 :=
  no_output_prefix_one_sixteen_two q N hq

example (q : Nat → Nat) (N : Nat) (hq : Admissible N q)
    (hWord : Prefix (nextColumns q N) (nextWidth q N) 3 12 5) :
    carry q N=0 ∧ Prefix q N 1 16 2 ∧
      carry q 1=0 ∧ carry q 2=1 ∧ carry q 3=0 ∧
      backCarry q N 1=1 ∧ backCarry q N 2=0 ∧ backCarry q N 3=0 :=
  prefix_three_twelve_five_inverse q N hq hWord

example (q : Nat → Nat) (N : Nat) (hq : Admissible N q) :
    ¬ Prefix (iterPairs q N 2).2 (iterPairs q N 2).1 3 12 5 :=
  no_two_step_prefix_three_twelve_five q N hq

example (n t : Nat) (hn : 0 < n) (ht : 2 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L) :
    ¬ Prefix (columnSum d L) L 3 12 5 :=
  numeric_after_two_no_three_twelve_five n t hn ht d L hd

#print axioms P196.Direct196Nongrowth.ThreeTwelveFiveObstruction.overflow_outer_one_second_le_ten
#print axioms P196.Direct196Nongrowth.ThreeTwelveFiveObstruction.no_output_prefix_one_sixteen_two
#print axioms P196.Direct196Nongrowth.ThreeTwelveFiveObstruction.prefix_three_twelve_five_inverse
#print axioms P196.Direct196Nongrowth.ThreeTwelveFiveObstruction.no_two_step_prefix_three_twelve_five
#print axioms P196.Direct196Nongrowth.ThreeTwelveFiveObstruction.numeric_after_two_no_three_twelve_five
