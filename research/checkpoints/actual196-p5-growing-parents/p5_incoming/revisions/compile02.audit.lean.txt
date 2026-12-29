import P196.Direct196Nongrowth.FiveFourFifteenIncomingGrowing
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction P196.Direct196Nongrowth.FiveFourFifteenIncomingGrowing
set_option autoImplicit false
set_option Elab.async false

example (q : Nat→Nat) (N : Nat)
    (hq : Admissible N q) :
    ¬ Prefix (nextColumns q N) (nextWidth q N) 1 6 3 :=
  no_output_prefix_one_six_three q N hq

example
    (n t : Nat) (hn : 0<n) (ht : 2≤t)
    (d : Nat→Nat) (L : Nat) (hd : Canonical (orbit n t) d L) :
    ¬ Prefix (columnSum d L) L 2 12 7 :=
  numeric_after_two_no_two_twelve_seven n t hn ht d L hd

example (q : Nat→Nat) (N : Nat)
    (hq : Admissible N q) (hZero : carry q N=0)
    (hWord : Prefix (nextColumns q N) (nextWidth q N) 5 4 15) :
    Prefix q N 2 12 7 ∧
      carry q 1=0 ∧ carry q 2=1 ∧ carry q 3=0 ∧
      backCarry q N 1=1 ∧ backCarry q N 2=0 ∧ backCarry q N 3=0 :=
  nongrowing_five_four_fifteen_inverse q N hq hZero hWord

example
    (n t : Nat) (hn : 0<n) (ht : 3≤t)
    (q p : Nat→Nat) (Q P : Nat)
    (hq : Canonical (orbit n (t-1)) q Q)
    (hp : Canonical (orbit n t) p P) (hP : 3≤P)
    (hWord : columnSum p P 0=5 ∧ columnSum p P 1=4 ∧ columnSum p P 2=15) :
    5≤P ∧ 4≤Q ∧ carry (columnSum q Q) Q=1 ∧ P=Q+1 ∧
      nextWidth (columnSum q Q) Q=P ∧
      (∀ i, i<P → nextColumns (columnSum q Q) Q i=columnSum p P i) :=
  five_four_fifteen_incoming_growing n t hn ht q p Q P hq hp hP hWord

#print axioms P196.Direct196Nongrowth.FiveFourFifteenIncomingGrowing.no_output_prefix_one_six_three
#print axioms P196.Direct196Nongrowth.FiveFourFifteenIncomingGrowing.numeric_after_two_no_two_twelve_seven
#print axioms P196.Direct196Nongrowth.FiveFourFifteenIncomingGrowing.nongrowing_five_four_fifteen_inverse
#print axioms P196.Direct196Nongrowth.FiveFourFifteenIncomingGrowing.five_four_fifteen_incoming_growing
