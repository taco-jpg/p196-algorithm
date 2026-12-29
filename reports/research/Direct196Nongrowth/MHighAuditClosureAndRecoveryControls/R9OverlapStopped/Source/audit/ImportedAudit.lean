import P196.Direct196Nongrowth.NineZeroNineTenFourZeroParents
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.NineZeroNineTenFourZeroParents
set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (N : Nat)
    (hq : Admissible N q) (hN : 2 ≤ N)
    (h0 : nextColumns q N 0=9) (h1 : nextColumns q N 1=0) :
    carry q N=0 :=
  nine_zero_output_nongrowing q N hq hN h0 h1

example (q : Nat → Nat) (N : Nat)
    (hq : Admissible N q) (hN : 6 ≤ N)
    (hWord : nextColumns q N 0=9 ∧ nextColumns q N 1=0 ∧
      nextColumns q N 2=9 ∧ nextColumns q N 3=10 ∧
      nextColumns q N 4=4 ∧ nextColumns q N 5=0) :
    carry q N=0 ∧
      q 0=4 ∧ q 1=10 ∧ q 2=4 ∧ q 3=5 ∧ q 4=2 ∧ q 5=0 ∧
      carry q 1=0 ∧ carry q 2=1 ∧ carry q 3=0 ∧
      carry q 4=0 ∧ carry q 5=0 ∧ carry q 6=0 ∧
      backCarry q N 1=1 ∧ backCarry q N 2=0 ∧ backCarry q N 3=0 ∧
      backCarry q N 4=0 ∧ backCarry q N 5=0 ∧ backCarry q N 6=0 :=
  nine_zero_nine_ten_four_zero_profile q N hq hN hWord

example
    (n t : Nat) (hn : 0<n) (ht : 1≤t)
    (s r : Nat → Nat) (S R : Nat)
    (hs : Canonical (orbit n (t-1)) s S)
    (hr : Canonical (orbit n t) r R) (hR : 6≤R)
    (hWord : columnSum r R 0=9 ∧ columnSum r R 1=0 ∧
      columnSum r R 2=9 ∧ columnSum r R 3=10 ∧
      columnSum r R 4=4 ∧ columnSum r R 5=0) :
    11≤R ∧ 11≤S ∧ carry (columnSum s S) S=0 ∧ S=R ∧
      nextWidth (columnSum s S) S=R ∧
      (∀ i, i<R → nextColumns (columnSum s S) S i=columnSum r R i) ∧
      columnSum s S 0=4 ∧ columnSum s S 1=10 ∧ columnSum s S 2=4 ∧
      columnSum s S 3=5 ∧ columnSum s S 4=2 ∧ columnSum s S 5=0 ∧
      carry (columnSum s S) 1=0 ∧ carry (columnSum s S) 2=1 ∧
      carry (columnSum s S) 3=0 ∧ carry (columnSum s S) 4=0 ∧
      carry (columnSum s S) 5=0 ∧ carry (columnSum s S) 6=0 ∧
      backCarry (columnSum s S) S 1=1 ∧ backCarry (columnSum s S) S 2=0 ∧
      backCarry (columnSum s S) S 3=0 ∧ backCarry (columnSum s S) S 4=0 ∧
      backCarry (columnSum s S) S 5=0 ∧ backCarry (columnSum s S) S 6=0 :=
  canonical_nine_zero_nine_ten_four_zero_parents n t hn ht s r S R hs hr hR hWord

#print axioms P196.Direct196Nongrowth.NineZeroNineTenFourZeroParents.nine_zero_output_nongrowing
#print axioms P196.Direct196Nongrowth.NineZeroNineTenFourZeroParents.nine_zero_nine_ten_four_zero_profile
#print axioms P196.Direct196Nongrowth.NineZeroNineTenFourZeroParents.canonical_nine_zero_nine_ten_four_zero_parents
