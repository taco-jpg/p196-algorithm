import P196.Direct196Nongrowth.TenZeroNineThirdGrowingBound
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (N : Nat)
    (hq : Admissible N q) (hN : 3 ≤ N) (hGrow : carry q N=1)
    (h0 : nextColumns q N 0=10)
    (h1 : nextColumns q N 1=0 ∨ nextColumns q N 1=9) :
    nextColumns q N 2 ≤ 10 :=
  P196.Direct196Nongrowth.TenZeroNineThirdGrowingBound.growing_ten_zero_nine_third_le_ten q N hq hN hGrow h0 h1

example (n t : Nat) (hn : 0<n) (ht : 1≤t)
    (m l : Nat → Nat) (M L : Nat)
    (hm : Canonical (orbit n (t-1)) m M)
    (hl : Canonical (orbit n t) l L) (hL : 3≤L)
    (hWord : columnSum l L 0=10 ∧
      (columnSum l L 1=0 ∨ columnSum l L 1=9) ∧ columnSum l L 2=11) :
    4≤L ∧ 4≤M ∧ carry (columnSum m M) M=0 ∧ M=L ∧
      nextWidth (columnSum m M) M=L ∧
      (∀ i, i<L → nextColumns (columnSum m M) M i=columnSum l L i) :=
  P196.Direct196Nongrowth.TenZeroNineThirdGrowingBound.numeric_ten_zero_nine_eleven_nongrowing n t hn ht m l M L hm hl hL hWord

#print axioms P196.Direct196Nongrowth.TenZeroNineThirdGrowingBound.growing_ten_zero_nine_third_le_ten
#print axioms P196.Direct196Nongrowth.TenZeroNineThirdGrowingBound.numeric_ten_zero_nine_eleven_nongrowing
