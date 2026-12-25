import P196.Actual196NongrowthAdjacency.ZeroFourFutureFourth

open DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false

example
    (Q : Nat → Nat) (L : Nat) (hQ : Admissible L Q) (hL : 4 ≤ L)
    (hQ0 : Q 0 = 11) (hQ1 : Q 1 = 0) (hQ2 : Q 2 = 4)
    (hg : carry Q L = 1)
    (hA : carry (nextColumns Q L) (L+1) = 0)
    (hB : carry (nextColumns (nextColumns Q L) (L+1)) (L+1) = 0)
    (hS2 : nextColumns (nextColumns (nextColumns Q L) (L+1)) (L+1) 2 ≤ 9) :
    Q 3 ∈ [5,9,14] :=
  P196.Actual196NongrowthAdjacency.ZeroFourFutureFourth.shared_future_fourth
    Q L hQ hL hQ0 hQ1 hQ2 hg hA hB hS2

#print axioms P196.Actual196NongrowthAdjacency.ZeroFourFutureFourth.shared_future_fourth

