import P196.Actual196NongrowthAdjacency.ZeroFourCanonicalHistory

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
set_option autoImplicit false
set_option Elab.async false

example
    (n : Nat) (d : Nat → Nat) (K : Nat) (hcan : Canonical n d K) :
    let P := columnSum d K
    let U := nextColumns P K
    let L := nextWidth P K
    3 ≤ L →
    carry U L = 0 →
    carry (T U L) L = 0 →
    carry (R U L) L = 0 →
    Q U L 0 = 11 →
    U 1 = 7 →
    (U 2 = 10 ∨ U 2 = 11) →
    Q U L 1 = 0 →
    Q U L 2 = 4 →
    carry (Q U L) L = 1 →
    carry (nextColumns (Q U L) L) (L+1) = 0 →
    carry (nextColumns (nextColumns (Q U L) L) (L+1)) (L+1) = 0 →
    carry (nextColumns (nextColumns (nextColumns (Q U L) L) (L+1))
      (L+1)) (L+1) = 0 →
    Palindrome (orbit n 8) →
    carry P K = 1 ∧ P 0 = 10 ∧ (P 1 = 6 ∨ P 1 = 15) ∧
    P 2 = 13 ∧ P 3 = 9 ∧ carry P (K-4) = 0 ∧
    (U 3,Q U L 3,carry U (L-4),carry (T U L) (L-4),carry (R U L) (L-4))
      = (3,14,1,1,0) :=
  P196.Actual196NongrowthAdjacency.ZeroFourCanonicalHistory.canonical_eighth_palindrome_zero_four
    n d K hcan

#print axioms P196.Actual196NongrowthAdjacency.ZeroFourCanonicalHistory.canonical_eighth_palindrome_zero_four
