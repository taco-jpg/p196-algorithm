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
    4 ≤ K ∧
    ∀ i, i < L+1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L+1))
        (L+1) i ≤ 9 :=
  P196.Actual196NongrowthAdjacency.ZeroFourCanonicalHistory.canonical_eighth_zero_four_context n d K hcan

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
  P196.Actual196NongrowthAdjacency.ZeroFourCanonicalHistory.canonical_eighth_palindrome_zero_four n d K hcan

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
    12 ≤ K ∧
    (U 3,Q U L 3,carry U (L-4),carry (T U L) (L-4),carry (R U L) (L-4))
      = (3,14,1,1,0) ∧
    (((P 4,U 4,Q U L 4,carry U (L-5),carry (T U L) (L-5),carry (R U L) (L-5))
        = (5,15,4,0,1,1) ∧
      ((U 5,Q U L 5,carry U (L-6),carry (T U L) (L-6),carry (R U L) (L-6))
          = (6,9,1,0,1) ∨
       (U 5,Q U L 5,carry U (L-6),carry (T U L) (L-6),carry (R U L) (L-6))
          = (7,5,0,1,1) ∨
       (U 5,Q U L 5,carry U (L-6),carry (T U L) (L-6),carry (R U L) (L-6))
          = (7,9,1,1,1) ∨
       (U 5,Q U L 5,carry U (L-6),carry (T U L) (L-6),carry (R U L) (L-6))
          = (8,14,1,0,0))) ∨
     ((P 4,U 4,Q U L 4,carry U (L-5),carry (T U L) (L-5),carry (R U L) (L-5))
        = (6,16,13,1,0,0) ∧
      ((U 5,Q U L 5,carry U (L-6),carry (T U L) (L-6),carry (R U L) (L-6))
          = (9,5,1,1,1) ∨
       (U 5,Q U L 5,carry U (L-6),carry (T U L) (L-6),carry (R U L) (L-6))
          = (11,14,0,0,0)))) :=
  P196.Actual196NongrowthAdjacency.ZeroFourCanonicalHistory.canonical_eighth_palindrome_zero_four_sixth n d K hcan

#print axioms P196.Actual196NongrowthAdjacency.ZeroFourCanonicalHistory.canonical_eighth_zero_four_context
#print axioms P196.Actual196NongrowthAdjacency.ZeroFourCanonicalHistory.canonical_eighth_palindrome_zero_four

#print axioms P196.Actual196NongrowthAdjacency.ZeroFourCanonicalHistory.canonical_eighth_palindrome_zero_four_sixth
