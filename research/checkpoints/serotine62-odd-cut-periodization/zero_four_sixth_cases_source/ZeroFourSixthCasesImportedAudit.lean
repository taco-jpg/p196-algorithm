import P196.Actual196NongrowthAdjacency.ZeroFourSixthCases

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
set_option autoImplicit false
set_option Elab.async false

example
    (Q : Nat → Nat) (L : Nat) (hQ : Admissible L Q) (hL : 6 ≤ L)
    (hQ0 : Q 0 = 11) (hQ1 : Q 1 = 0) (hQ2 : Q 2 = 4)
    (hQ3 : Q 3 = 14) (hQ4 : Q 4 = 4 ∨ Q 4 = 13)
    (hg : carry Q L = 1)
    (hA : carry (nextColumns Q L) (L+1) = 0)
    (hB : carry (nextColumns (nextColumns Q L) (L+1)) (L+1) = 0)
    (hS2 : nextColumns (nextColumns (nextColumns Q L) (L+1)) (L+1) 2 ≤ 9) :
    (Q 4 = 4 ∧ Q 5 ∈ [5,9,14]) ∨
    (Q 4 = 13 ∧ Q 5 ∈ [5,14]) :=
  P196.Actual196NongrowthAdjacency.ZeroFourSixthCases.shared_future_sixth
    Q L hQ hL hQ0 hQ1 hQ2 hQ3 hQ4 hg hA hB hS2

example
    (P : Nat → Nat) (K : Nat) (hP : Admissible K P) (hK : 4 ≤ K) :
    let U := nextColumns P K
    let L := nextWidth P K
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
    nextColumns (nextColumns (nextColumns (Q U L) L) (L+1)) (L+1) 2 ≤ 9 →
    11 ≤ K ∧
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
  P196.Actual196NongrowthAdjacency.ZeroFourSixthCases.same_history_correlated_sixth
    P K hP hK

#print axioms P196.Actual196NongrowthAdjacency.ZeroFourSixthCases.shared_future_sixth
#print axioms P196.Actual196NongrowthAdjacency.ZeroFourSixthCases.same_history_correlated_sixth
