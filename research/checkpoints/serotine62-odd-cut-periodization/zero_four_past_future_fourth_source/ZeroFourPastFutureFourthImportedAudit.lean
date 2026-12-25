import P196.Actual196NongrowthAdjacency.ZeroFourPastFutureFourth

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
set_option autoImplicit false
set_option Elab.async false

example
    (U : Nat → Nat) (L : Nat) (hU : Admissible L U) (hL : 4 ≤ L)
    (hcU : carry U L = 0)
    (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hQ0 : Q U L 0 = 11)
    (hUone : U 1 = 7) (hUtwo : U 2 = 10 ∨ U 2 = 11)
    (hQone : Q U L 1 = 0) (hQtwo : Q U L 2 = 4)
    (hg : carry (Q U L) L = 1)
    (hA : carry (nextColumns (Q U L) L) (L+1) = 0)
    (hB : carry (nextColumns (nextColumns (Q U L) L) (L+1)) (L+1) = 0)
    (hS2 : nextColumns (nextColumns (nextColumns (Q U L) L) (L+1))
      (L+1) 2 ≤ 9) :
    U 2 = 10 ∧ T U L 2 = 0 ∧ R U L 2 = 1 ∧
    carry U (L-3) = 0 ∧ carry (T U L) (L-3) = 0 ∧
    carry (R U L) (L-3) = 1 ∧ U 3 ∈ [1,2,3] ∧
    ((U 3,Q U L 3,carry U (L-4),carry (T U L) (L-4),carry (R U L) (L-4))
        = (1,9,1,1,1) ∨
     (U 3,Q U L 3,carry U (L-4),carry (T U L) (L-4),carry (R U L) (L-4))
        = (2,5,1,0,1) ∨
     (U 3,Q U L 3,carry U (L-4),carry (T U L) (L-4),carry (R U L) (L-4))
        = (3,9,0,0,1) ∨
     (U 3,Q U L 3,carry U (L-4),carry (T U L) (L-4),carry (R U L) (L-4))
        = (3,14,1,1,0)) :=
  P196.Actual196NongrowthAdjacency.ZeroFourPastFutureFourth.same_word_past_future_fourth
    U L hU hL hcU hcT hcR hQ0 hUone hUtwo hQone hQtwo hg hA hB hS2

#print axioms P196.Actual196NongrowthAdjacency.ZeroFourPastFutureFourth.same_word_past_future_fourth
