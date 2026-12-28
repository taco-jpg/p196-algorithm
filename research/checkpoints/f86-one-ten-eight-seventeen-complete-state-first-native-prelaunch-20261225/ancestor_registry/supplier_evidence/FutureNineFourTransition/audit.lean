import FutureNineFourTransition
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineSevenTransition
open P196.Research.FutureNineTwoTransition P196.Research.FutureNineFourTransition
set_option autoImplicit false
set_option Elab.async false

example
    (U : Nat → Nat) (L i : Nat)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hi : i + 1 < L)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0) (hQ1 : carry (Q U L) L = 1)
    (hB0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hRun : FourFrame U L i) :
    FourNextRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) ∧
    (Q U L (i + 1) = 9 →
      StateFrame U L (i + 1) 2 4 9 0 1 0 0 0 1 ∨
      StateFrame U L (i + 1) 3 6 14 0 1 0 0 1 1 ∨
      StateFrame U L (i + 1) 4 9 9 0 1 0 1 0 1) := same_four_frame_next_rows U L i hU hT hR hQ hB hi hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hRun

example
    (U : Nat → Nat) (L i : Nat)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hi : i + 1 < L)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0) (hQ1 : carry (Q U L) L = 1)
    (hB0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hRun : (U i = 4 ∧ T U L i = 9 ∧ R U L i = 9 ∧
  carry U i = 1 ∧ carry (T U L) i = 1 ∧ carry (R U L) i = 0 ∧
  carry U (L - (i + 1)) = 0 ∧ carry (T U L) (L - (i + 1)) = 0 ∧
  carry (R U L) (L - (i + 1)) = 1 ∧ ((Q U L) i = 9 ∧ carry (Q U L) i = 0 ∧ carry (Q U L) (L - i) = 1 ∧
  nextColumns (Q U L) L i = 9 ∧ carry (nextColumns (Q U L) L) i = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) i = 0))) :
    (((U (i + 1)) = 2 ∧ (T U L (i + 1)) = 4 ∧ (R U L (i + 1)) = 9 ∧ (Q U L (i + 1)) = 9 ∧ (carry U (L - (i + 2))) = 0 ∧ (carry (T U L) (L - (i + 2))) = 0 ∧ (carry (R U L) (L - (i + 2))) = 1) ∨
  ((U (i + 1)) = 3 ∧ (T U L (i + 1)) = 6 ∧ (R U L (i + 1)) = 14 ∧ (Q U L (i + 1)) = 9 ∧ (carry U (L - (i + 2))) = 0 ∧ (carry (T U L) (L - (i + 2))) = 1 ∧ (carry (R U L) (L - (i + 2))) = 1) ∨
  ((U (i + 1)) = 4 ∧ (T U L (i + 1)) = 8 ∧ (R U L (i + 1)) = 17 ∧ (Q U L (i + 1)) = 14 ∧ (carry U (L - (i + 2))) = 0 ∧ (carry (T U L) (L - (i + 2))) = 0 ∧ (carry (R U L) (L - (i + 2))) = 0) ∨
  ((U (i + 1)) = 4 ∧ (T U L (i + 1)) = 8 ∧ (R U L (i + 1)) = 17 ∧ (Q U L (i + 1)) = 15 ∧ (carry U (L - (i + 2))) = 0 ∧ (carry (T U L) (L - (i + 2))) = 0 ∧ (carry (R U L) (L - (i + 2))) = 1) ∨
  ((U (i + 1)) = 4 ∧ (T U L (i + 1)) = 8 ∧ (R U L (i + 1)) = 18 ∧ (Q U L (i + 1)) = 16 ∧ (carry U (L - (i + 2))) = 0 ∧ (carry (T U L) (L - (i + 2))) = 1 ∧ (carry (R U L) (L - (i + 2))) = 0) ∨
  ((U (i + 1)) = 4 ∧ (T U L (i + 1)) = 9 ∧ (R U L (i + 1)) = 9 ∧ (Q U L (i + 1)) = 9 ∧ (carry U (L - (i + 2))) = 1 ∧ (carry (T U L) (L - (i + 2))) = 0 ∧ (carry (R U L) (L - (i + 2))) = 1)) ∧
    (Q U L (i + 1) = 9 →
      (U (i + 1) = 2 ∧ T U L (i + 1) = 4 ∧ R U L (i + 1) = 9 ∧
  carry U (i + 1) = 0 ∧ carry (T U L) (i + 1) = 1 ∧ carry (R U L) (i + 1) = 0 ∧
  carry U (L - ((i + 1) + 1)) = 0 ∧ carry (T U L) (L - ((i + 1) + 1)) = 0 ∧
  carry (R U L) (L - ((i + 1) + 1)) = 1 ∧ ((Q U L) (i + 1) = 9 ∧ carry (Q U L) (i + 1) = 0 ∧ carry (Q U L) (L - (i + 1)) = 1 ∧
  nextColumns (Q U L) L (i + 1) = 9 ∧ carry (nextColumns (Q U L) L) (i + 1) = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (i + 1) = 0)) ∨
      (U (i + 1) = 3 ∧ T U L (i + 1) = 6 ∧ R U L (i + 1) = 14 ∧
  carry U (i + 1) = 0 ∧ carry (T U L) (i + 1) = 1 ∧ carry (R U L) (i + 1) = 0 ∧
  carry U (L - ((i + 1) + 1)) = 0 ∧ carry (T U L) (L - ((i + 1) + 1)) = 1 ∧
  carry (R U L) (L - ((i + 1) + 1)) = 1 ∧ ((Q U L) (i + 1) = 9 ∧ carry (Q U L) (i + 1) = 0 ∧ carry (Q U L) (L - (i + 1)) = 1 ∧
  nextColumns (Q U L) L (i + 1) = 9 ∧ carry (nextColumns (Q U L) L) (i + 1) = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (i + 1) = 0)) ∨
      (U (i + 1) = 4 ∧ T U L (i + 1) = 9 ∧ R U L (i + 1) = 9 ∧
  carry U (i + 1) = 0 ∧ carry (T U L) (i + 1) = 1 ∧ carry (R U L) (i + 1) = 0 ∧
  carry U (L - ((i + 1) + 1)) = 1 ∧ carry (T U L) (L - ((i + 1) + 1)) = 0 ∧
  carry (R U L) (L - ((i + 1) + 1)) = 1 ∧ ((Q U L) (i + 1) = 9 ∧ carry (Q U L) (i + 1) = 0 ∧ carry (Q U L) (L - (i + 1)) = 1 ∧
  nextColumns (Q U L) L (i + 1) = 9 ∧ carry (nextColumns (Q U L) L) (i + 1) = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (i + 1) = 0))) := same_four_frame_next_rows U L i hU hT hR hQ hB hi hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hRun

#print axioms same_four_frame_next_rows

