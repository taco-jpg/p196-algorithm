import SeventeenSameHistory

open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenSameHistory
set_option autoImplicit false
set_option Elab.async false

example
    (A P U : Nat → Nat) (V W L : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U) (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hV : 24 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hA0 : A 0 = 9) (hA22 : A 22 = 3 + 9 * carry A (V - 22))
    (hAl23 : carry A 23 = carry A (V - 22)) (hPl23 : carry P 23 = 1)
    (hpLow : 2 ≤ P 23) (hpHigh : P 23 ≤ 9)
    (hU23 : U 23 = (P 23 + 1) % 10 + 9)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0) (hcR : carry (R U L) L = 0)
    (hU22 : U 22 = 6) (hT22 : T U L 22 = 13) (hR22 : R U L 22 = 8)
    (hUh23 : carry U (L - 23) = 1) (hTh23 : carry (T U L) (L - 23) = 1)
    (hRh23 : carry (R U L) (L - 23) = 0)
    (hFuture : Q U L 23 ≠ 0 ∧
      (Q U L 23 = 3 → Q U L 24 ≠ 9) ∧
      (Q U L 23 = 4 → ¬ (Q U L 24 = 0 ∨ Q U L 24 = 1 ∨ (14 ≤ Q U L 24 ∧ Q U L 24 ≤ 18))) ∧
      (Q U L 23 = 13 → ¬ (2 ≤ Q U L 24 ∧ Q U L 24 ≤ 17)) ∧
      (Q U L 23 = 18 → Q U L 24 ≠ 18)) :
    U 23 ≠ 14 ∧ Q U L 23 ≠ 3 ∧ Q U L 23 ≠ 4 ∧ Q U L 23 ≠ 13 ∧ Q U L 23 ≠ 18 :=
  same_history_five_exclusions A P U V W L hA hP hU hT hR hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA22 hAl23 hPl23 hpLow hpHigh hU23 hcU hcT hcR hU22 hT22 hR22 hUh23 hTh23 hRh23 hFuture

#print axioms same_history_five_exclusions
