import NormalSixteenExit
namespace P196.Research.NormalSixteenExitAudit
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24 P196.Research.NormalSixteenExit
set_option autoImplicit false
set_option Elab.async false

theorem literal_same_normal_sixteen_exit
    (A P U : Nat → Nat) (V W L i base : Nat)
    (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hWV : W = V + 1) (hLW : L = W + 1) (hi : i < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0)
    (hA0 : A 0 ≤ 9) (hBase : base = 3 ∨ base = 5)
    (hMatch : (A i = base + 9 * carry A (V - i) ∧ carry A (i + 1) = carry A (V - i)))
    (hPi : P i = 9) (hPl : carry P (i + 1) = 1)
    (hPh : carry P (W - (i + 1)) = 0)
    (hUi : U i = 9) (hTi : T U L i = 9) (hRi : R U L i = 18)
    (_hQi : Q U L i = 16)
    (hUl : carry U i = 0) (hTl : carry (T U L) i = 0)
    (hRl : carry (R U L) i = 0)
    (hUh : carry U (L - (i + 1)) = 1)
    (hTh : carry (T U L) (L - (i + 1)) = 0)
    (hRh : carry (R U L) (L - (i + 1)) = 0) :
    i + 1 < V ∧ base = 3 ∧ U (i + 1) = 12 ∧ P (i + 1) = 2 ∧ A (i + 1) = 9 ∧
    carry A (V - i) = 1 ∧ carry A (V - (i + 1)) = 0 ∧
    carry A (V - (i + 2)) = 0 ∧ carry A (i + 2) = 1 ∧
    T U L (i + 1) = 4 ∧ carry U (L - (i + 2)) = 0 ∧
    carry U (i + 1) = 0 ∧ carry (T U L) (i + 1) = 0 ∧
    carry (R U L) (i + 1) = 1 ∧
    ((R U L (i + 1) = 8 ∧ Q U L (i + 1) = 17 ∧ carry (T U L) (L - (i + 2)) = 0 ∧ carry (R U L) (L - (i + 2)) = 0) ∨
     (R U L (i + 1) = 8 ∧ Q U L (i + 1) = 18 ∧ carry (T U L) (L - (i + 2)) = 0 ∧ carry (R U L) (L - (i + 2)) = 1) ∨
     (R U L (i + 1) = 9 ∧ Q U L (i + 1) = 9 ∧ carry (T U L) (L - (i + 2)) = 1 ∧ carry (R U L) (L - (i + 2)) = 0)) :=
  same_normal_sixteen_exit A P U V W L i base hA hP hU hT hR hWV hLW hi hGrowA hGrowP hAP hPU hU0 hT0 hR0 hA0 hBase hMatch hPi hPl hPh hUi hTi hRi _hQi hUl hTl hRl hUh hTh hRh

#print axioms literal_same_normal_sixteen_exit

theorem literal_same_u26_nine_one_nine_forces_twelve
    (A P U : Nat → Nat) (V W L : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hV : 26 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hA0 : A 0 = 9) (hA24 : A 24 = 1 + 9 * carry A (V - 24))
    (hAl25 : carry A 25 = carry A (V - 24))
    (hP25 : P 25 = 2 ∨ P 25 = 11) (hPl25 : carry P 25 = 0)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0) (hcQ : carry (Q U L) L = 1)
    (hcB : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hcC : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hQ20 : Q U L 20 = 12) (hQ21 : Q U L 21 = 10) (hQ22 : Q U L 22 = 17)
    (hQ23 : Q U L 23 = 1) (hQ24 : Q U L 24 = 9) (hQ25 : Q U L 25 = 9)
    (hU24 : U 24 = 17) (hT24 : T U L 24 = 14)
    (hR23 : R U L 23 = 0) (hR24 : R U L 24 = 9)
    (hU25 : U 25 = 9) (hT25 : T U L 25 = 9) (hR25 : R U L 25 = 9)
    (hUh26 : carry U (L - 26) = 0)
    (hTh26 : carry (T U L) (L - 26) = 0)
    (hRh26 : carry (R U L) (L - 26) = 1) (hU26 : U 26 = 9) (hOne : U 28 = 1) (hNine : U 29 = 9) :
    P 25 = 11 ∧ 31 ≤ V ∧ 33 ≤ L ∧ P 28 = 9 ∧ P 29 = 9 ∧ Q U L 29 = 16 ∧
    (A 29 = 3 + 9 * carry A (V - 29) ∧ carry A (29 + 1) = carry A (V - 29)) ∧ U 30 = 12 ∧ P 30 = 2 ∧ A 30 = 9 ∧
    carry A (V - 29) = 1 ∧ carry A (V - 30) = 0 ∧ carry A (V - 31) = 0 ∧
    carry A 31 = 1 ∧ T U L 30 = 4 ∧ carry U (L - 31) = 0 ∧
    carry U 30 = 0 ∧ carry (T U L) 30 = 0 ∧ carry (R U L) 30 = 1 ∧
    ((R U L 30 = 8 ∧ Q U L 30 = 17 ∧ carry (T U L) (L - 31) = 0 ∧ carry (R U L) (L - 31) = 0) ∨
     (R U L 30 = 8 ∧ Q U L 30 = 18 ∧ carry (T U L) (L - 31) = 0 ∧ carry (R U L) (L - 31) = 1) ∨
     (R U L 30 = 9 ∧ Q U L 30 = 9 ∧ carry (T U L) (L - 31) = 1 ∧ carry (R U L) (L - 31) = 0)) :=
  same_u26_nine_one_nine_forces_twelve A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne hNine

#print axioms literal_same_u26_nine_one_nine_forces_twelve
end P196.Research.NormalSixteenExitAudit
