import SeventeenOneU26OneComplementaryConvergence34
namespace P196.Research.SeventeenOneU26OneComplementaryConvergence34Audit
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
set_option autoImplicit false
set_option Elab.async false
theorem audit_same_u26_one_sixteen_path_converges34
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
    (hRh26 : carry (R U L) (L - 26) = 1) (hU26 : U 26 = 1) (hU27nine : U 27 = 9) :
    U 28=12 → U 29=9 → U 31=9 → P 31=16 → U 32=9 → U 33=9 →
      36≤V ∧ 38≤L ∧ P 33=7 ∧ A 33=5+9*carry A (V-33) ∧ carry A 34=carry A (V-33) ∧
      P 34=11 ∧ A 34=6+9*carry A (V-34) ∧ carry A 35=carry A (V-34) ∧
      T U L 33=9 ∧ R U L 33=9 ∧ Q U L 33=9 ∧
      U 34=9 ∧ T U L 34=9 ∧ R U L 34=9 ∧ Q U L 34=9 ∧
      carry U 34=1 ∧ carry (T U L) 34=0 ∧ carry (R U L) 34=1 ∧
      carry U (L-35)=0 ∧ carry (T U L) (L-35)=1 ∧ carry (R U L) (L-35)=0 ∧
      carry (Q U L) 34=1 ∧ carry (Q U L) (L-34)=carry (Q U L) (L-29) ∧
      nextColumns (Q U L) L 34=(9+carry (Q U L) (L-29))%10 ∧
      carry (nextColumns (Q U L) L) 34=0 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L+1)) 34=1-carry (Q U L) (L-29) :=
  P196.Research.SeventeenOneU26OneComplementaryConvergence34.same_u26_one_sixteen_path_converges34 A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine
#print axioms audit_same_u26_one_sixteen_path_converges34
theorem audit_same_u26_one_two_nines_converge34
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
    (hRh26 : carry (R U L) (L - 26) = 1) (hU26 : U 26 = 1) (hU27nine : U 27 = 9) :
    U 28=12 → U 29=9 → U 31=9 → U 32=9 → U 33=9 →
      36≤V ∧ 38≤L ∧ P 33=7 ∧ A 33=5+9*carry A (V-33) ∧ carry A 34=carry A (V-33) ∧
      P 34=11 ∧ A 34=6+9*carry A (V-34) ∧ carry A 35=carry A (V-34) ∧
      T U L 33=9 ∧ R U L 33=9 ∧ Q U L 33=9 ∧
      U 34=9 ∧ T U L 34=9 ∧ R U L 34=9 ∧ Q U L 34=9 ∧
      carry U 34=1 ∧ carry (T U L) 34=0 ∧ carry (R U L) 34=1 ∧
      carry U (L-35)=0 ∧ carry (T U L) (L-35)=1 ∧ carry (R U L) (L-35)=0 ∧
      carry (Q U L) 34=1 ∧ carry (Q U L) (L-34)=carry (Q U L) (L-29) ∧
      nextColumns (Q U L) L 34=(9+carry (Q U L) (L-29))%10 ∧
      carry (nextColumns (Q U L) L) 34=0 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L+1)) 34=1-carry (Q U L) (L-29) :=
  P196.Research.SeventeenOneU26OneComplementaryConvergence34.same_u26_one_two_nines_converge34 A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine
#print axioms audit_same_u26_one_two_nines_converge34
end P196.Research.SeventeenOneU26OneComplementaryConvergence34Audit
