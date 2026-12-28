import SeventeenOneU26OneForward27

open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
set_option autoImplicit false
set_option Elab.async false

example
    (A P U : Nat → Nat) (V W L : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hV : 26 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hA0 : A 0 = 9)
    (hA24 : A 24 = 1 + 9 * carry A (V - 24))
    (hAl25 : carry A 25 = carry A (V - 24))
    (hP25 : P 25 = 2 ∨ P 25 = 11) (hPl25 : carry P 25 = 0)
    (hU26 : U 26 = 1) :
    29 ≤ V ∧ 31 ≤ L ∧ P 25 = 11 ∧ A 25 = 9 ∧ A 26 = 9 ∧
    carry A 26 = 0 ∧ carry A 27 = 0 ∧
    carry A (V - 26) = 1 ∧ carry A (V - 27) = 1 ∧
    P 26 = 9 ∧ carry P 26 = 1 ∧ carry P 27 = 1 ∧
    carry P (W - 26) = 0 ∧ carry P (W - 27) = 0 ∧
    P 27 = A 27 % 10 ∧ P 27 ≤ 9 ∧
    U 27 = (P 27 + 1) % 10 + 9 :=
  P196.Research.SeventeenOneU26OneForward27.same_u26_one_ancestor27
    A P U V W L hA hP hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hU26

#print axioms P196.Research.SeventeenOneU26OneForward27.same_u26_one_ancestor27

example
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q)
    (hB : Admissible (L + 1) (nextColumns q L))
    (hL : 28 ≤ L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (h20 : q 20 = 12) (h21 : q 21 = 10) (h22 : q 22 = 17)
    (h23 : q 23 = 1) (h24 : q 24 = 9) (h25 : q 25 = 9) (h26 : q 26 = 9) :
    q 27 = 9 ∨ q 27 = 14 ∨ q 27 = 15 ∨ q 27 = 16 :=
  P196.Research.SeventeenOneU26OneForward27.one_nine_nine_nine_future27_values
    q L hq hB hL hg hB0 hC0 hsmall h20 h21 h22 h23 h24 h25 h26

#print axioms P196.Research.SeventeenOneU26OneForward27.one_nine_nine_nine_future27_values

example
    (u t r q a b c : Nat)
    (hu : 9 ≤ u) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (huHigh : (u + a) / 10 = 1)
    (htHigh : (t + b) / 10 = 0)
    (hrHigh : (r + c) / 10 = 1)
    (ht : t = u % 10 + (u + a) % 10)
    (hr : r = t % 10 + (t + b) % 10)
    (hq : q = r % 10 + (r + c) % 10)
    (hValues : q = 9 ∨ q = 14 ∨ q = 15 ∨ q = 16) :
    (u = 9 ∧ t = 9 ∧ r = 18 ∧ q = 16 ∧ a = 1 ∧ b = 0 ∧ c = 0) ∨
    (u = 12 ∧ t = 4 ∧ r = 9 ∧ q = 9 ∧ a = 0 ∧ b = 1 ∧ c = 1) ∨
    (u = 13 ∧ t = 7 ∧ r = 14 ∧ q = 9 ∧ a = 1 ∧ b = 0 ∧ c = 1) ∨
    (u = 14 ∧ t = 8 ∧ r = 17 ∧ q = 14 ∧ a = 0 ∧ b = 1 ∧ c = 0) ∨
    (u = 14 ∧ t = 8 ∧ r = 17 ∧ q = 15 ∧ a = 0 ∧ b = 1 ∧ c = 1) ∨
    (u = 14 ∧ t = 9 ∧ r = 18 ∧ q = 16 ∧ a = 1 ∧ b = 0 ∧ c = 0) :=
  P196.Research.SeventeenOneU26OneForward27.u26_one_correlated27_rows
    u t r q a b c hu ha hb hc huHigh htHigh hrHigh ht hr hq hValues

#print axioms P196.Research.SeventeenOneU26OneForward27.u26_one_correlated27_rows

example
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
    (hRh26 : carry (R U L) (L - 26) = 1) (hU26 : U 26 = 1) :
    29 ≤ V ∧ 31 ≤ L ∧ (
    (A 27 = 9 ∧ P 27 = 9 ∧ U 27 = 9 ∧ T U L 27 = 9 ∧ R U L 27 = 18 ∧ Q U L 27 = 16 ∧ carry U (L - 28) = 1 ∧ carry (T U L) (L - 28) = 0 ∧ carry (R U L) (L - 28) = 0) ∨
    (A 27 = 12 ∧ P 27 = 2 ∧ U 27 = 12 ∧ T U L 27 = 4 ∧ R U L 27 = 9 ∧ Q U L 27 = 9 ∧ carry U (L - 28) = 0 ∧ carry (T U L) (L - 28) = 1 ∧ carry (R U L) (L - 28) = 1) ∨
    (A 27 = 13 ∧ P 27 = 3 ∧ U 27 = 13 ∧ T U L 27 = 7 ∧ R U L 27 = 14 ∧ Q U L 27 = 9 ∧ carry U (L - 28) = 1 ∧ carry (T U L) (L - 28) = 0 ∧ carry (R U L) (L - 28) = 1) ∨
    (A 27 = 14 ∧ P 27 = 4 ∧ U 27 = 14 ∧ T U L 27 = 8 ∧ R U L 27 = 17 ∧ Q U L 27 = 14 ∧ carry U (L - 28) = 0 ∧ carry (T U L) (L - 28) = 1 ∧ carry (R U L) (L - 28) = 0) ∨
    (A 27 = 14 ∧ P 27 = 4 ∧ U 27 = 14 ∧ T U L 27 = 8 ∧ R U L 27 = 17 ∧ Q U L 27 = 15 ∧ carry U (L - 28) = 0 ∧ carry (T U L) (L - 28) = 1 ∧ carry (R U L) (L - 28) = 1) ∨
    (A 27 = 14 ∧ P 27 = 4 ∧ U 27 = 14 ∧ T U L 27 = 9 ∧ R U L 27 = 18 ∧ Q U L 27 = 16 ∧ carry U (L - 28) = 1 ∧ carry (T U L) (L - 28) = 0 ∧ carry (R U L) (L - 28) = 0)) :=
  P196.Research.SeventeenOneU26OneForward27.same_u26_one_forward27
    A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26

#print axioms P196.Research.SeventeenOneU26OneForward27.same_u26_one_forward27


