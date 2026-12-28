import UpperTenRefinements
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24 P196.Research.NineMatchedAncestorPorts
open P196.Research.UniformOneBoundary P196.Research.NormalOneFourteenExit
open P196.Research.NormalOneFourteenCompletePorts P196.Research.FrameHighExitNext
open P196.Research.NormalOneFourteenFiltered
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

open P196.Research.NormalOneFourteenNextAncestor

open P196.Research.NormalOneFourteenWrapFilter

open P196.Research.NormalOneFourteenWrapFilter P196.Research.UpperTenSuccessor
open P196.Research.UpperTenRefinements

example
    (U : Nat → Nat) (L i : Nat)
    (hU : Admissible L U) (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hi : i + 1 < L) (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hUi : U i = 5) (hUl : carry U i = 1)
    (hTl : carry (T U L) i = 0) (hRl : carry (R U L) i = 1)
    (hfilter : ¬ HighExitBad 14 (Q U L i)) (hNext : U (i + 1) ≤ 9) :
    UpperFiveRows (T U L i) (R U L i) (Q U L i)
      (carry U (L - (i + 1))) (carry (T U L) (L - (i + 1))) (carry (R U L) (L - (i + 1))) ∧
    carry U (i + 1) = 0 ∧ carry (T U L) (i + 1) = 1 ∧ carry (R U L) (i + 1) = 0 ∧
    (U (i + 1) ≤ 1 → T U L i = 11 ∧ R U L i = 2 ∧ Q U L i = 5 ∧
      carry U (L - (i + 1)) = 0 ∧ carry (T U L) (L - (i + 1)) = 0 ∧
      carry (R U L) (L - (i + 1)) = 0) ∧
    (9 ≤ Q U L i → U (i + 1) = 9 ∧ carry U (L - (i + 2)) = 1 ∧
      UpperFiveHighProfiles (Q U L i) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
        (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2)))) :=
  same_upper_five_next_profiles U L i hU hT hR hi hcU hcT hcR hUi hUl hTl hRl hfilter hNext

example
    (U : Nat → Nat) (L i : Nat)
    (hU : Admissible L U) (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hi : i + 1 < L) (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hUi : U i = 5) (hUl : carry U i = 1)
    (hTl : carry (T U L) i = 0) (hRl : carry (R U L) i = 1)
    (hfilter : ¬ ((14 = 14 ∧ ((Q U L i) = 3 ∨ (Q U L i) = 8 ∨ (Q U L i) = 12 ∨ (Q U L i) = 17)) ∨
  (14 = 15 ∧ ((Q U L i) = 2 ∨ (Q U L i) = 7 ∨ (Q U L i) = 11 ∨ (Q U L i) = 16)) ∨
  (14 = 16 ∧ ((Q U L i) = 1 ∨ (Q U L i) = 6 ∨ (Q U L i) = 10 ∨ (Q U L i) = 15)))) (hNext : U (i + 1) ≤ 9) :
    (((T U L i) = 11 ∧ (R U L i) = 2 ∧ (Q U L i) = 5 ∧ (carry U (L - (i + 1))) = 0 ∧ (carry (T U L) (L - (i + 1))) = 0 ∧ (carry (R U L) (L - (i + 1))) = 0) ∨
  ((T U L i) = 11 ∧ (R U L i) = 2 ∧ (Q U L i) = 6 ∧ (carry U (L - (i + 1))) = 0 ∧ (carry (T U L) (L - (i + 1))) = 0 ∧ (carry (R U L) (L - (i + 1))) = 1) ∨
  ((T U L i) = 11 ∧ (R U L i) = 3 ∧ (Q U L i) = 7 ∧ (carry U (L - (i + 1))) = 0 ∧ (carry (T U L) (L - (i + 1))) = 1 ∧ (carry (R U L) (L - (i + 1))) = 0) ∨
  ((T U L i) = 12 ∧ (R U L i) = 4 ∧ (Q U L i) = 9 ∧ (carry U (L - (i + 1))) = 1 ∧ (carry (T U L) (L - (i + 1))) = 0 ∧ (carry (R U L) (L - (i + 1))) = 0) ∨
  ((T U L i) = 12 ∧ (R U L i) = 4 ∧ (Q U L i) = 10 ∧ (carry U (L - (i + 1))) = 1 ∧ (carry (T U L) (L - (i + 1))) = 0 ∧ (carry (R U L) (L - (i + 1))) = 1) ∨
  ((T U L i) = 12 ∧ (R U L i) = 5 ∧ (Q U L i) = 11 ∧ (carry U (L - (i + 1))) = 1 ∧ (carry (T U L) (L - (i + 1))) = 1 ∧ (carry (R U L) (L - (i + 1))) = 0)) ∧
    carry U (i + 1) = 0 ∧ carry (T U L) (i + 1) = 1 ∧ carry (R U L) (i + 1) = 0 ∧
    (U (i + 1) ≤ 1 → T U L i = 11 ∧ R U L i = 2 ∧ Q U L i = 5 ∧
      carry U (L - (i + 1)) = 0 ∧ carry (T U L) (L - (i + 1)) = 0 ∧
      carry (R U L) (L - (i + 1)) = 0) ∧
    (9 ≤ Q U L i → U (i + 1) = 9 ∧ carry U (L - (i + 2)) = 1 ∧
      (((Q U L i) = 9 ∧ (T U L (i + 1)) = 9 ∧ (R U L (i + 1)) = 9 ∧ (Q U L (i + 1)) = 18 ∧ (carry U (L - (i + 2))) = 1 ∧ (carry (T U L) (L - (i + 2))) = 0 ∧ (carry (R U L) (L - (i + 2))) = 0) ∨
  ((Q U L i) = 10 ∧ (T U L (i + 1)) = 9 ∧ (R U L (i + 1)) = 9 ∧ (Q U L (i + 1)) = 9 ∧ (carry U (L - (i + 2))) = 1 ∧ (carry (T U L) (L - (i + 2))) = 0 ∧ (carry (R U L) (L - (i + 2))) = 1) ∨
  ((Q U L i) = 11 ∧ (T U L (i + 1)) = 9 ∧ (R U L (i + 1)) = 0 ∧ ((Q U L (i + 1)) = 0 ∨ (Q U L (i + 1)) = 1) ∧ (carry U (L - (i + 2))) = 1 ∧ (carry (T U L) (L - (i + 2))) = 1 ∧ (carry (R U L) (L - (i + 2))) = (Q U L (i + 1))))) :=
  same_upper_five_next_profiles U L i hU hT hR hi hcU hcT hcR hUi hUl hTl hRl hfilter hNext

#print axioms same_upper_five_next_profiles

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
    (hRh26 : carry (R U L) (L - 26) = 1) (hU26 : U 26 = 9) (hOne : U 28 = 1) (hFourteen : U 29 = 14) :
    (((((((P 25 = 2 ∧ 31 ≤ V ∧ 33 ≤ L ∧ P 28 = 9 ∧ P 29 = 4 ∧ Matched A V 29 0 ∧
    carry U 30 = 1 ∧ carry (T U L) 30 = 0 ∧ carry (R U L) 30 = 1 ∧
    FourteenNextValues (Q U L 29) (U 30) ∧
    ((32 ≤ V ∧ 34 ≤ L ∧ P 30 ≤ 7 ∧ U 30 = P 30 + 4 ∧
      carry P (W - 30) = 0 ∧ Matched A V 30 (P 30)) ∨
     (Q U L 29 = 14 ∧ P 30 = 10 ∧ U 30 = 5 ∧ A 30 = 9 ∧
      carry A (V - 29) = 0 ∧ carry A (V - 30) = 1 ∧ carry A (V - 31) = 1 ∧
      carry A 31 = 0 ∧ carry P (W - 30) = 1))) ∧
    32 ≤ V ∧ 34 ≤ L ∧ FourteenAncestorRows (Q U L 29) (P 30)) ∧
    ¬ HighExitBad (Q U L 29) (Q U L 30)) ∧
    FourteenFilteredRows (Q U L 29) (U 30) (T U L 30) (R U L 30) (Q U L 30) (carry U (L - 31)) (carry (T U L) (L - 31)) (carry (R U L) (L - 31)) ∧
    (P 30 = 10 → 33 ≤ V ∧ 35 ≤ L)) ∧
    (P 30 ≤ 7 → P 30 ≤ P (30 + 1) + 1 ∧ P (30 + 1) ≤ P 30 + 10 ∧
    P 30 ≤ U (30 + 1) ∧ U (30 + 1) ≤ P 30 + 10 ∧
    ((P 30 ≤ P (30 + 1) ∧ P (30 + 1) ≤ P 30 + 9 ∧
      Matched A V (30 + 1) (P (30 + 1) - P 30) ∧ 30 + 2 < V ∧ 30 + 4 < L) ∨
     (0 < P 30 ∧ P (30 + 1) + 1 = P 30 ∧ U (30 + 1) + 1 = 2 * P 30 ∧
      A (30 + 1) = 9 ∧ carry A (V - 30) = 1 ∧ carry A (V - (30 + 1)) = 0 ∧
      carry A (V - (30 + 2)) = 0 ∧ carry A (30 + 2) = 1 ∧
      carry P (W - (30 + 1)) = 0) ∨
     (P (30 + 1) = P 30 + 10 ∧ U (30 + 1) = 2 * P 30 + 1 ∧
      A (30 + 1) = 9 ∧ carry A (V - 30) = 0 ∧ carry A (V - (30 + 1)) = 1 ∧
      carry A (V - (30 + 2)) = 1 ∧ carry A (30 + 2) = 0 ∧
      carry P (W - (30 + 1)) = 1 ∧ 30 + 4 ≤ V ∧ 30 + 6 ≤ L)))) ∧
    (P 30 ≤ 7 →
      (P 31 = P 30 + 10 → FourteenWrapRows 7 (Q U L 29) (U 30) (T U L 30) (R U L 30) (Q U L 30) (carry U (L - 31)) (carry (T U L) (L - 31)) (carry (R U L) (L - 31))) ∧
      (P 31 + 1 = P 30 → FourteenWrapRows 9 (Q U L 29) (U 30) (T U L 30) (R U L 30) (Q U L 30) (carry U (L - 31)) (carry (T U L) (L - 31)) (carry (R U L) (L - 31))))) ∧
    (P 30 = 10 →
    9 ≤ A 31 ∧ P 31 ≤ 9 ∧ U 31 ≤ 9 ∧
    ((A 31 = 9 ∧ P 31 = 9 ∧ U 31 ≤ 1 ∧
      carry A (V - 32) = 1 ∧ carry A 32 = 0 ∧
      carry P (W - 31) = U 31 ∧ carry P 32 = 1 ∧
      34 ≤ V ∧ 36 ≤ L) ∨
     (10 ≤ A 31 ∧ P 31 + 10 = A 31 ∧
      U 31 + 9 = A 31 ∧ carry P (W - 31) = 0 ∧
      Matched A V 31 (A 31 - 9) ∧ carry P 32 = 0 ∧
      32 < V ∧ 34 < L)))) ∧
    (P 30 = 10 → Q U L 29 = 14 ∧ U 30 = 5 ∧
    UpperFiveRows (T U L 30) (R U L 30) (Q U L 30)
      (carry U (L - 31)) (carry (T U L) (L - 31)) (carry (R U L) (L - 31)) ∧
    carry U 31 = 0 ∧ carry (T U L) 31 = 1 ∧ carry (R U L) 31 = 0 ∧
    (A 31 = 9 → U 31 ≤ 1 ∧ T U L 30 = 11 ∧ R U L 30 = 2 ∧ Q U L 30 = 5 ∧
      carry U (L - 31) = 0 ∧ carry (T U L) (L - 31) = 0 ∧ carry (R U L) (L - 31) = 0) ∧
    (9 ≤ Q U L 30 → U 31 = 9 ∧ A 31 = 18 ∧ P 31 = 8 ∧
      Matched A V 31 9 ∧ carry P 32 = 0 ∧ carry U (L - 32) = 1 ∧
      UpperFiveHighProfiles (Q U L 30) (T U L 31) (R U L 31) (Q U L 31)
        (carry U (L - 32)) (carry (T U L) (L - 32)) (carry (R U L) (L - 32)))) :=
  same_u26_nine_one_fourteen_upper_ten_refinements A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne hFourteen

example (A P U : Nat → Nat) (V W L : Nat) (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U) (hT : Admissible L (T U L)) (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L)) (hB : Admissible (L + 1) (nextColumns (Q U L) L)) (hV : 26 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1) (hGrowA : carry A V = 1) (hGrowP : carry P W = 1) (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i) (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i) (hA0 : A 0 = 9) (hA24 : A 24 = 1 + 9 * carry A (V - 24)) (hAl25 : carry A 25 = carry A (V - 24)) (hP25 : P 25 = 2 ∨ P 25 = 11) (hPl25 : carry P 25 = 0) (hcU : carry U L = 0) (hcT : carry (T U L) L = 0) (hcR : carry (R U L) L = 0) (hcQ : carry (Q U L) L = 1) (hcB : carry (nextColumns (Q U L) L) (L + 1) = 0) (hcC : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0) (hsmall : ∀ j, j < L + 1 → nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9) (hQ20 : Q U L 20 = 12) (hQ21 : Q U L 21 = 10) (hQ22 : Q U L 22 = 17) (hQ23 : Q U L 23 = 1) (hQ24 : Q U L 24 = 9) (hQ25 : Q U L 25 = 9) (hU24 : U 24 = 17) (hT24 : T U L 24 = 14) (hR23 : R U L 23 = 0) (hR24 : R U L 24 = 9) (hU25 : U 25 = 9) (hT25 : T U L 25 = 9) (hR25 : R U L 25 = 9) (hUh26 : carry U (L - 26) = 0) (hTh26 : carry (T U L) (L - 26) = 0) (hRh26 : carry (R U L) (L - 26) = 1) (hU26 : U 26 = 9) (hOne : U 28 = 1) (hFourteen : U 29 = 14) :
    (((((((P 25 = 2 ∧ 31 ≤ V ∧ 33 ≤ L ∧ P 28 = 9 ∧ P 29 = 4 ∧ (A 29 = 0 + 9 * carry A (V - 29) ∧ carry A (29 + 1) = carry A (V - 29)) ∧ carry U 30 = 1 ∧ carry (T U L) 30 = 0 ∧ carry (R U L) 30 = 1 ∧ ((Q U L 29 = 14 ∧ (U 30 = 4 ∨ U 30 = 5 ∨ U 30 = 6 ∨ U 30 = 9)) ∨ (Q U L 29 = 15 ∧ (U 30 = 4 ∨ U 30 = 6 ∨ U 30 = 7 ∨ U 30 = 8 ∨ U 30 = 9)) ∨ (Q U L 29 = 16 ∧ (U 30 = 9 ∨ U 30 = 10 ∨ U 30 = 11))) ∧ ((32 ≤ V ∧ 34 ≤ L ∧ P 30 ≤ 7 ∧ U 30 = P 30 + 4 ∧ carry P (W - 30) = 0 ∧ (A 30 = P 30 + 9 * carry A (V - 30) ∧ carry A (30 + 1) = carry A (V - 30))) ∨ (Q U L 29 = 14 ∧ P 30 = 10 ∧ U 30 = 5 ∧ A 30 = 9 ∧ carry A (V - 29) = 0 ∧ carry A (V - 30) = 1 ∧ carry A (V - 31) = 1 ∧ carry A 31 = 0 ∧ carry P (W - 30) = 1))) ∧
    32 ≤ V ∧ 34 ≤ L ∧ ((Q U L 29 = 14 ∧ (P 30 = 0 ∨ P 30 = 1 ∨ P 30 = 2 ∨ P 30 = 5 ∨ P 30 = 10)) ∨ (Q U L 29 = 15 ∧ (P 30 = 0 ∨ P 30 = 2 ∨ P 30 = 3 ∨ P 30 = 4 ∨ P 30 = 5)) ∨ (Q U L 29 = 16 ∧ (P 30 = 5 ∨ P 30 = 6 ∨ P 30 = 7)))) ∧
    ¬ (((Q U L 29) = 14 ∧ ((Q U L 30) = 3 ∨ (Q U L 30) = 8 ∨ (Q U L 30) = 12 ∨ (Q U L 30) = 17)) ∨
  ((Q U L 29) = 15 ∧ ((Q U L 30) = 2 ∨ (Q U L 30) = 7 ∨ (Q U L 30) = 11 ∨ (Q U L 30) = 16)) ∨
  ((Q U L 29) = 16 ∧ ((Q U L 30) = 1 ∨ (Q U L 30) = 6 ∨ (Q U L 30) = 10 ∨ (Q U L 30) = 15)))) ∧
    (((Q U L 29) = 14 ∧ (((U 30) = 4 ∧ (T U L 30) = 9 ∧ (R U L 30) = 9 ∧ (Q U L 30) = 9 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((U 30) = 4 ∧ (T U L 30) = 10 ∧ (R U L 30) = 0 ∧ (Q U L 30) = 1 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((U 30) = 4 ∧ (T U L 30) = 10 ∧ (R U L 30) = 0 ∧ (Q U L 30) = 2 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((U 30) = 4 ∧ (T U L 30) = 10 ∧ (R U L 30) = 1 ∧ (Q U L 30) = 4 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((U 30) = 5 ∧ (T U L 30) = 11 ∧ (R U L 30) = 2 ∧ (Q U L 30) = 5 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((U 30) = 5 ∧ (T U L 30) = 11 ∧ (R U L 30) = 2 ∧ (Q U L 30) = 6 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((U 30) = 5 ∧ (T U L 30) = 11 ∧ (R U L 30) = 3 ∧ (Q U L 30) = 7 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((U 30) = 5 ∧ (T U L 30) = 12 ∧ (R U L 30) = 4 ∧ (Q U L 30) = 9 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((U 30) = 5 ∧ (T U L 30) = 12 ∧ (R U L 30) = 4 ∧ (Q U L 30) = 10 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((U 30) = 5 ∧ (T U L 30) = 12 ∧ (R U L 30) = 5 ∧ (Q U L 30) = 11 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((U 30) = 6 ∧ (T U L 30) = 13 ∧ (R U L 30) = 6 ∧ (Q U L 30) = 13 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((U 30) = 6 ∧ (T U L 30) = 13 ∧ (R U L 30) = 6 ∧ (Q U L 30) = 14 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((U 30) = 6 ∧ (T U L 30) = 13 ∧ (R U L 30) = 7 ∧ (Q U L 30) = 15 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((U 30) = 6 ∧ (T U L 30) = 13 ∧ (R U L 30) = 7 ∧ (Q U L 30) = 16 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((U 30) = 6 ∧ (T U L 30) = 14 ∧ (R U L 30) = 8 ∧ (Q U L 30) = 18 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((U 30) = 6 ∧ (T U L 30) = 14 ∧ (R U L 30) = 9 ∧ (Q U L 30) = 9 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((U 30) = 9 ∧ (T U L 30) = 9 ∧ (R U L 30) = 9 ∧ (Q U L 30) = 9 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 0))) ∨
  ((Q U L 29) = 15 ∧ (((U 30) = 4 ∧ (T U L 30) = 9 ∧ (R U L 30) = 9 ∧ (Q U L 30) = 0 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((U 30) = 6 ∧ (T U L 30) = 14 ∧ (R U L 30) = 9 ∧ (Q U L 30) = 0 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((U 30) = 7 ∧ (T U L 30) = 15 ∧ (R U L 30) = 10 ∧ (Q U L 30) = 1 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((U 30) = 7 ∧ (T U L 30) = 15 ∧ (R U L 30) = 11 ∧ (Q U L 30) = 3 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((U 30) = 7 ∧ (T U L 30) = 15 ∧ (R U L 30) = 11 ∧ (Q U L 30) = 4 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((U 30) = 7 ∧ (T U L 30) = 16 ∧ (R U L 30) = 12 ∧ (Q U L 30) = 5 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((U 30) = 7 ∧ (T U L 30) = 16 ∧ (R U L 30) = 12 ∧ (Q U L 30) = 6 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((U 30) = 7 ∧ (T U L 30) = 16 ∧ (R U L 30) = 13 ∧ (Q U L 30) = 8 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((U 30) = 8 ∧ (T U L 30) = 17 ∧ (R U L 30) = 14 ∧ (Q U L 30) = 9 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((U 30) = 8 ∧ (T U L 30) = 17 ∧ (R U L 30) = 14 ∧ (Q U L 30) = 10 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((U 30) = 8 ∧ (T U L 30) = 17 ∧ (R U L 30) = 15 ∧ (Q U L 30) = 12 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((U 30) = 8 ∧ (T U L 30) = 18 ∧ (R U L 30) = 16 ∧ (Q U L 30) = 13 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((U 30) = 8 ∧ (T U L 30) = 18 ∧ (R U L 30) = 16 ∧ (Q U L 30) = 14 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((U 30) = 8 ∧ (T U L 30) = 18 ∧ (R U L 30) = 17 ∧ (Q U L 30) = 15 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((U 30) = 9 ∧ (T U L 30) = 9 ∧ (R U L 30) = 9 ∧ (Q U L 30) = 0 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 1))) ∨
  ((Q U L 29) = 16 ∧ (((U 30) = 9 ∧ (T U L 30) = 0 ∧ (R U L 30) = 0 ∧ (Q U L 30) = 2 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((U 30) = 9 ∧ (T U L 30) = 0 ∧ (R U L 30) = 1 ∧ (Q U L 30) = 3 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((U 30) = 9 ∧ (T U L 30) = 0 ∧ (R U L 30) = 1 ∧ (Q U L 30) = 4 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((U 30) = 10 ∧ (T U L 30) = 1 ∧ (R U L 30) = 2 ∧ (Q U L 30) = 5 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((U 30) = 10 ∧ (T U L 30) = 1 ∧ (R U L 30) = 3 ∧ (Q U L 30) = 7 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((U 30) = 10 ∧ (T U L 30) = 1 ∧ (R U L 30) = 3 ∧ (Q U L 30) = 8 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((U 30) = 10 ∧ (T U L 30) = 2 ∧ (R U L 30) = 4 ∧ (Q U L 30) = 9 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((U 30) = 10 ∧ (T U L 30) = 2 ∧ (R U L 30) = 5 ∧ (Q U L 30) = 11 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((U 30) = 10 ∧ (T U L 30) = 2 ∧ (R U L 30) = 5 ∧ (Q U L 30) = 12 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((U 30) = 11 ∧ (T U L 30) = 3 ∧ (R U L 30) = 6 ∧ (Q U L 30) = 13 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((U 30) = 11 ∧ (T U L 30) = 3 ∧ (R U L 30) = 6 ∧ (Q U L 30) = 14 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((U 30) = 11 ∧ (T U L 30) = 3 ∧ (R U L 30) = 7 ∧ (Q U L 30) = 16 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((U 30) = 11 ∧ (T U L 30) = 4 ∧ (R U L 30) = 8 ∧ (Q U L 30) = 17 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((U 30) = 11 ∧ (T U L 30) = 4 ∧ (R U L 30) = 8 ∧ (Q U L 30) = 18 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((U 30) = 11 ∧ (T U L 30) = 4 ∧ (R U L 30) = 9 ∧ (Q U L 30) = 9 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 0)))) ∧
    (P 30 = 10 → 33 ≤ V ∧ 35 ≤ L)) ∧
    (P 30 ≤ 7 →     P 30 ≤ P (30 + 1) + 1 ∧ P (30 + 1) ≤ P 30 + 10 ∧
    P 30 ≤ U (30 + 1) ∧ U (30 + 1) ≤ P 30 + 10 ∧
    ((P 30 ≤ P (30 + 1) ∧ P (30 + 1) ≤ P 30 + 9 ∧
      (A (30 + 1) = P (30 + 1) - P 30 + 9 * carry A (V - (30 + 1)) ∧ carry A ((30 + 1) + 1) = carry A (V - (30 + 1))) ∧ 30 + 2 < V ∧ 30 + 4 < L) ∨
     (0 < P 30 ∧ P (30 + 1) + 1 = P 30 ∧ U (30 + 1) + 1 = 2 * P 30 ∧
      A (30 + 1) = 9 ∧ carry A (V - 30) = 1 ∧ carry A (V - (30 + 1)) = 0 ∧
      carry A (V - (30 + 2)) = 0 ∧ carry A (30 + 2) = 1 ∧
      carry P (W - (30 + 1)) = 0) ∨
     (P (30 + 1) = P 30 + 10 ∧ U (30 + 1) = 2 * P 30 + 1 ∧
      A (30 + 1) = 9 ∧ carry A (V - 30) = 0 ∧ carry A (V - (30 + 1)) = 1 ∧
      carry A (V - (30 + 2)) = 1 ∧ carry A (30 + 2) = 0 ∧
      carry P (W - (30 + 1)) = 1 ∧ 30 + 4 ≤ V ∧ 30 + 6 ≤ L)))) ∧
    (P 30 ≤ 7 →
      (P 31 = P 30 + 10 → ((7 = 7 ∧ (((Q U L 29) = 14 ∧ (U 30) = 5 ∧ (T U L 30) = 11 ∧ (R U L 30) = 2 ∧ (Q U L 30) = 6 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((Q U L 29) = 14 ∧ (U 30) = 6 ∧ (T U L 30) = 13 ∧ (R U L 30) = 7 ∧ (Q U L 30) = 15 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((Q U L 29) = 15 ∧ (U 30) = 7 ∧ (T U L 30) = 15 ∧ (R U L 30) = 11 ∧ (Q U L 30) = 3 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((Q U L 29) = 15 ∧ (U 30) = 7 ∧ (T U L 30) = 15 ∧ (R U L 30) = 11 ∧ (Q U L 30) = 4 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((Q U L 29) = 15 ∧ (U 30) = 8 ∧ (T U L 30) = 17 ∧ (R U L 30) = 15 ∧ (Q U L 30) = 12 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((Q U L 29) = 15 ∧ (U 30) = 8 ∧ (T U L 30) = 18 ∧ (R U L 30) = 16 ∧ (Q U L 30) = 13 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((Q U L 29) = 15 ∧ (U 30) = 8 ∧ (T U L 30) = 18 ∧ (R U L 30) = 16 ∧ (Q U L 30) = 14 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((Q U L 29) = 15 ∧ (U 30) = 8 ∧ (T U L 30) = 18 ∧ (R U L 30) = 17 ∧ (Q U L 30) = 15 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((Q U L 29) = 16 ∧ (U 30) = 9 ∧ (T U L 30) = 0 ∧ (R U L 30) = 0 ∧ (Q U L 30) = 2 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((Q U L 29) = 16 ∧ (U 30) = 11 ∧ (T U L 30) = 4 ∧ (R U L 30) = 9 ∧ (Q U L 30) = 9 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 0))) ∨
    (7 = 9 ∧ (((Q U L 29) = 14 ∧ (U 30) = 5 ∧ (T U L 30) = 11 ∧ (R U L 30) = 2 ∧ (Q U L 30) = 5 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((Q U L 29) = 14 ∧ (U 30) = 6 ∧ (T U L 30) = 13 ∧ (R U L 30) = 6 ∧ (Q U L 30) = 14 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((Q U L 29) = 14 ∧ (U 30) = 9 ∧ (T U L 30) = 9 ∧ (R U L 30) = 9 ∧ (Q U L 30) = 9 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((Q U L 29) = 15 ∧ (U 30) = 7 ∧ (T U L 30) = 15 ∧ (R U L 30) = 11 ∧ (Q U L 30) = 3 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((Q U L 29) = 15 ∧ (U 30) = 8 ∧ (T U L 30) = 17 ∧ (R U L 30) = 15 ∧ (Q U L 30) = 12 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((Q U L 29) = 15 ∧ (U 30) = 9 ∧ (T U L 30) = 9 ∧ (R U L 30) = 9 ∧ (Q U L 30) = 0 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((Q U L 29) = 16 ∧ (U 30) = 10 ∧ (T U L 30) = 2 ∧ (R U L 30) = 4 ∧ (Q U L 30) = 9 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((Q U L 29) = 16 ∧ (U 30) = 11 ∧ (T U L 30) = 4 ∧ (R U L 30) = 8 ∧ (Q U L 30) = 18 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 1))))) ∧
      (P 31 + 1 = P 30 → ((9 = 7 ∧ (((Q U L 29) = 14 ∧ (U 30) = 5 ∧ (T U L 30) = 11 ∧ (R U L 30) = 2 ∧ (Q U L 30) = 6 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((Q U L 29) = 14 ∧ (U 30) = 6 ∧ (T U L 30) = 13 ∧ (R U L 30) = 7 ∧ (Q U L 30) = 15 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((Q U L 29) = 15 ∧ (U 30) = 7 ∧ (T U L 30) = 15 ∧ (R U L 30) = 11 ∧ (Q U L 30) = 3 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((Q U L 29) = 15 ∧ (U 30) = 7 ∧ (T U L 30) = 15 ∧ (R U L 30) = 11 ∧ (Q U L 30) = 4 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((Q U L 29) = 15 ∧ (U 30) = 8 ∧ (T U L 30) = 17 ∧ (R U L 30) = 15 ∧ (Q U L 30) = 12 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((Q U L 29) = 15 ∧ (U 30) = 8 ∧ (T U L 30) = 18 ∧ (R U L 30) = 16 ∧ (Q U L 30) = 13 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((Q U L 29) = 15 ∧ (U 30) = 8 ∧ (T U L 30) = 18 ∧ (R U L 30) = 16 ∧ (Q U L 30) = 14 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((Q U L 29) = 15 ∧ (U 30) = 8 ∧ (T U L 30) = 18 ∧ (R U L 30) = 17 ∧ (Q U L 30) = 15 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((Q U L 29) = 16 ∧ (U 30) = 9 ∧ (T U L 30) = 0 ∧ (R U L 30) = 0 ∧ (Q U L 30) = 2 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((Q U L 29) = 16 ∧ (U 30) = 11 ∧ (T U L 30) = 4 ∧ (R U L 30) = 9 ∧ (Q U L 30) = 9 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 0))) ∨
    (9 = 9 ∧ (((Q U L 29) = 14 ∧ (U 30) = 5 ∧ (T U L 30) = 11 ∧ (R U L 30) = 2 ∧ (Q U L 30) = 5 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((Q U L 29) = 14 ∧ (U 30) = 6 ∧ (T U L 30) = 13 ∧ (R U L 30) = 6 ∧ (Q U L 30) = 14 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((Q U L 29) = 14 ∧ (U 30) = 9 ∧ (T U L 30) = 9 ∧ (R U L 30) = 9 ∧ (Q U L 30) = 9 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((Q U L 29) = 15 ∧ (U 30) = 7 ∧ (T U L 30) = 15 ∧ (R U L 30) = 11 ∧ (Q U L 30) = 3 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((Q U L 29) = 15 ∧ (U 30) = 8 ∧ (T U L 30) = 17 ∧ (R U L 30) = 15 ∧ (Q U L 30) = 12 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((Q U L 29) = 15 ∧ (U 30) = 9 ∧ (T U L 30) = 9 ∧ (R U L 30) = 9 ∧ (Q U L 30) = 0 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((Q U L 29) = 16 ∧ (U 30) = 10 ∧ (T U L 30) = 2 ∧ (R U L 30) = 4 ∧ (Q U L 30) = 9 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((Q U L 29) = 16 ∧ (U 30) = 11 ∧ (T U L 30) = 4 ∧ (R U L 30) = 8 ∧ (Q U L 30) = 18 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 1))))))) ∧
    (P 30 = 10 →
    9 ≤ A 31 ∧ P 31 ≤ 9 ∧ U 31 ≤ 9 ∧
    ((A 31 = 9 ∧ P 31 = 9 ∧ U 31 ≤ 1 ∧
      carry A (V - 32) = 1 ∧ carry A 32 = 0 ∧
      carry P (W - 31) = U 31 ∧ carry P 32 = 1 ∧
      34 ≤ V ∧ 36 ≤ L) ∨
     (10 ≤ A 31 ∧ P 31 + 10 = A 31 ∧
      U 31 + 9 = A 31 ∧ carry P (W - 31) = 0 ∧
      (A 31 = (A 31 - 9) + 9 * carry A (V - 31) ∧ carry A (31 + 1) = carry A (V - 31)) ∧ carry P 32 = 0 ∧
      32 < V ∧ 34 < L)))) ∧
    (P 30 = 10 → Q U L 29 = 14 ∧ U 30 = 5 ∧
    (((T U L 30) = 11 ∧ (R U L 30) = 2 ∧ (Q U L 30) = 5 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 0) ∨
  ((T U L 30) = 11 ∧ (R U L 30) = 2 ∧ (Q U L 30) = 6 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 1) ∨
  ((T U L 30) = 11 ∧ (R U L 30) = 3 ∧ (Q U L 30) = 7 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 0) ∨
  ((T U L 30) = 12 ∧ (R U L 30) = 4 ∧ (Q U L 30) = 9 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 0) ∨
  ((T U L 30) = 12 ∧ (R U L 30) = 4 ∧ (Q U L 30) = 10 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 1) ∨
  ((T U L 30) = 12 ∧ (R U L 30) = 5 ∧ (Q U L 30) = 11 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 0)) ∧
    carry U 31 = 0 ∧ carry (T U L) 31 = 1 ∧ carry (R U L) 31 = 0 ∧
    (A 31 = 9 → U 31 ≤ 1 ∧ T U L 30 = 11 ∧ R U L 30 = 2 ∧ Q U L 30 = 5 ∧
      carry U (L - 31) = 0 ∧ carry (T U L) (L - 31) = 0 ∧ carry (R U L) (L - 31) = 0) ∧
    (9 ≤ Q U L 30 → U 31 = 9 ∧ A 31 = 18 ∧ P 31 = 8 ∧
      (A 31 = 9 + 9 * carry A (V - 31) ∧
  carry A (31 + 1) = carry A (V - 31)) ∧ carry P 32 = 0 ∧ carry U (L - 32) = 1 ∧
      (((Q U L 30) = 9 ∧ (T U L 31) = 9 ∧ (R U L 31) = 9 ∧ (Q U L 31) = 18 ∧ (carry U (L - 32)) = 1 ∧ (carry (T U L) (L - 32)) = 0 ∧ (carry (R U L) (L - 32)) = 0) ∨
  ((Q U L 30) = 10 ∧ (T U L 31) = 9 ∧ (R U L 31) = 9 ∧ (Q U L 31) = 9 ∧ (carry U (L - 32)) = 1 ∧ (carry (T U L) (L - 32)) = 0 ∧ (carry (R U L) (L - 32)) = 1) ∨
  ((Q U L 30) = 11 ∧ (T U L 31) = 9 ∧ (R U L 31) = 0 ∧ ((Q U L 31) = 0 ∨ (Q U L 31) = 1) ∧ (carry U (L - 32)) = 1 ∧ (carry (T U L) (L - 32)) = 1 ∧ (carry (R U L) (L - 32)) = (Q U L 31))))) :=
  same_u26_nine_one_fourteen_upper_ten_refinements A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne hFourteen

#print axioms same_u26_nine_one_fourteen_upper_ten_refinements

