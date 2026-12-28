import UpperTenSmallPhaseSuccessor
#eval IO.FS.writeFile "AUDIT_REPAIRED_PROGRESS.txt" "after import"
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

open P196.Research.UpperTenSuccessor
open P196.Research.UpperTenRefinements P196.Research.ActualAncestorPhaseClosure

open P196.Research.UpperTenElevenAncestorFilter
open P196.Research.UpperTenNextAncestor P196.Research.UpperTenNineReduction P196.Research.UpperTenElevenReduction P196.Research.UpperTenElevenProfile

open P196.Research.UpperTenElevenNextProfiles

open P196.Research.UpperTenElevenColumn34Restrictions
open P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineMirrorTailForcesHighCut

open P196.Research.UpperTenElevenZeroOneRefinement

open P196.Research.UpperTenElevenZeroSuccessor
open P196.Actual196NongrowthAdjacency

open P196.Research.UpperTenElevenZeroSmallReturn

open P196.Research.UpperTenSmallPhaseSuccessor

#eval IO.FS.writeFile "AUDIT_REPAIRED_PROGRESS.txt" "before repaired line 36"
example
    (A P U : Nat → Nat) (V W L i base : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hWV : W = V + 1) (hLW : L = W + 1) (hi : i + 1 < V)
    (hA0 : A 0 ≤ 9) (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hBase : base ≤ 2) (hCurrent : P i = base + 2)
    (hLow : carry P (i + 1) = 0) (hMatch : Matched A V i base) :
    base ≤ P (i + 1) + 1 ∧ P (i + 1) ≤ base + 10 ∧
    base + 2 ≤ U (i + 1) ∧ U (i + 1) ≤ base + 12 ∧
    ((base ≤ P (i + 1) ∧ P (i + 1) ≤ base + 9 ∧
      Matched A V (i + 1) (P (i + 1) - base) ∧ i + 2 < V ∧ i + 4 < L ∧
      ((P (i + 1) ≤ 8 ∧ U (i + 1) = P (i + 1) + base + 2 ∧ carry P (W - (i + 1)) = 0) ∨
       (P (i + 1) = 9 ∧ U (i + 1) = base + 11 + carry P (W - (i + 1))) ∨
       (10 ≤ P (i + 1) ∧ U (i + 1) + 7 = P (i + 1) + base ∧ carry P (W - (i + 1)) = 1))) ∨
     (0 < base ∧ P (i + 1) + 1 = base ∧ U (i + 1) = 2 * base + 1 ∧
      LowerMismatch A V (i + 1) ∧ carry P (W - (i + 1)) = 0) ∨
     (P (i + 1) = base + 10 ∧ U (i + 1) = 2 * base + 3 ∧
      UpperMismatch A V (i + 1) ∧ carry P (W - (i + 1)) = 1 ∧ i + 4 ≤ V ∧ i + 6 ≤ L)) :=
  same_offset_two_low_zero_successor A P U V W L i base hA hP hWV hLW hi hA0 hGrowA hGrowP hAP hPU hBase hCurrent hLow hMatch

#eval IO.FS.writeFile "AUDIT_REPAIRED_PROGRESS.txt" "before repaired line 58"
example
    (A P U : Nat → Nat) (V W L i base : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hWV : W = V + 1) (hLW : L = W + 1) (hi : i + 1 < V)
    (hA0 : A 0 ≤ 9) (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hBase : base ≤ 2) (hCurrent : P i = base + 2)
    (hLow : carry P (i + 1) = 0) (hMatch : (A i = base + 9 * carry A (V - i) ∧
  carry A (i + 1) = carry A (V - i))) :
    base ≤ P (i + 1) + 1 ∧ P (i + 1) ≤ base + 10 ∧
    base + 2 ≤ U (i + 1) ∧ U (i + 1) ≤ base + 12 ∧
    ((base ≤ P (i + 1) ∧ P (i + 1) ≤ base + 9 ∧
      (A (i + 1) = (P (i + 1) - base) + 9 * carry A (V - (i + 1)) ∧
  carry A ((i + 1) + 1) = carry A (V - (i + 1))) ∧ i + 2 < V ∧ i + 4 < L ∧
      ((P (i + 1) ≤ 8 ∧ U (i + 1) = P (i + 1) + base + 2 ∧ carry P (W - (i + 1)) = 0) ∨
       (P (i + 1) = 9 ∧ U (i + 1) = base + 11 + carry P (W - (i + 1))) ∨
       (10 ≤ P (i + 1) ∧ U (i + 1) + 7 = P (i + 1) + base ∧ carry P (W - (i + 1)) = 1))) ∨
     (0 < base ∧ P (i + 1) + 1 = base ∧ U (i + 1) = 2 * base + 1 ∧
      (A (i + 1) = 9 ∧ carry A ((i + 1) + 1) = 1 ∧ carry A (V - (i + 1)) = 0) ∧ carry P (W - (i + 1)) = 0) ∨
     (P (i + 1) = base + 10 ∧ U (i + 1) = 2 * base + 3 ∧
      (A (i + 1) = 9 ∧ carry A ((i + 1) + 1) = 0 ∧ carry A (V - (i + 1)) = 1) ∧ carry P (W - (i + 1)) = 1 ∧ i + 4 ≤ V ∧ i + 6 ≤ L)) :=
  same_offset_two_low_zero_successor A P U V W L i base hA hP hWV hLW hi hA0 hGrowA hGrowP hAP hPU hBase hCurrent hLow hMatch

#eval IO.FS.writeFile "AUDIT_REPAIRED_PROGRESS.txt" "before repaired line 82"
#print axioms same_offset_two_low_zero_successor

#eval IO.FS.writeFile "AUDIT_REPAIRED_PROGRESS.txt" "before repaired line 84"
example
    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hWV : W = V + 1) (hLW : L = W + 1) (hi : i < V)
    (hA0 : A 0 = 9) (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hCurrent : P i = 1) (hLow : carry P (i + 1) = 0)
    (hLower : LowerMismatch A V i) :
    ((i + 1 = V ∧ P (i + 1) = 10 ∧ U (i + 1) = 2 ∧
      carry P (W - (i + 1)) = 1 ∧ carry P (i + 2) = 1) ∨
     (i + 1 < V ∧ ∃ base, base ≤ 8 ∧ Matched A V (i + 1) base ∧
      P (i + 1) = base + 10 ∧ U (i + 1) = base + 2 ∧
      carry P (W - (i + 1)) = 1 ∧ carry P (i + 2) = 1 ∧ i + 2 < V ∧ i + 4 < L) ∨
     (i + 1 < V ∧ LowerMismatch A V (i + 1) ∧ P (i + 1) = 9 ∧
      (U (i + 1) = 10 ∨ U (i + 1) = 11) ∧
      carry P (i + 2) = 0 ∧ carry A (V - (i + 2)) = 0)) :=
  same_lower_one_low_zero_successor A P U V W L i hA hP hWV hLW hi hA0 hGrowA hGrowP hAP hPU hCurrent hLow hLower

#eval IO.FS.writeFile "AUDIT_REPAIRED_PROGRESS.txt" "before repaired line 103"
example
    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hWV : W = V + 1) (hLW : L = W + 1) (hi : i < V)
    (hA0 : A 0 = 9) (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hCurrent : P i = 1) (hLow : carry P (i + 1) = 0)
    (hLower : (A i = 9 ∧ carry A (i + 1) = 1 ∧ carry A (V - i) = 0)) :
    ((i + 1 = V ∧ P (i + 1) = 10 ∧ U (i + 1) = 2 ∧
      carry P (W - (i + 1)) = 1 ∧ carry P (i + 2) = 1) ∨
     (i + 1 < V ∧ ∃ base, base ≤ 8 ∧ (A (i + 1) = base + 9 * carry A (V - (i + 1)) ∧
  carry A ((i + 1) + 1) = carry A (V - (i + 1))) ∧
      P (i + 1) = base + 10 ∧ U (i + 1) = base + 2 ∧
      carry P (W - (i + 1)) = 1 ∧ carry P (i + 2) = 1 ∧ i + 2 < V ∧ i + 4 < L) ∨
     (i + 1 < V ∧ (A (i + 1) = 9 ∧ carry A ((i + 1) + 1) = 1 ∧ carry A (V - (i + 1)) = 0) ∧ P (i + 1) = 9 ∧
      (U (i + 1) = 10 ∨ U (i + 1) = 11) ∧
      carry P (i + 2) = 0 ∧ carry A (V - (i + 2)) = 0)) :=
  same_lower_one_low_zero_successor A P U V W L i hA hP hWV hLW hi hA0 hGrowA hGrowP hAP hPU hCurrent hLow hLower

#eval IO.FS.writeFile "AUDIT_REPAIRED_PROGRESS.txt" "before repaired line 123"
#print axioms same_lower_one_low_zero_successor

#eval IO.FS.writeFile "AUDIT_REPAIRED_PROGRESS.txt" "before repaired line 125"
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
    ((((((((((((((((((P 25 = 2 ∧ 31 ≤ V ∧ 33 ≤ L ∧ P 28 = 9 ∧ P 29 = 4 ∧ Matched A V 29 0 ∧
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
        (carry U (L - 32)) (carry (T U L) (L - 32)) (carry (R U L) (L - 32))))) ∧
    (P 30 = 10 → 9 ≤ Q U L 30 →
    8 ≤ P 32 ∧ P 32 ≤ 18 ∧ 9 ≤ U 32 ∧ U 32 ≤ 18 ∧
    carry U 32 = 0 ∧ carry (T U L) 32 = 1 ∧ carry (R U L) 32 = 0 ∧
    EightMatchedPorts A P U V W L 31 ∧ UpperTenNextValues (Q U L 30) (Q U L 31) (U 32) ∧
    ((Q U L 30 = 9 ∨ Q U L 30 = 10) →
      P 32 = U 32 + 1 ∧ Matched A V 32 (U 32 - 8) ∧
      carry P (W - 32) = 1 ∧ carry P 33 = 1 ∧ 34 ≤ V ∧ 36 ≤ L) ∧
    (P 32 = 8 → Q U L 30 = 11 ∧ Q U L 31 = 0))) ∧
    (P 30 = 10 → Q U L 30 = 9 →
    Q U L 32 ≠ 4 ∧ Q U L 32 ≠ 13 ∧ Q U L 32 ≠ 18 ∧
    ((U 32 = 10 ∧ P 32 = 11 ∧ Matched A V 32 2) ∨
     (U 32 = 11 ∧ P 32 = 12 ∧ Matched A V 32 3)))) ∧
    (P 30 = 10 → Q U L 30 = 11 →
    Q U L 31 = 0 ∧ U 32 ≠ 17 ∧ U 32 ≠ 18 ∧
    Q U L 32 ≠ 3 ∧ Q U L 32 ≠ 8 ∧ Q U L 32 ≠ 9 ∧
    Q U L 32 ≠ 12 ∧ Q U L 32 ≠ 17 ∧ Q U L 32 ≠ 18 ∧
    ((U 32 = 9 ∧ P 32 = 10 ∧ Matched A V 32 1 ∧ carry P 33 = 1) ∨
     (U 32 = 14 ∧ P 32 = 15 ∧ Matched A V 32 6 ∧ carry P 33 = 1) ∨
     (U 32 = 15 ∧ P 32 = 16 ∧ Matched A V 32 7 ∧ carry P 33 = 1) ∨
     (U 32 = 16 ∧ P 32 = 8 ∧ LowerMismatch A V 32 ∧
       carry P (W - 32) = 0 ∧ carry P 33 = 0) ∨
     (U 32 = 16 ∧ P 32 = 17 ∧ Matched A V 32 8 ∧ carry P 33 = 1)))) ∧
    (P 30 = 10 → Q U L 30 = 11 →
    nextColumns (Q U L) L 32 ≤ 2 ∧
    carry (nextColumns (Q U L) L) 32 = 0 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 32 = 0 ∧
    carry (nextColumns (Q U L) L) ((L + 1) - 32) = 0 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L + 1)) ((L + 1) - 32) = 0 ∧
    (Q U L 32 = 0 ∨ Q U L 32 = 1 ∨ Q U L 32 = 2 ∨ Q U L 32 = 10 ∨ Q U L 32 = 11) ∧
    ElevenZeroProfiles (U 32) (T U L 32) (R U L 32) (Q U L 32)
      (carry U (L - 33)) (carry (T U L) (L - 33)) (carry (R U L) (L - 33)))) ∧
    (P 30 = 10 → Q U L 30 = 11 →
    U 32 ≠ 15 ∧ Q U L 32 ≠ 2 ∧ (U 32 = 9 → Q U L 32 = 0) ∧
    ((U 32 = 9 ∧ Q U L 32 = 0) ∨
     (U 32 = 14 ∧ (Q U L 32 = 0 ∨ Q U L 32 = 1)) ∨
     (U 32 = 16 ∧ (Q U L 32 = 10 ∨ Q U L 32 = 11))))) ∧
    (P 30 = 10 → Q U L 30 = 11 →
    Q U L 32 ≠ 1 ∧
    (U 32 = 9 → U 33 = 9 ∧ T U L 33 = 9 ∧ R U L 33 = 0 ∧
      (Q U L 33 = 0 ∨ Q U L 33 = 1) ∧ P 33 = 8 ∧ Matched A V 33 7 ∧ carry P 34 = 0 ∧
      carry U (L - 34) = 1 ∧ carry (T U L) (L - 34) = 1 ∧ carry (R U L) (L - 34) = Q U L 33) ∧
    (U 32 = 14 → Q U L 32 = 0 ∧ U 33 = 14 ∧ P 33 = 8 ∧ Matched A V 33 2 ∧ carry P 34 = 0 ∧
      Q U L 33 ≠ 3 ∧
      ((T U L 33 = 9 ∧ R U L 33 = 0 ∧ (Q U L 33 = 0 ∨ Q U L 33 = 1) ∧
        carry U (L - 34) = 0 ∧ carry (T U L) (L - 34) = 1 ∧ carry (R U L) (L - 34) = Q U L 33) ∨
       (T U L 33 = 10 ∧ R U L 33 = 1 ∧ Q U L 33 = 2 ∧
        carry U (L - 34) = 1 ∧ carry (T U L) (L - 34) = 0 ∧ carry (R U L) (L - 34) = 0) ∨
       (T U L 33 = 10 ∧ R U L 33 = 2 ∧ (Q U L 33 = 4 ∨ Q U L 33 = 5) ∧
        carry U (L - 34) = 1 ∧ carry (T U L) (L - 34) = 1 ∧ carry (R U L) (L - 34) + 4 = Q U L 33))) ∧
    (U 32 = 16 → U 33 = 9 ∧ T U L 33 = 9 ∧ R U L 33 = 9 ∧ P 33 = 10 ∧ carry P 34 = 1 ∧
      carry U (L - 34) = 0 ∧ carry (T U L) (L - 34) = 0 ∧
      carry (R U L) (L - 34) = Q U L 32 - 10 ∧
      (Q U L 32 = 10 → Q U L 33 = 18) ∧ (Q U L 32 = 11 → Q U L 33 = 9) ∧
      (P 32 = 17 → 33 < V ∧ Matched A V 33 2) ∧
      (P 32 = 8 → ((33 < V ∧ Matched A V 33 0) ∨ 33 = V))))) ∧
    ((P 30 = 10 → Q U L 30 = 11 →
  (U 32 = 9 → Q U L 33 = 1 →
    34 < V ∧ (U 34 = 17 ∨ U 34 = 18) ∧ P 34 = 9 ∧ Matched A V 34 2 ∧ carry P 35 = 0) ∧
  (U 32 = 14 → Q U L 33 ≠ 1 ∧
    (Q U L 33 = 0 →
      U 34 = 9 ∧ T U L 34 = 9 ∧ R U L 34 = 0 ∧ (Q U L 34 = 0 ∨ Q U L 34 = 1) ∧
      carry U (L - 35) = 0 ∧ carry (T U L) (L - 35) = 1 ∧
      carry (R U L) (L - 35) = Q U L 34 ∧
      ((P 34 = 1 ∧ LowerMismatch A V 34 ∧ carry P 35 = 0) ∨
       (P 34 = 10 ∧ Matched A V 34 8 ∧ carry P 35 = 1)))) ∧
  (U 32 = 16 → U 34 ≤ 9 ∧
    (33 = V → U 34 = 1) ∧
    (Q U L 32 = 10 → U 34 = 0 ∨ U 34 = 1) ∧
    (Q U L 32 = 11 → U 34 = 1 ∨ U 34 = 2 ∨ U 34 = 3 ∨ U 34 = 4 ∨ U 34 = 9))))) ∧
    (P 30 = 10 → Q U L 30 = 11 → U 32 = 16 → Q U L 32 = 10 →
  Q U L 33 = 18 ∧
  Q U L 34 ≠ 4 ∧ Q U L 34 ≠ 8 ∧ Q U L 34 ≠ 12 ∧
  Q U L 34 ≠ 13 ∧ Q U L 34 ≠ 17 ∧ Q U L 34 ≠ 18 ∧
  (((U 34 = 0 ∧ T U L 34 = 2 ∧ R U L 34 = 5 ∧ Q U L 34 = 10 ∧
      carry U (L - 35) = 1 ∧ carry (T U L) (L - 35) = 0 ∧ carry (R U L) (L - 35) = 0) ∨
    (U 34 = 0 ∧ T U L 34 = 2 ∧ R U L 34 = 5 ∧ Q U L 34 = 11 ∧
      carry U (L - 35) = 1 ∧ carry (T U L) (L - 35) = 0 ∧ carry (R U L) (L - 35) = 1) ∨
    (U 34 = 1 ∧ T U L 34 = 3 ∧ R U L 34 = 7 ∧ Q U L 34 = 14 ∧
      carry U (L - 35) = 0 ∧ carry (T U L) (L - 35) = 0 ∧ carry (R U L) (L - 35) = 0) ∨
    (U 34 = 1 ∧ T U L 34 = 3 ∧ R U L 34 = 7 ∧ Q U L 34 = 15 ∧
      carry U (L - 35) = 0 ∧ carry (T U L) (L - 35) = 0 ∧ carry (R U L) (L - 35) = 1) ∨
    (U 34 = 1 ∧ T U L 34 = 3 ∧ R U L 34 = 8 ∧ Q U L 34 = 16 ∧
      carry U (L - 35) = 0 ∧ carry (T U L) (L - 35) = 1 ∧ carry (R U L) (L - 35) = 0)) ∧
   (U 34 = 0 → 35 < V ∧ P 34 = 9 ∧ carry P 35 = 1 ∧
     carry P (W - 34) = 0 ∧ carry P (W - 35) = 0 ∧
     (Matched A V 34 7 ∨ Matched A V 34 9))))) ∧
    (P 30 = 10 → Q U L 30 = 11 → U 32 = 16 → Q U L 32 = 10 →
  Q U L 34 ≠ 10 ∧
  (Q U L 34 = 11 ∨ Q U L 34 = 14 ∨ Q U L 34 = 15 ∨ Q U L 34 = 16) ∧
  (U 34 = 0 → Q U L 34 = 11 ∧ 36 < V ∧
    P 35 = 9 ∧ U 35 = 9 ∧ T U L 35 = 9 ∧ R U L 35 = 18 ∧
    (Q U L 35 = 16 ∨ Q U L 35 = 17) ∧
    carry U 35 = 0 ∧ carry (T U L) 35 = 0 ∧ carry (R U L) 35 = 0 ∧
    carry P 36 = 1 ∧ carry P (W - 36) = 0 ∧
    carry U (L - 36) = 1 ∧ carry (T U L) (L - 36) = 0 ∧
    carry (R U L) (L - 35) = 1 ∧
    (Matched A V 35 2 ∨ Matched A V 35 0)))) ∧
    (P 30 = 10 → Q U L 30 = 11 → U 32 = 16 → Q U L 32 = 10 → U 34 = 0 →
  U 36 ≠ 9 ∧ 10 ≤ U 36 ∧ U 36 ≤ 14 ∧ P 36 + 10 = U 36 ∧ P 36 ≤ 4 ∧ carry P 37 = 0 ∧
  (Q U L 35 = 16 → U 36 ≤ 12) ∧ (Q U L 35 = 17 → 12 ≤ U 36) ∧
  ((37 < V ∧ ∃ base, base ≤ 4 ∧ Matched A V 36 base ∧ (P 36 = base ∨ P 36 = base + 2)) ∨
    (Q U L 35 = 16 ∧ U 36 = 11 ∧ P 36 = 1 ∧ LowerMismatch A V 36)))) ∧
    (P 30 = 10 → Q U L 30 = 11 → U 32 = 16 → Q U L 32 = 10 → U 34 = 0 →
    ((37 < V ∧ Matched A V 36 (P 36) ∧
    (P 36 ≤ P (36 + 1) + 1 ∧ P (36 + 1) ≤ P 36 + 10 ∧
    P 36 ≤ U (36 + 1) ∧ U (36 + 1) ≤ P 36 + 10 ∧
    ((P 36 ≤ P (36 + 1) ∧ P (36 + 1) ≤ P 36 + 9 ∧
      Matched A V (36 + 1) (P (36 + 1) - P 36) ∧ 36 + 2 < V ∧ 36 + 4 < L) ∨
     (0 < P 36 ∧ P (36 + 1) + 1 = P 36 ∧ U (36 + 1) + 1 = 2 * P 36 ∧
      A (36 + 1) = 9 ∧ carry A (V - 36) = 1 ∧ carry A (V - (36 + 1)) = 0 ∧
      carry A (V - (36 + 2)) = 0 ∧ carry A (36 + 2) = 1 ∧
      carry P (W - (36 + 1)) = 0) ∨
     (P (36 + 1) = P 36 + 10 ∧ U (36 + 1) = 2 * P 36 + 1 ∧
      A (36 + 1) = 9 ∧ carry A (V - 36) = 0 ∧ carry A (V - (36 + 1)) = 1 ∧
      carry A (V - (36 + 2)) = 1 ∧ carry A (36 + 2) = 0 ∧
      carry P (W - (36 + 1)) = 1 ∧ 36 + 4 ≤ V ∧ 36 + 6 ≤ L)))) ∨
    (37 < V ∧ ∃ base, base ≤ 2 ∧ P 36 = base + 2 ∧ Matched A V 36 base ∧
    (base ≤ P (36 + 1) + 1 ∧ P (36 + 1) ≤ base + 10 ∧
    base + 2 ≤ U (36 + 1) ∧ U (36 + 1) ≤ base + 12 ∧
    ((base ≤ P (36 + 1) ∧ P (36 + 1) ≤ base + 9 ∧
      Matched A V (36 + 1) (P (36 + 1) - base) ∧ 36 + 2 < V ∧ 36 + 4 < L ∧
      ((P (36 + 1) ≤ 8 ∧ U (36 + 1) = P (36 + 1) + base + 2 ∧ carry P (W - (36 + 1)) = 0) ∨
       (P (36 + 1) = 9 ∧ U (36 + 1) = base + 11 + carry P (W - (36 + 1))) ∨
       (10 ≤ P (36 + 1) ∧ U (36 + 1) + 7 = P (36 + 1) + base ∧ carry P (W - (36 + 1)) = 1))) ∨
     (0 < base ∧ P (36 + 1) + 1 = base ∧ U (36 + 1) = 2 * base + 1 ∧
      LowerMismatch A V (36 + 1) ∧ carry P (W - (36 + 1)) = 0) ∨
     (P (36 + 1) = base + 10 ∧ U (36 + 1) = 2 * base + 3 ∧
      UpperMismatch A V (36 + 1) ∧ carry P (W - (36 + 1)) = 1 ∧ 36 + 4 ≤ V ∧ 36 + 6 ≤ L)))) ∨
    (Q U L 35 = 16 ∧ U 36 = 11 ∧ P 36 = 1 ∧ LowerMismatch A V 36 ∧
    (((36 + 1 = V ∧ P (36 + 1) = 10 ∧ U (36 + 1) = 2 ∧
      carry P (W - (36 + 1)) = 1 ∧ carry P (36 + 2) = 1) ∨
     (36 + 1 < V ∧ ∃ base, base ≤ 8 ∧ Matched A V (36 + 1) base ∧
      P (36 + 1) = base + 10 ∧ U (36 + 1) = base + 2 ∧
      carry P (W - (36 + 1)) = 1 ∧ carry P (36 + 2) = 1 ∧ 36 + 2 < V ∧ 36 + 4 < L) ∨
     (36 + 1 < V ∧ LowerMismatch A V (36 + 1) ∧ P (36 + 1) = 9 ∧
      (U (36 + 1) = 10 ∨ U (36 + 1) = 11) ∧
      carry P (36 + 2) = 0 ∧ carry A (V - (36 + 2)) = 0)))))) :=
  same_u26_nine_one_fourteen_upper_ten_small_phase_successor A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne hFourteen

#eval IO.FS.writeFile "AUDIT_REPAIRED_PROGRESS.txt" "before repaired line 338"
example (A P U : Nat → Nat) (V W L : Nat) (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U) (hT : Admissible L (T U L)) (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L)) (hB : Admissible (L + 1) (nextColumns (Q U L) L)) (hV : 26 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1) (hGrowA : carry A V = 1) (hGrowP : carry P W = 1) (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i) (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i) (hA0 : A 0 = 9) (hA24 : A 24 = 1 + 9 * carry A (V - 24)) (hAl25 : carry A 25 = carry A (V - 24)) (hP25 : P 25 = 2 ∨ P 25 = 11) (hPl25 : carry P 25 = 0) (hcU : carry U L = 0) (hcT : carry (T U L) L = 0) (hcR : carry (R U L) L = 0) (hcQ : carry (Q U L) L = 1) (hcB : carry (nextColumns (Q U L) L) (L + 1) = 0) (hcC : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0) (hsmall : ∀ j, j < L + 1 → nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9) (hQ20 : Q U L 20 = 12) (hQ21 : Q U L 21 = 10) (hQ22 : Q U L 22 = 17) (hQ23 : Q U L 23 = 1) (hQ24 : Q U L 24 = 9) (hQ25 : Q U L 25 = 9) (hU24 : U 24 = 17) (hT24 : T U L 24 = 14) (hR23 : R U L 23 = 0) (hR24 : R U L 24 = 9) (hU25 : U 25 = 9) (hT25 : T U L 25 = 9) (hR25 : R U L 25 = 9) (hUh26 : carry U (L - 26) = 0) (hTh26 : carry (T U L) (L - 26) = 0) (hRh26 : carry (R U L) (L - 26) = 1) (hU26 : U 26 = 9) (hOne : U 28 = 1) (hFourteen : U 29 = 14) :
    ((((((((((((((((((P 25 = 2 ∧ 31 ≤ V ∧ 33 ≤ L ∧ P 28 = 9 ∧ P 29 = 4 ∧ (A 29 = 0 + 9 * carry A (V - 29) ∧ carry A (29 + 1) = carry A (V - 29)) ∧ carry U 30 = 1 ∧ carry (T U L) 30 = 0 ∧ carry (R U L) 30 = 1 ∧ ((Q U L 29 = 14 ∧ (U 30 = 4 ∨ U 30 = 5 ∨ U 30 = 6 ∨ U 30 = 9)) ∨ (Q U L 29 = 15 ∧ (U 30 = 4 ∨ U 30 = 6 ∨ U 30 = 7 ∨ U 30 = 8 ∨ U 30 = 9)) ∨ (Q U L 29 = 16 ∧ (U 30 = 9 ∨ U 30 = 10 ∨ U 30 = 11))) ∧ ((32 ≤ V ∧ 34 ≤ L ∧ P 30 ≤ 7 ∧ U 30 = P 30 + 4 ∧ carry P (W - 30) = 0 ∧ (A 30 = P 30 + 9 * carry A (V - 30) ∧ carry A (30 + 1) = carry A (V - 30))) ∨ (Q U L 29 = 14 ∧ P 30 = 10 ∧ U 30 = 5 ∧ A 30 = 9 ∧ carry A (V - 29) = 0 ∧ carry A (V - 30) = 1 ∧ carry A (V - 31) = 1 ∧ carry A 31 = 0 ∧ carry P (W - 30) = 1))) ∧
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
  ((Q U L 30) = 11 ∧ (T U L 31) = 9 ∧ (R U L 31) = 0 ∧ ((Q U L 31) = 0 ∨ (Q U L 31) = 1) ∧ (carry U (L - 32)) = 1 ∧ (carry (T U L) (L - 32)) = 1 ∧ (carry (R U L) (L - 32)) = (Q U L 31)))))) ∧
    (P 30 = 10 → 9 ≤ Q U L 30 →
    8 ≤ P 32 ∧ P 32 ≤ 18 ∧ 9 ≤ U 32 ∧ U 32 ≤ 18 ∧
    carry U 32 = 0 ∧ carry (T U L) 32 = 1 ∧ carry (R U L) 32 = 0 ∧
    ((P (31 + 1) = 8 ∧ U (31 + 1) = 16 ∧ (A (31 + 1) = 9 ∧ carry A ((31 + 1) + 1) = 1 ∧ carry A (V - (31 + 1)) = 0) ∧
    carry P (W - (31 + 1)) = 0 ∧ carry P (31 + 2) = 0) ∨
  (P (31 + 1) = 9 ∧ (U (31 + 1) = 17 ∨ U (31 + 1) = 18) ∧
    (A (31 + 1) = 0 + 9 * carry A (V - (31 + 1)) ∧
  carry A ((31 + 1) + 1) = carry A (V - (31 + 1))) ∧ carry P (31 + 2) = 0 ∧ 31 + 2 < V ∧ 31 + 4 < L) ∨
  (10 ≤ P (31 + 1) ∧ P (31 + 1) = U (31 + 1) + 1 ∧
    (A (31 + 1) = (U (31 + 1) - 8) + 9 * carry A (V - (31 + 1)) ∧
  carry A ((31 + 1) + 1) = carry A (V - (31 + 1))) ∧ carry P (W - (31 + 1)) = 1 ∧
    carry P (31 + 2) = 1 ∧ 31 + 2 < V ∧ 31 + 4 < L)) ∧ (((Q U L 30) = 9 ∧ (Q U L 31) = 18 ∧ ((U 32) = 9 ∨ (U 32) = 10 ∨ (U 32) = 11 ∨ (U 32) = 12 ∨ (U 32) = 14)) ∨
  ((Q U L 30) = 10 ∧ (Q U L 31) = 9 ∧ ((U 32) = 9 ∨ (U 32) = 12 ∨ (U 32) = 13 ∨ (U 32) = 14)) ∨
  ((Q U L 30) = 11 ∧ (Q U L 31) = 0 ∧ ((U 32) = 9 ∨ (U 32) = 14 ∨ (U 32) = 15 ∨ (U 32) = 16 ∨ (U 32) = 17)) ∨
  ((Q U L 30) = 11 ∧ (Q U L 31) = 1 ∧ ((U 32) = 17 ∨ (U 32) = 18))) ∧
    ((Q U L 30 = 9 ∨ Q U L 30 = 10) →
      P 32 = U 32 + 1 ∧ (A 32 = (U 32 - 8) + 9 * carry A (V - 32) ∧
  carry A (32 + 1) = carry A (V - 32)) ∧
      carry P (W - 32) = 1 ∧ carry P 33 = 1 ∧ 34 ≤ V ∧ 36 ≤ L) ∧
    (P 32 = 8 → Q U L 30 = 11 ∧ Q U L 31 = 0))) ∧
    (P 30 = 10 → Q U L 30 = 9 →
    Q U L 32 ≠ 4 ∧ Q U L 32 ≠ 13 ∧ Q U L 32 ≠ 18 ∧
    ((U 32 = 10 ∧ P 32 = 11 ∧ (A 32 = 2 + 9 * carry A (V - 32) ∧
  carry A (32 + 1) = carry A (V - 32))) ∨
     (U 32 = 11 ∧ P 32 = 12 ∧ (A 32 = 3 + 9 * carry A (V - 32) ∧
  carry A (32 + 1) = carry A (V - 32)))))) ∧
    (P 30 = 10 → Q U L 30 = 11 →
    Q U L 31 = 0 ∧ U 32 ≠ 17 ∧ U 32 ≠ 18 ∧
    Q U L 32 ≠ 3 ∧ Q U L 32 ≠ 8 ∧ Q U L 32 ≠ 9 ∧
    Q U L 32 ≠ 12 ∧ Q U L 32 ≠ 17 ∧ Q U L 32 ≠ 18 ∧
    ((U 32 = 9 ∧ P 32 = 10 ∧ (A 32 = 1 + 9 * carry A (V - 32) ∧
  carry A (32 + 1) = carry A (V - 32)) ∧ carry P 33 = 1) ∨
     (U 32 = 14 ∧ P 32 = 15 ∧ (A 32 = 6 + 9 * carry A (V - 32) ∧
  carry A (32 + 1) = carry A (V - 32)) ∧ carry P 33 = 1) ∨
     (U 32 = 15 ∧ P 32 = 16 ∧ (A 32 = 7 + 9 * carry A (V - 32) ∧
  carry A (32 + 1) = carry A (V - 32)) ∧ carry P 33 = 1) ∨
     (U 32 = 16 ∧ P 32 = 8 ∧ (A 32 = 9 ∧ carry A (32 + 1) = 1 ∧ carry A (V - 32) = 0) ∧
       carry P (W - 32) = 0 ∧ carry P 33 = 0) ∨
     (U 32 = 16 ∧ P 32 = 17 ∧ (A 32 = 8 + 9 * carry A (V - 32) ∧
  carry A (32 + 1) = carry A (V - 32)) ∧ carry P 33 = 1)))) ∧
    (P 30 = 10 → Q U L 30 = 11 →
    nextColumns (Q U L) L 32 ≤ 2 ∧
    carry (nextColumns (Q U L) L) 32 = 0 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 32 = 0 ∧
    carry (nextColumns (Q U L) L) ((L + 1) - 32) = 0 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L + 1)) ((L + 1) - 32) = 0 ∧
    (Q U L 32 = 0 ∨ Q U L 32 = 1 ∨ Q U L 32 = 2 ∨ Q U L 32 = 10 ∨ Q U L 32 = 11) ∧
    ((((U 32) = 9 ∨ (U 32) = 14) ∧ (T U L 32) = 9 ∧ (R U L 32) = 0 ∧ ((Q U L 32) = 0 ∨ (Q U L 32) = 1) ∧ (carry U (L - 33)) = 1 ∧ (carry (T U L) (L - 33)) = 1 ∧ (carry (R U L) (L - 33)) = (Q U L 32)) ∨
  ((U 32) = 15 ∧ (T U L 32) = 10 ∧ (R U L 32) = 1 ∧ (Q U L 32) = 2 ∧ (carry U (L - 33)) = 0 ∧ (carry (T U L) (L - 33)) = 0 ∧ (carry (R U L) (L - 33)) = 0) ∨
  ((U 32) = 16 ∧ (T U L 32) = 12 ∧ (R U L 32) = 5 ∧ ((Q U L 32) = 10 ∨ (Q U L 32) = 11) ∧ (carry U (L - 33)) = 0 ∧ (carry (T U L) (L - 33)) = 0 ∧ (carry (R U L) (L - 33)) = (Q U L 32) - 10)))) ∧
    (P 30 = 10 → Q U L 30 = 11 →
    U 32 ≠ 15 ∧ Q U L 32 ≠ 2 ∧ (U 32 = 9 → Q U L 32 = 0) ∧
    ((U 32 = 9 ∧ Q U L 32 = 0) ∨
     (U 32 = 14 ∧ (Q U L 32 = 0 ∨ Q U L 32 = 1)) ∨
     (U 32 = 16 ∧ (Q U L 32 = 10 ∨ Q U L 32 = 11))))) ∧
    (P 30 = 10 → Q U L 30 = 11 →
    Q U L 32 ≠ 1 ∧
    (U 32 = 9 → U 33 = 9 ∧ T U L 33 = 9 ∧ R U L 33 = 0 ∧
      (Q U L 33 = 0 ∨ Q U L 33 = 1) ∧ P 33 = 8 ∧ (A 33 = 7 + 9 * carry A (V - 33) ∧
  carry A (33 + 1) = carry A (V - 33)) ∧ carry P 34 = 0 ∧
      carry U (L - 34) = 1 ∧ carry (T U L) (L - 34) = 1 ∧ carry (R U L) (L - 34) = Q U L 33) ∧
    (U 32 = 14 → Q U L 32 = 0 ∧ U 33 = 14 ∧ P 33 = 8 ∧ (A 33 = 2 + 9 * carry A (V - 33) ∧
  carry A (33 + 1) = carry A (V - 33)) ∧ carry P 34 = 0 ∧
      Q U L 33 ≠ 3 ∧
      ((T U L 33 = 9 ∧ R U L 33 = 0 ∧ (Q U L 33 = 0 ∨ Q U L 33 = 1) ∧
        carry U (L - 34) = 0 ∧ carry (T U L) (L - 34) = 1 ∧ carry (R U L) (L - 34) = Q U L 33) ∨
       (T U L 33 = 10 ∧ R U L 33 = 1 ∧ Q U L 33 = 2 ∧
        carry U (L - 34) = 1 ∧ carry (T U L) (L - 34) = 0 ∧ carry (R U L) (L - 34) = 0) ∨
       (T U L 33 = 10 ∧ R U L 33 = 2 ∧ (Q U L 33 = 4 ∨ Q U L 33 = 5) ∧
        carry U (L - 34) = 1 ∧ carry (T U L) (L - 34) = 1 ∧ carry (R U L) (L - 34) + 4 = Q U L 33))) ∧
    (U 32 = 16 → U 33 = 9 ∧ T U L 33 = 9 ∧ R U L 33 = 9 ∧ P 33 = 10 ∧ carry P 34 = 1 ∧
      carry U (L - 34) = 0 ∧ carry (T U L) (L - 34) = 0 ∧
      carry (R U L) (L - 34) = Q U L 32 - 10 ∧
      (Q U L 32 = 10 → Q U L 33 = 18) ∧ (Q U L 32 = 11 → Q U L 33 = 9) ∧
      (P 32 = 17 → 33 < V ∧ (A 33 = 2 + 9 * carry A (V - 33) ∧
  carry A (33 + 1) = carry A (V - 33))) ∧
      (P 32 = 8 → ((33 < V ∧ (A 33 = 0 + 9 * carry A (V - 33) ∧
  carry A (33 + 1) = carry A (V - 33))) ∨ 33 = V))))) ∧
    ((P 30 = 10 → Q U L 30 = 11 →
  (U 32 = 9 → Q U L 33 = 1 →
    34 < V ∧ (U 34 = 17 ∨ U 34 = 18) ∧ P 34 = 9 ∧ (A 34 = 2 + 9 * carry A (V - 34) ∧
  carry A (34 + 1) = carry A (V - 34)) ∧ carry P 35 = 0) ∧
  (U 32 = 14 → Q U L 33 ≠ 1 ∧
    (Q U L 33 = 0 →
      U 34 = 9 ∧ T U L 34 = 9 ∧ R U L 34 = 0 ∧ (Q U L 34 = 0 ∨ Q U L 34 = 1) ∧
      carry U (L - 35) = 0 ∧ carry (T U L) (L - 35) = 1 ∧
      carry (R U L) (L - 35) = Q U L 34 ∧
      ((P 34 = 1 ∧ (A 34 = 9 ∧ carry A (34 + 1) = 1 ∧ carry A (V - 34) = 0) ∧ carry P 35 = 0) ∨
       (P 34 = 10 ∧ (A 34 = 8 + 9 * carry A (V - 34) ∧
  carry A (34 + 1) = carry A (V - 34)) ∧ carry P 35 = 1)))) ∧
  (U 32 = 16 → U 34 ≤ 9 ∧
    (33 = V → U 34 = 1) ∧
    (Q U L 32 = 10 → U 34 = 0 ∨ U 34 = 1) ∧
    (Q U L 32 = 11 → U 34 = 1 ∨ U 34 = 2 ∨ U 34 = 3 ∨ U 34 = 4 ∨ U 34 = 9))))) ∧
    (P 30 = 10 → Q U L 30 = 11 → U 32 = 16 → Q U L 32 = 10 →
  Q U L 33 = 18 ∧
  Q U L 34 ≠ 4 ∧ Q U L 34 ≠ 8 ∧ Q U L 34 ≠ 12 ∧
  Q U L 34 ≠ 13 ∧ Q U L 34 ≠ 17 ∧ Q U L 34 ≠ 18 ∧
  (((U 34 = 0 ∧ T U L 34 = 2 ∧ R U L 34 = 5 ∧ Q U L 34 = 10 ∧
      carry U (L - 35) = 1 ∧ carry (T U L) (L - 35) = 0 ∧ carry (R U L) (L - 35) = 0) ∨
    (U 34 = 0 ∧ T U L 34 = 2 ∧ R U L 34 = 5 ∧ Q U L 34 = 11 ∧
      carry U (L - 35) = 1 ∧ carry (T U L) (L - 35) = 0 ∧ carry (R U L) (L - 35) = 1) ∨
    (U 34 = 1 ∧ T U L 34 = 3 ∧ R U L 34 = 7 ∧ Q U L 34 = 14 ∧
      carry U (L - 35) = 0 ∧ carry (T U L) (L - 35) = 0 ∧ carry (R U L) (L - 35) = 0) ∨
    (U 34 = 1 ∧ T U L 34 = 3 ∧ R U L 34 = 7 ∧ Q U L 34 = 15 ∧
      carry U (L - 35) = 0 ∧ carry (T U L) (L - 35) = 0 ∧ carry (R U L) (L - 35) = 1) ∨
    (U 34 = 1 ∧ T U L 34 = 3 ∧ R U L 34 = 8 ∧ Q U L 34 = 16 ∧
      carry U (L - 35) = 0 ∧ carry (T U L) (L - 35) = 1 ∧ carry (R U L) (L - 35) = 0)) ∧
   (U 34 = 0 → 35 < V ∧ P 34 = 9 ∧ carry P 35 = 1 ∧
     carry P (W - 34) = 0 ∧ carry P (W - 35) = 0 ∧
     ((A 34 = 7 + 9 * carry A (V - 34) ∧
  carry A (34 + 1) = carry A (V - 34)) ∨ (A 34 = 9 + 9 * carry A (V - 34) ∧
  carry A (34 + 1) = carry A (V - 34))))))) ∧
    (P 30 = 10 → Q U L 30 = 11 → U 32 = 16 → Q U L 32 = 10 →
  Q U L 34 ≠ 10 ∧
  (Q U L 34 = 11 ∨ Q U L 34 = 14 ∨ Q U L 34 = 15 ∨ Q U L 34 = 16) ∧
  (U 34 = 0 → Q U L 34 = 11 ∧ 36 < V ∧
    P 35 = 9 ∧ U 35 = 9 ∧ T U L 35 = 9 ∧ R U L 35 = 18 ∧
    (Q U L 35 = 16 ∨ Q U L 35 = 17) ∧
    carry U 35 = 0 ∧ carry (T U L) 35 = 0 ∧ carry (R U L) 35 = 0 ∧
    carry P 36 = 1 ∧ carry P (W - 36) = 0 ∧
    carry U (L - 36) = 1 ∧ carry (T U L) (L - 36) = 0 ∧
    carry (R U L) (L - 35) = 1 ∧
    ((A 35 = 2 + 9 * carry A (V - 35) ∧
  carry A (35 + 1) = carry A (V - 35)) ∨ (A 35 = 0 + 9 * carry A (V - 35) ∧
  carry A (35 + 1) = carry A (V - 35)))))) ∧
    (P 30 = 10 → Q U L 30 = 11 → U 32 = 16 → Q U L 32 = 10 → U 34 = 0 →
  U 36 ≠ 9 ∧ 10 ≤ U 36 ∧ U 36 ≤ 14 ∧ P 36 + 10 = U 36 ∧ P 36 ≤ 4 ∧ carry P 37 = 0 ∧
  (Q U L 35 = 16 → U 36 ≤ 12) ∧ (Q U L 35 = 17 → 12 ≤ U 36) ∧
  ((37 < V ∧ ∃ base, base ≤ 4 ∧ (A 36 = base + 9 * carry A (V - 36) ∧
  carry A (36 + 1) = carry A (V - 36)) ∧ (P 36 = base ∨ P 36 = base + 2)) ∨
    (Q U L 35 = 16 ∧ U 36 = 11 ∧ P 36 = 1 ∧ (A 36 = 9 ∧ carry A (36 + 1) = 1 ∧ carry A (V - 36) = 0))))) ∧
    (P 30 = 10 → Q U L 30 = 11 → U 32 = 16 → Q U L 32 = 10 → U 34 = 0 →
    ((37 < V ∧ (A 36 = (P 36) + 9 * carry A (V - 36) ∧
  carry A (36 + 1) = carry A (V - 36)) ∧
    (P 36 ≤ P (36 + 1) + 1 ∧ P (36 + 1) ≤ P 36 + 10 ∧
    P 36 ≤ U (36 + 1) ∧ U (36 + 1) ≤ P 36 + 10 ∧
    ((P 36 ≤ P (36 + 1) ∧ P (36 + 1) ≤ P 36 + 9 ∧
      (A (36 + 1) = (P (36 + 1) - P 36) + 9 * carry A (V - (36 + 1)) ∧
  carry A ((36 + 1) + 1) = carry A (V - (36 + 1))) ∧ 36 + 2 < V ∧ 36 + 4 < L) ∨
     (0 < P 36 ∧ P (36 + 1) + 1 = P 36 ∧ U (36 + 1) + 1 = 2 * P 36 ∧
      A (36 + 1) = 9 ∧ carry A (V - 36) = 1 ∧ carry A (V - (36 + 1)) = 0 ∧
      carry A (V - (36 + 2)) = 0 ∧ carry A (36 + 2) = 1 ∧
      carry P (W - (36 + 1)) = 0) ∨
     (P (36 + 1) = P 36 + 10 ∧ U (36 + 1) = 2 * P 36 + 1 ∧
      A (36 + 1) = 9 ∧ carry A (V - 36) = 0 ∧ carry A (V - (36 + 1)) = 1 ∧
      carry A (V - (36 + 2)) = 1 ∧ carry A (36 + 2) = 0 ∧
      carry P (W - (36 + 1)) = 1 ∧ 36 + 4 ≤ V ∧ 36 + 6 ≤ L)))) ∨
    (37 < V ∧ ∃ base, base ≤ 2 ∧ P 36 = base + 2 ∧ (A 36 = base + 9 * carry A (V - 36) ∧
  carry A (36 + 1) = carry A (V - 36)) ∧
    (base ≤ P (36 + 1) + 1 ∧ P (36 + 1) ≤ base + 10 ∧
    base + 2 ≤ U (36 + 1) ∧ U (36 + 1) ≤ base + 12 ∧
    ((base ≤ P (36 + 1) ∧ P (36 + 1) ≤ base + 9 ∧
      (A (36 + 1) = (P (36 + 1) - base) + 9 * carry A (V - (36 + 1)) ∧
  carry A ((36 + 1) + 1) = carry A (V - (36 + 1))) ∧ 36 + 2 < V ∧ 36 + 4 < L ∧
      ((P (36 + 1) ≤ 8 ∧ U (36 + 1) = P (36 + 1) + base + 2 ∧ carry P (W - (36 + 1)) = 0) ∨
       (P (36 + 1) = 9 ∧ U (36 + 1) = base + 11 + carry P (W - (36 + 1))) ∨
       (10 ≤ P (36 + 1) ∧ U (36 + 1) + 7 = P (36 + 1) + base ∧ carry P (W - (36 + 1)) = 1))) ∨
     (0 < base ∧ P (36 + 1) + 1 = base ∧ U (36 + 1) = 2 * base + 1 ∧
      (A (36 + 1) = 9 ∧ carry A ((36 + 1) + 1) = 1 ∧ carry A (V - (36 + 1)) = 0) ∧ carry P (W - (36 + 1)) = 0) ∨
     (P (36 + 1) = base + 10 ∧ U (36 + 1) = 2 * base + 3 ∧
      (A (36 + 1) = 9 ∧ carry A ((36 + 1) + 1) = 0 ∧ carry A (V - (36 + 1)) = 1) ∧ carry P (W - (36 + 1)) = 1 ∧ 36 + 4 ≤ V ∧ 36 + 6 ≤ L)))) ∨
    (Q U L 35 = 16 ∧ U 36 = 11 ∧ P 36 = 1 ∧ (A 36 = 9 ∧ carry A (36 + 1) = 1 ∧ carry A (V - 36) = 0) ∧
    (((36 + 1 = V ∧ P (36 + 1) = 10 ∧ U (36 + 1) = 2 ∧
      carry P (W - (36 + 1)) = 1 ∧ carry P (36 + 2) = 1) ∨
     (36 + 1 < V ∧ ∃ base, base ≤ 8 ∧ (A (36 + 1) = base + 9 * carry A (V - (36 + 1)) ∧
  carry A ((36 + 1) + 1) = carry A (V - (36 + 1))) ∧
      P (36 + 1) = base + 10 ∧ U (36 + 1) = base + 2 ∧
      carry P (W - (36 + 1)) = 1 ∧ carry P (36 + 2) = 1 ∧ 36 + 2 < V ∧ 36 + 4 < L) ∨
     (36 + 1 < V ∧ (A (36 + 1) = 9 ∧ carry A ((36 + 1) + 1) = 1 ∧ carry A (V - (36 + 1)) = 0) ∧ P (36 + 1) = 9 ∧
      (U (36 + 1) = 10 ∨ U (36 + 1) = 11) ∧
      carry P (36 + 2) = 0 ∧ carry A (V - (36 + 2)) = 0)))))) := by
  simpa only [Matched, LowerMismatch, UpperMismatch, FourteenNextValues,
    FourteenAncestorRows, FourteenFilteredRows, FourteenWrapRows, HighExitBad,
    UpperFiveRows, UpperFiveHighProfiles, EightMatchedPorts, UpperTenNextValues,
    ElevenZeroProfiles] using (same_u26_nine_one_fourteen_upper_ten_small_phase_successor A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne hFourteen)

#eval IO.FS.writeFile "AUDIT_REPAIRED_PROGRESS.txt" "before repaired line 644"
#print axioms same_u26_nine_one_fourteen_upper_ten_small_phase_successor

#eval IO.FS.writeFile "AUDIT_REPAIRED_PROGRESS.txt" "complete"
