import LowerLongExitAncestorFilter
namespace P196.Research.LowerFourExitInterior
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

open P196.Research.UpperTenLowerReturnInterior

open P196.Research.UpperTenLowerNineSuccessor

open P196.Research.LowerNineReflectedZeroExclusion

open P196.Research.LowerNineFiniteMatchedExit

open P196.Research.LowerFirstExitCarryPorts

open P196.Research.LowerLongExitCarryPorts

open P196.Research.LowerLongExitAncestorFilter

private theorem row_bit (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i ≤ N) : carry X i ≤ 1 :=
  carry_bounded X N hX.2.2.1 i hi

private theorem row_low (X : Nat → Nat) (i : Nat) :
    carry X (i + 1) = (X i + carry X i) / 10 := rfl

private theorem row_high (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) :
    carry X (N - i) = (X i + carry X (N - (i + 1))) / 10 := by
  have index : N - 1 - i = N - (i + 1) := by omega
  simpa only [index] using (folded_carry_transition X N i hi hX.2.2.2.1).2

private theorem row_ng (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) (hc : carry X N = 0) :
    nextColumns X N i = (X i + carry X i) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have index : N - 1 - i = N - (i + 1) := by omega
  simpa only [index] using folded_emission_no_overflow X N i hi hX.2.2.2.1 hc

private theorem row_grow (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i + 1 < N) (hc : carry X N = 1) :
    nextColumns X N (i + 1) = (X (i + 1) + carry X (i + 1)) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hi0 : i < N := by omega
  have index : N - 1 - i = N - (i + 1) := by omega
  have reflected : extended X N (N - (i + 1)) =
      (X i + carry X (N - (i + 1))) % 10 := by
    simpa only [index] using folded_delay_update X N i hi0 hX.2.2.2.1
  have emission := folded_emission_overflow X N (i + 1) hi hc
  rw [reflected] at emission
  exact emission

theorem same_terminal_lower_eight_impossible
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (widthP : W = i + 2) (widthU : L = i + 3)
    (hGrowP : carry P W = 1)
    (hPU : ∀ k, k < W + 1 → nextColumns P W k = U k)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0) (hcQ : carry (Q U L) L = 1)
    (hcB : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (pHead : P 0 = 10) (pAt : P i = 3)
    (pLowAfter : carry P (i + 1) = 0)
    (uAt : U i = 8) (uLow : carry U i = 0)
    (tLow : carry (T U L) i = 0) (rLow : carry (R U L) i = 0) : False := by
  have pZero : carry P 0 = 0 := rfl
  have uZero : carry U 0 = 0 := rfl
  have tZero : carry (T U L) 0 = 0 := rfl
  have rZero : carry (R U L) 0 = 0 := rfl
  have pLowOne : carry P 1 = 1 := by
    have equation := row_low P 0
    rw [pHead,pZero] at equation
    omega
  have pOne : P 1 = 3 := by
    have symmetry := hP.2.2.2.1 i (by omega)
    have index : W - 1 - i = 1 := by omega
    rw [index,pAt] at symmetry
    exact symmetry.symm
  have uHead : U 0 = 1 := by
    have equation := next_column_overflow_outer P W hP.1 hGrowP
    rw [hPU 0 (by omega),pLowOne,pHead] at equation
    omega
  have uOne : U 1 = 4 := by
    have equation := row_grow P W 0 hP (by omega) hGrowP
    have index : W - (0 + 1) = i + 1 := by omega
    rw [hPU (0 + 1) (by omega),pOne,pLowOne,pHead,index,pLowAfter] at equation
    omega
  have uLowOne : carry U 1 = 0 := by
    have equation := row_low U 0
    rw [uHead,uZero] at equation
    omega
  have uLowTwo : carry U 2 = 0 := by
    have equation := row_low U 1
    rw [uOne,uLowOne] at equation
    omega
  have uLowAfter : carry U (i + 1) = 0 := by
    have equation := row_low U i
    rw [uAt,uLow] at equation
    omega
  have uAfter : U (i + 1) = 4 := by
    have symmetry := hU.2.2.2.1 (i + 1) (by omega)
    have index : L - 1 - (i + 1) = 1 := by omega
    rw [index,uOne] at symmetry
    exact symmetry
  have uLowAfterTwo : carry U (i + 2) = 0 := by
    have equation := row_low U (i + 1)
    rw [uAfter,uLowAfter] at equation
    omega
  have indexHead : L - (0 + 1) = i + 2 := by omega
  have indexOne : L - (1 + 1) = i + 1 := by omega
  have indexAt : L - (i + 1) = 2 := by omega
  have tHead : T U L 0 = 2 := by
    have equation := row_ng U L 0 hU hU.1 hcU
    change T U L 0 = _ at equation
    rw [uHead,uZero,indexHead,uLowAfterTwo] at equation
    omega
  have tOne : T U L 1 = 8 := by
    have equation := row_ng U L 1 hU (by omega) hcU
    change T U L 1 = _ at equation
    rw [uOne,uLowOne,indexOne,uLowAfter] at equation
    omega
  have tAt : T U L i = 16 := by
    have equation := row_ng U L i hU (by omega) hcU
    change T U L i = _ at equation
    rw [uAt,uLow,indexAt,uLowTwo] at equation
    omega
  have tLowOne : carry (T U L) 1 = 0 := by
    have equation := row_low (T U L) 0
    rw [tHead,tZero] at equation
    omega
  have tLowTwo : carry (T U L) 2 = 0 := by
    have equation := row_low (T U L) 1
    rw [tOne,tLowOne] at equation
    omega
  have tLowAfter : carry (T U L) (i + 1) = 1 := by
    have equation := row_low (T U L) i
    rw [tAt,tLow] at equation
    omega
  have tAfter : T U L (i + 1) = 8 := by
    have symmetry := hT.2.2.2.1 (i + 1) (by omega)
    have index : L - 1 - (i + 1) = 1 := by omega
    rw [index,tOne] at symmetry
    exact symmetry
  have tLowAfterTwo : carry (T U L) (i + 2) = 0 := by
    have equation := row_low (T U L) (i + 1)
    rw [tAfter,tLowAfter] at equation
    omega
  have rHead : R U L 0 = 4 := by
    have equation := row_ng (T U L) L 0 hT hT.1 hcT
    change R U L 0 = _ at equation
    rw [tHead,tZero,indexHead,tLowAfterTwo] at equation
    omega
  have rOne : R U L 1 = 17 := by
    have equation := row_ng (T U L) L 1 hT (by omega) hcT
    change R U L 1 = _ at equation
    rw [tOne,tLowOne,indexOne,tLowAfter] at equation
    omega
  have rAt : R U L i = 12 := by
    have equation := row_ng (T U L) L i hT (by omega) hcT
    change R U L i = _ at equation
    rw [tAt,tLow,indexAt,tLowTwo] at equation
    omega
  have rLowAfter : carry (R U L) (i + 1) = 1 := by
    have equation := row_low (R U L) i
    rw [rAt,rLow] at equation
    omega
  have rAfter : R U L (i + 1) = 17 := by
    have symmetry := hR.2.2.2.1 (i + 1) (by omega)
    have index : L - 1 - (i + 1) = 1 := by omega
    rw [index,rOne] at symmetry
    exact symmetry
  have rLowAfterTwo : carry (R U L) (i + 2) = 1 := by
    have equation := row_low (R U L) (i + 1)
    rw [rAfter,rLowAfter] at equation
    omega
  have qHead : Q U L 0 = 9 := by
    have equation := row_ng (R U L) L 0 hR hR.1 hcR
    change Q U L 0 = _ at equation
    rw [rHead,rZero,indexHead,rLowAfterTwo] at equation
    omega
  have qLowOne : carry (Q U L) 1 = 0 := by
    have zeroCarry : carry (Q U L) 0 = 0 := rfl
    have equation := row_low (Q U L) 0
    rw [qHead,zeroCarry] at equation
    omega
  have bHead : nextColumns (Q U L) L 0 = 10 := by
    have equation := next_column_overflow_outer (Q U L) L hU.1 hcQ
    rw [qHead,qLowOne] at equation
    omega
  have bFinal := row_high (nextColumns (Q U L) L) (L + 1) 0 hB (by omega)
  simp only [Nat.sub_zero] at bFinal
  rw [hcB,bHead] at bFinal
  omega


theorem same_u26_nine_one_fourteen_lower_four_exit_interior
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
    ((((((((((((((((((((((((((P 25 = 2 ∧ 31 ≤ V ∧ 33 ≤ L ∧ P 28 = 9 ∧ P 29 = 4 ∧ Matched A V 29 0 ∧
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
      carry P (36 + 2) = 0 ∧ carry A (V - (36 + 2)) = 0))))))) ∧
    (P 30 = 10 → Q U L 30 = 11 → U 32 = 16 → Q U L 32 = 10 → U 34 = 0 →
  37 < V ∧
  (Q U L 35 = 16 → U 36 = 11 → U 37 ≠ 2) ∧
  (LowerMismatch A V 36 →
    ((∃ base, 1 ≤ base ∧ base ≤ 8 ∧ Matched A V 37 base ∧
      P 37 = base + 10 ∧ U 37 = base + 2 ∧
      carry P (W - 37) = 1 ∧ carry P 38 = 1 ∧ 38 < V ∧ 40 < L) ∨
     (LowerMismatch A V 37 ∧ P 37 = 9 ∧ (U 37 = 10 ∨ U 37 = 11) ∧
      carry P 38 = 0 ∧ carry A (V - 38) = 0))))) ∧
    (P 30 = 10 → Q U L 30 = 11 → U 32 = 16 → Q U L 32 = 10 → U 34 = 0 →
  LowerMismatch A V 36 →
  38 < V ∧
  (LowerMismatch A V 37 → U 38 ≠ 0 ∧
    ((∃ base, 1 ≤ base ∧ base ≤ 8 ∧ Matched A V 38 base ∧
      P 38 = base + 10 ∧ U 38 = base ∧
      carry P (W - 38) = 1 ∧ carry P 39 = 1 ∧ 39 < V ∧ 41 < L) ∨
     (LowerMismatch A V 38 ∧ P 38 = 9 ∧
      ((U 38 = 9 ∧ carry P (W - 38) = 1) ∨
       (U 38 = 18 ∧ carry P (W - 38) = 0)) ∧
      carry P 39 = 0 ∧ carry A (V - 39) = 0))))) ∧
    (P 30 = 10 → Q U L 30 = 11 → U 32 = 16 → Q U L 32 = 10 → U 34 = 0 →
      LowerMismatch A V 36 → LowerMismatch A V 37 → U 38 ≠ 18)) ∧
    (Q U L 0 ≠ 8 →
      P 30 = 10 → Q U L 30 = 11 → U 32 = 16 → Q U L 32 = 10 → U 34 = 0 →
      LowerMismatch A V 36 → LowerMismatch A V 37 →
      ∃ j base, 37 < j ∧ j + 1 < V ∧ base ≤ 8 ∧
        Matched A V j base ∧ P j = base + 10 ∧ U j = base ∧
        carry P (W - j) = 1 ∧ carry P (j + 1) = 1 ∧ j + 3 < L ∧
        (∀ k, 37 ≤ k → k < j → LowerMismatch A V k ∧ P k = 9 ∧
          carry P (k + 1) = 0 ∧ carry P (W - k) = 1) ∧
        (∀ k, 37 < k → k < j → U k = 9))) ∧
    (Q U L 0 ≠ 8 →
      P 30 = 10 → Q U L 30 = 11 → U 32 = 16 → Q U L 32 = 10 → U 34 = 0 →
      LowerMismatch A V 36 → LowerMismatch A V 37 →
      ∃ j base, 37 < j ∧ j + 1 < V ∧ base ≤ 8 ∧
        Matched A V j base ∧ P j = base + 10 ∧ U j = base ∧
        carry P (W - j) = 1 ∧ carry P (j + 1) = 1 ∧ j + 3 < L ∧
        (∀ k, 37 ≤ k → k < j → LowerMismatch A V k ∧ P k = 9 ∧
          carry P (k + 1) = 0 ∧ carry P (W - k) = 1) ∧
        (∀ k, 37 < k → k < j → U k = 9) ∧
        (carry U j = 1 ∧ carry U (j + 1) = 0 ∧ carry U (L - j) = 0 ∧
    carry (T U L) j = 0 ∧
    T U L j = 2 * base + 1 + carry U (L - (j + 1)) ∧
    T U L 37 ≤ 3 ∧ carry (T U L) (37 + 1) = 0 ∧
    (∀ k, 37 < k → k < j → T U L k = 9)) ∧
        (base = 0 → 38 < j ∧ j ≤ 41 ∧
          (carry U j = 1 ∧ carry (T U L) j = 0 ∧ carry (R U L) j = 1 ∧
    carry U (j + 1) = 0 ∧ carry (T U L) (j + 1) = 0 ∧
    carry (R U L) (j + 1) = 0 ∧
    carry U (L - j) = 0 ∧ carry (T U L) (L - j) = 0 ∧
    carry (R U L) (L - j) = 0 ∧
    T U L j = 1 + carry U (L - (j + 1)) ∧
    R U L j = 2 + 2 * carry U (L - (j + 1)) + carry (T U L) (L - (j + 1)) ∧
    Q U L j = 5 + 4 * carry U (L - (j + 1)) +
      2 * carry (T U L) (L - (j + 1)) + carry (R U L) (L - (j + 1)) ∧
    (∀ k, 37 < k → k < j → R U L k = 18)) ∧
          (U (j + 1) ≤ 9 ∧ Q U L j ≠ 9 ∧
    (9 ≤ Q U L j →
      (Q U L j = 10 ∨ Q U L j = 11 ∨ Q U L j = 12) ∧
      P (j + 1) = 8 ∧ Matched A V (j + 1) 8 ∧ carry P (j + 2) = 0 ∧
      U (j + 1) = 9 ∧ T U L (j + 1) = 9 ∧ carry U (L - (j + 2)) = 1 ∧
      (Q U L j = 10 → R U L (j + 1) = 18 ∧
        Q U L (j + 1) = 16 + carry (R U L) (L - (j + 2)) ∧
        (Q U L (j + 1) = 16 ∨ Q U L (j + 1) = 17) ∧
        carry (T U L) (L - (j + 2)) = 0) ∧
      (Q U L j = 11 → R U L (j + 1) = 9 ∧ Q U L (j + 1) = 18 ∧
        carry (T U L) (L - (j + 2)) = 1 ∧ carry (R U L) (L - (j + 2)) = 0) ∧
      (Q U L j = 12 → R U L (j + 1) = 9 ∧ Q U L (j + 1) = 9 ∧
        carry (T U L) (L - (j + 2)) = 1 ∧ carry (R U L) (L - (j + 2)) = 1)))))) ∧
    (Q U L 0 ≠ 8 →
      P 30 = 10 → Q U L 30 = 11 → U 32 = 16 → Q U L 32 = 10 → U 34 = 0 →
      LowerMismatch A V 36 → LowerMismatch A V 37 →
      ∃ j base, 37 < j ∧ j + 1 < V ∧ base ≤ 8 ∧
        Matched A V j base ∧ P j = base + 10 ∧ U j = base ∧
        carry P (W - j) = 1 ∧ carry P (j + 1) = 1 ∧ j + 3 < L ∧
        (∀ k, 37 ≤ k → k < j → LowerMismatch A V k ∧ P k = 9 ∧
          carry P (k + 1) = 0 ∧ carry P (W - k) = 1) ∧
        (∀ k, 37 < k → k < j → U k = 9) ∧
        (carry U j = 1 ∧ carry U (j + 1) = 0 ∧ carry U (L - j) = 0 ∧
    carry (T U L) j = 0 ∧
    T U L j = 2 * base + 1 + carry U (L - (j + 1)) ∧
    T U L 37 ≤ 3 ∧ carry (T U L) (37 + 1) = 0 ∧
    (∀ k, 37 < k → k < j → T U L k = 9)) ∧
        (base = 0 → 38 < j ∧ j ≤ 41 ∧
          (carry U j = 1 ∧ carry (T U L) j = 0 ∧ carry (R U L) j = 1 ∧
    carry U (j + 1) = 0 ∧ carry (T U L) (j + 1) = 0 ∧
    carry (R U L) (j + 1) = 0 ∧
    carry U (L - j) = 0 ∧ carry (T U L) (L - j) = 0 ∧
    carry (R U L) (L - j) = 0 ∧
    T U L j = 1 + carry U (L - (j + 1)) ∧
    R U L j = 2 + 2 * carry U (L - (j + 1)) + carry (T U L) (L - (j + 1)) ∧
    Q U L j = 5 + 4 * carry U (L - (j + 1)) +
      2 * carry (T U L) (L - (j + 1)) + carry (R U L) (L - (j + 1)) ∧
    (∀ k, 37 < k → k < j → R U L k = 18)) ∧
          (U (j + 1) ≤ 9 ∧ Q U L j ≠ 9 ∧
    (9 ≤ Q U L j →
      (Q U L j = 10 ∨ Q U L j = 11 ∨ Q U L j = 12) ∧
      P (j + 1) = 8 ∧ Matched A V (j + 1) 8 ∧ carry P (j + 2) = 0 ∧
      U (j + 1) = 9 ∧ T U L (j + 1) = 9 ∧ carry U (L - (j + 2)) = 1 ∧
      (Q U L j = 10 → R U L (j + 1) = 18 ∧
        Q U L (j + 1) = 16 + carry (R U L) (L - (j + 2)) ∧
        (Q U L (j + 1) = 16 ∨ Q U L (j + 1) = 17) ∧
        carry (T U L) (L - (j + 2)) = 0) ∧
      (Q U L j = 11 → R U L (j + 1) = 9 ∧ Q U L (j + 1) = 18 ∧
        carry (T U L) (L - (j + 2)) = 1 ∧ carry (R U L) (L - (j + 2)) = 0) ∧
      (Q U L j = 12 → R U L (j + 1) = 9 ∧ Q U L (j + 1) = 9 ∧
        carry (T U L) (L - (j + 2)) = 1 ∧ carry (R U L) (L - (j + 2)) = 1)))) ∧
        (41 < j → carry U j = 1 ∧ carry (T U L) j = 0 ∧ carry (R U L) j = 0 ∧
    carry U (j + 1) = 0 ∧
    carry U (L - j) = 0 ∧ carry (T U L) (L - j) = 1 ∧
    carry (R U L) (L - j) = 1 ∧
    (∀ k, 37 < k → k < j → T U L k = 9) ∧
    (∀ k, 37 < k → k < j → R U L k = 9) ∧
    (∀ k, 37 < k → k < j → Q U L k = 9) ∧
    ((base = 4 ∧ carry U (L - (j + 1)) = 0 ∧
        carry (T U L) (L - (j + 1)) = 1 ∧ carry (R U L) (L - (j + 1)) = 1 ∧
        T U L j = 9 ∧ R U L j = 9 ∧ Q U L j = 9) ∨
     (base = 6 ∧ carry U (L - (j + 1)) = 1 ∧
        carry (T U L) (L - (j + 1)) = 1 ∧ carry (R U L) (L - (j + 1)) = 1 ∧
        T U L j = 14 ∧ R U L j = 9 ∧ Q U L j = 9) ∨
     (base = 7 ∧ T U L j = 15 + carry U (L - (j + 1)) ∧
        R U L j = 10 + 2 * carry U (L - (j + 1)) + carry (T U L) (L - (j + 1)) ∧
        Q U L j = 4 * carry U (L - (j + 1)) +
          2 * carry (T U L) (L - (j + 1)) + carry (R U L) (L - (j + 1))) ∨
     (base = 8 ∧ T U L j = 17 + carry U (L - (j + 1)) ∧
        R U L j = 14 + 2 * carry U (L - (j + 1)) + carry (T U L) (L - (j + 1)) ∧
        Q U L j = 8 + 4 * carry U (L - (j + 1)) +
          2 * carry (T U L) (L - (j + 1)) + carry (R U L) (L - (j + 1))))) ∧
        ((base ≤ 3 ∨ base = 5) → j ≤ 41))) ∧
    (Q U L 0 ≠ 8 →
      P 30 = 10 → Q U L 30 = 11 → U 32 = 16 → Q U L 32 = 10 → U 34 = 0 →
      LowerMismatch A V 36 → LowerMismatch A V 37 →
      ∃ j base, 37 < j ∧ j + 1 < V ∧ base ≤ 8 ∧
        Matched A V j base ∧ P j = base + 10 ∧ U j = base ∧
        carry P (W - j) = 1 ∧ carry P (j + 1) = 1 ∧ j + 3 < L ∧
        (∀ k, 37 ≤ k → k < j → LowerMismatch A V k ∧ P k = 9 ∧
          carry P (k + 1) = 0 ∧ carry P (W - k) = 1) ∧
        (∀ k, 37 < k → k < j → U k = 9) ∧
        (carry U j = 1 ∧ carry U (j + 1) = 0 ∧ carry U (L - j) = 0 ∧
    carry (T U L) j = 0 ∧
    T U L j = 2 * base + 1 + carry U (L - (j + 1)) ∧
    T U L 37 ≤ 3 ∧ carry (T U L) (37 + 1) = 0 ∧
    (∀ k, 37 < k → k < j → T U L k = 9)) ∧
        (base = 0 → 38 < j ∧ j ≤ 41 ∧
          (carry U j = 1 ∧ carry (T U L) j = 0 ∧ carry (R U L) j = 1 ∧
    carry U (j + 1) = 0 ∧ carry (T U L) (j + 1) = 0 ∧
    carry (R U L) (j + 1) = 0 ∧
    carry U (L - j) = 0 ∧ carry (T U L) (L - j) = 0 ∧
    carry (R U L) (L - j) = 0 ∧
    T U L j = 1 + carry U (L - (j + 1)) ∧
    R U L j = 2 + 2 * carry U (L - (j + 1)) + carry (T U L) (L - (j + 1)) ∧
    Q U L j = 5 + 4 * carry U (L - (j + 1)) +
      2 * carry (T U L) (L - (j + 1)) + carry (R U L) (L - (j + 1)) ∧
    (∀ k, 37 < k → k < j → R U L k = 18)) ∧
          (U (j + 1) ≤ 9 ∧ Q U L j ≠ 9 ∧
    (9 ≤ Q U L j →
      (Q U L j = 10 ∨ Q U L j = 11 ∨ Q U L j = 12) ∧
      P (j + 1) = 8 ∧ Matched A V (j + 1) 8 ∧ carry P (j + 2) = 0 ∧
      U (j + 1) = 9 ∧ T U L (j + 1) = 9 ∧ carry U (L - (j + 2)) = 1 ∧
      (Q U L j = 10 → R U L (j + 1) = 18 ∧
        Q U L (j + 1) = 16 + carry (R U L) (L - (j + 2)) ∧
        (Q U L (j + 1) = 16 ∨ Q U L (j + 1) = 17) ∧
        carry (T U L) (L - (j + 2)) = 0) ∧
      (Q U L j = 11 → R U L (j + 1) = 9 ∧ Q U L (j + 1) = 18 ∧
        carry (T U L) (L - (j + 2)) = 1 ∧ carry (R U L) (L - (j + 2)) = 0) ∧
      (Q U L j = 12 → R U L (j + 1) = 9 ∧ Q U L (j + 1) = 9 ∧
        carry (T U L) (L - (j + 2)) = 1 ∧ carry (R U L) (L - (j + 2)) = 1)))) ∧
        (41 < j → carry U j = 1 ∧ carry (T U L) j = 0 ∧ carry (R U L) j = 0 ∧
    carry U (j + 1) = 0 ∧
    carry U (L - j) = 0 ∧ carry (T U L) (L - j) = 1 ∧
    carry (R U L) (L - j) = 1 ∧
    (∀ k, 37 < k → k < j → T U L k = 9) ∧
    (∀ k, 37 < k → k < j → R U L k = 9) ∧
    (∀ k, 37 < k → k < j → Q U L k = 9) ∧
    ((base = 4 ∧ carry U (L - (j + 1)) = 0 ∧
        carry (T U L) (L - (j + 1)) = 1 ∧ carry (R U L) (L - (j + 1)) = 1 ∧
        T U L j = 9 ∧ R U L j = 9 ∧ Q U L j = 9) ∨
     (base = 6 ∧ carry U (L - (j + 1)) = 1 ∧
        carry (T U L) (L - (j + 1)) = 1 ∧ carry (R U L) (L - (j + 1)) = 1 ∧
        T U L j = 14 ∧ R U L j = 9 ∧ Q U L j = 9) ∨
     (base = 7 ∧ T U L j = 15 + carry U (L - (j + 1)) ∧
        R U L j = 10 + 2 * carry U (L - (j + 1)) + carry (T U L) (L - (j + 1)) ∧
        Q U L j = 4 * carry U (L - (j + 1)) +
          2 * carry (T U L) (L - (j + 1)) + carry (R U L) (L - (j + 1))) ∨
     (base = 8 ∧ T U L j = 17 + carry U (L - (j + 1)) ∧
        R U L j = 14 + 2 * carry U (L - (j + 1)) + carry (T U L) (L - (j + 1)) ∧
        Q U L j = 8 + 4 * carry U (L - (j + 1)) +
          2 * carry (T U L) (L - (j + 1)) + carry (R U L) (L - (j + 1))))) ∧
        ((base ≤ 3 ∨ base = 5) → j ≤ 41) ∧
        (base = 6 → j ≤ 41) ∧
        (41 < j → base = 4 ∨ base = 7 ∨ base = 8) ∧
        (41 < j → base = 7 → Q U L j ≠ 7) ∧
        (41 < j → base = 8 → Q U L j = 15 → j + 2 < V ∧
    carry U (j + 1) = 0 ∧ carry (T U L) (j + 1) = 1 ∧
    ((U (j + 1) = 17 ∧ P (j + 1) = 8 ∧ Matched A V (j + 1) 0 ∧
       carry P (W - (j + 1)) = 0 ∧ carry P (j + 2) = 0) ∨
     (U (j + 1) = 17 ∧ P (j + 1) = 17 ∧ Matched A V (j + 1) 9 ∧
       carry P (W - (j + 1)) = 1 ∧ carry P (j + 2) = 1) ∨
     (U (j + 1) = 18 ∧ P (j + 1) = 18 ∧ UpperMismatch A V (j + 1) ∧
       carry P (W - (j + 1)) = 1 ∧ carry P (j + 2) = 1))) ∧
        (41 < j → base = 4 → carry U (j + 1) = 0 ∧ carry (T U L) (j + 1) = 0 ∧
    carry (R U L) (j + 1) = 0 ∧
    ((U (j + 1) = 9 ∧ P (j + 1) = 4 ∧ Matched A V (j + 1) 0 ∧
       carry P (W - (j + 1)) = 0 ∧ carry P (j + 2) = 0) ∨
     (U (j + 1) = 4 ∧ P (j + 1) = 9 ∧ Matched A V (j + 1) 5 ∧
       carry P (W - (j + 1)) = 0 ∧ carry P (j + 2) = 1) ∨
     (U (j + 1) = 7 ∧ P (j + 1) = 11 ∧ Matched A V (j + 1) 7 ∧
       carry P (W - (j + 1)) = 1 ∧ carry P (j + 2) = 1) ∨
     (U (j + 1) = 8 ∧ P (j + 1) = 12 ∧ Matched A V (j + 1) 8 ∧
       carry P (W - (j + 1)) = 1 ∧ carry P (j + 2) = 1) ∨
     (U (j + 1) = 9 ∧ P (j + 1) = 13 ∧ Matched A V (j + 1) 9 ∧
       carry P (W - (j + 1)) = 1 ∧ carry P (j + 2) = 1) ∨
     (U (j + 1) = 8 ∧ P (j + 1) = 3 ∧ LowerMismatch A V (j + 1) ∧
       carry P (W - (j + 1)) = 0 ∧ carry P (j + 2) = 0))))) ∧
    (Q U L 0 ≠ 8 →
      P 30 = 10 → Q U L 30 = 11 → U 32 = 16 → Q U L 32 = 10 → U 34 = 0 →
      LowerMismatch A V 36 → LowerMismatch A V 37 →
      ∃ j base, 37 < j ∧ j + 1 < V ∧ base ≤ 8 ∧
        Matched A V j base ∧ P j = base + 10 ∧ U j = base ∧
        carry P (W - j) = 1 ∧ carry P (j + 1) = 1 ∧ j + 3 < L ∧
        (∀ k, 37 ≤ k → k < j → LowerMismatch A V k ∧ P k = 9 ∧
          carry P (k + 1) = 0 ∧ carry P (W - k) = 1) ∧
        (∀ k, 37 < k → k < j → U k = 9) ∧
        (carry U j = 1 ∧ carry U (j + 1) = 0 ∧ carry U (L - j) = 0 ∧
    carry (T U L) j = 0 ∧
    T U L j = 2 * base + 1 + carry U (L - (j + 1)) ∧
    T U L 37 ≤ 3 ∧ carry (T U L) (37 + 1) = 0 ∧
    (∀ k, 37 < k → k < j → T U L k = 9)) ∧
        (base = 0 → 38 < j ∧ j ≤ 41 ∧
          (carry U j = 1 ∧ carry (T U L) j = 0 ∧ carry (R U L) j = 1 ∧
    carry U (j + 1) = 0 ∧ carry (T U L) (j + 1) = 0 ∧
    carry (R U L) (j + 1) = 0 ∧
    carry U (L - j) = 0 ∧ carry (T U L) (L - j) = 0 ∧
    carry (R U L) (L - j) = 0 ∧
    T U L j = 1 + carry U (L - (j + 1)) ∧
    R U L j = 2 + 2 * carry U (L - (j + 1)) + carry (T U L) (L - (j + 1)) ∧
    Q U L j = 5 + 4 * carry U (L - (j + 1)) +
      2 * carry (T U L) (L - (j + 1)) + carry (R U L) (L - (j + 1)) ∧
    (∀ k, 37 < k → k < j → R U L k = 18)) ∧
          (U (j + 1) ≤ 9 ∧ Q U L j ≠ 9 ∧
    (9 ≤ Q U L j →
      (Q U L j = 10 ∨ Q U L j = 11 ∨ Q U L j = 12) ∧
      P (j + 1) = 8 ∧ Matched A V (j + 1) 8 ∧ carry P (j + 2) = 0 ∧
      U (j + 1) = 9 ∧ T U L (j + 1) = 9 ∧ carry U (L - (j + 2)) = 1 ∧
      (Q U L j = 10 → R U L (j + 1) = 18 ∧
        Q U L (j + 1) = 16 + carry (R U L) (L - (j + 2)) ∧
        (Q U L (j + 1) = 16 ∨ Q U L (j + 1) = 17) ∧
        carry (T U L) (L - (j + 2)) = 0) ∧
      (Q U L j = 11 → R U L (j + 1) = 9 ∧ Q U L (j + 1) = 18 ∧
        carry (T U L) (L - (j + 2)) = 1 ∧ carry (R U L) (L - (j + 2)) = 0) ∧
      (Q U L j = 12 → R U L (j + 1) = 9 ∧ Q U L (j + 1) = 9 ∧
        carry (T U L) (L - (j + 2)) = 1 ∧ carry (R U L) (L - (j + 2)) = 1)))) ∧
        (41 < j → carry U j = 1 ∧ carry (T U L) j = 0 ∧ carry (R U L) j = 0 ∧
    carry U (j + 1) = 0 ∧
    carry U (L - j) = 0 ∧ carry (T U L) (L - j) = 1 ∧
    carry (R U L) (L - j) = 1 ∧
    (∀ k, 37 < k → k < j → T U L k = 9) ∧
    (∀ k, 37 < k → k < j → R U L k = 9) ∧
    (∀ k, 37 < k → k < j → Q U L k = 9) ∧
    ((base = 4 ∧ carry U (L - (j + 1)) = 0 ∧
        carry (T U L) (L - (j + 1)) = 1 ∧ carry (R U L) (L - (j + 1)) = 1 ∧
        T U L j = 9 ∧ R U L j = 9 ∧ Q U L j = 9) ∨
     (base = 6 ∧ carry U (L - (j + 1)) = 1 ∧
        carry (T U L) (L - (j + 1)) = 1 ∧ carry (R U L) (L - (j + 1)) = 1 ∧
        T U L j = 14 ∧ R U L j = 9 ∧ Q U L j = 9) ∨
     (base = 7 ∧ T U L j = 15 + carry U (L - (j + 1)) ∧
        R U L j = 10 + 2 * carry U (L - (j + 1)) + carry (T U L) (L - (j + 1)) ∧
        Q U L j = 4 * carry U (L - (j + 1)) +
          2 * carry (T U L) (L - (j + 1)) + carry (R U L) (L - (j + 1))) ∨
     (base = 8 ∧ T U L j = 17 + carry U (L - (j + 1)) ∧
        R U L j = 14 + 2 * carry U (L - (j + 1)) + carry (T U L) (L - (j + 1)) ∧
        Q U L j = 8 + 4 * carry U (L - (j + 1)) +
          2 * carry (T U L) (L - (j + 1)) + carry (R U L) (L - (j + 1))))) ∧
        ((base ≤ 3 ∨ base = 5) → j ≤ 41) ∧
        (base = 6 → j ≤ 41) ∧
        (41 < j → base = 4 ∨ base = 7 ∨ base = 8) ∧
        (41 < j → base = 7 → Q U L j ≠ 7) ∧
        (41 < j → base = 8 → Q U L j = 15 → j + 2 < V ∧
    carry U (j + 1) = 0 ∧ carry (T U L) (j + 1) = 1 ∧
    ((U (j + 1) = 17 ∧ P (j + 1) = 8 ∧ Matched A V (j + 1) 0 ∧
       carry P (W - (j + 1)) = 0 ∧ carry P (j + 2) = 0) ∨
     (U (j + 1) = 17 ∧ P (j + 1) = 17 ∧ Matched A V (j + 1) 9 ∧
       carry P (W - (j + 1)) = 1 ∧ carry P (j + 2) = 1) ∨
     (U (j + 1) = 18 ∧ P (j + 1) = 18 ∧ UpperMismatch A V (j + 1) ∧
       carry P (W - (j + 1)) = 1 ∧ carry P (j + 2) = 1))) ∧
        (41 < j → base = 4 → carry U (j + 1) = 0 ∧ carry (T U L) (j + 1) = 0 ∧
    carry (R U L) (j + 1) = 0 ∧
    ((U (j + 1) = 9 ∧ P (j + 1) = 4 ∧ Matched A V (j + 1) 0 ∧
       carry P (W - (j + 1)) = 0 ∧ carry P (j + 2) = 0) ∨
     (U (j + 1) = 4 ∧ P (j + 1) = 9 ∧ Matched A V (j + 1) 5 ∧
       carry P (W - (j + 1)) = 0 ∧ carry P (j + 2) = 1) ∨
     (U (j + 1) = 7 ∧ P (j + 1) = 11 ∧ Matched A V (j + 1) 7 ∧
       carry P (W - (j + 1)) = 1 ∧ carry P (j + 2) = 1) ∨
     (U (j + 1) = 8 ∧ P (j + 1) = 12 ∧ Matched A V (j + 1) 8 ∧
       carry P (W - (j + 1)) = 1 ∧ carry P (j + 2) = 1) ∨
     (U (j + 1) = 9 ∧ P (j + 1) = 13 ∧ Matched A V (j + 1) 9 ∧
       carry P (W - (j + 1)) = 1 ∧ carry P (j + 2) = 1) ∨
     (U (j + 1) = 8 ∧ P (j + 1) = 3 ∧ LowerMismatch A V (j + 1) ∧
       carry P (W - (j + 1)) = 0 ∧ carry P (j + 2) = 0))) ∧
        (41 < j → base = 4 → j + 2 < V ∧ j + 4 < L)) := by
  have previous := P196.Research.LowerLongExitAncestorFilter.same_u26_nine_one_fourteen_lower_long_exit_ancestor_filter A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne hFourteen
  refine ⟨previous,?_⟩
  intro headNotEight pTen qEleven uSixteen qTen zeroAt34 lower36 lower37
  obtain ⟨j,base,after,inner,bound,matchAt,pBase,uBase,backAt,lowAfter,word,run,runU,
    carries,zeroCase,longResult,shortCases,sixShort,remainingBases,sevenQ,eightPorts,fourPorts⟩ :=
    previous.2 headNotEight pTen qEleven uSixteen qTen zeroAt34 lower36 lower37
  have aZero : carry A 0 = 0 := rfl
  have aLowOne : carry A 1 = 0 := by
    have equation := row_low A 0
    rw [hA0,aZero] at equation
    omega
  have pHead : P 0 = 10 := by
    have equation := next_column_overflow_outer A V hA.1 hGrowA
    rw [hAP 0 (by omega),hA0,aLowOne] at equation
    omega
  refine ⟨j,base,after,inner,bound,matchAt,pBase,uBase,backAt,lowAfter,word,run,runU,
    carries,zeroCase,longResult,shortCases,sixShort,remainingBases,sevenQ,eightPorts,fourPorts,?_⟩
  intro long four
  obtain ⟨ul,tl,rl,ports⟩ := fourPorts long four
  have nextRoom : j + 2 < V := by
    rcases ports with first | second | third | fourth | fifth | sixth
    · obtain ⟨_u,_p,matched,_back,_low⟩ := first
      have room := matched_terminal_room A V (j + 1) 0 inner (by omega) hGrowA matched
      omega
    · obtain ⟨_u,_p,matched,_back,_low⟩ := second
      have room := matched_terminal_room A V (j + 1) 5 inner (by omega) hGrowA matched
      omega
    · obtain ⟨_u,_p,matched,_back,_low⟩ := third
      have room := matched_terminal_room A V (j + 1) 7 inner (by omega) hGrowA matched
      omega
    · obtain ⟨_u,_p,matched,_back,_low⟩ := fourth
      have room := matched_terminal_room A V (j + 1) 8 inner (by omega) hGrowA matched
      omega
    · obtain ⟨_u,_p,matched,_back,_low⟩ := fifth
      have room := matched_terminal_room A V (j + 1) 9 inner (by omega) hGrowA matched
      omega
    · obtain ⟨uEight,pThree,_lower,_back,pLow⟩ := sixth
      by_cases terminal : j + 2 = V
      · exact False.elim (same_terminal_lower_eight_impossible P U W L (j + 1)
          hP hU hT hR hB (by omega) (by omega) hGrowP hPU hcU hcT hcR hcQ hcB
          pHead pThree (by simpa only [Nat.add_assoc,Nat.reduceAdd] using pLow)
          uEight ul tl rl)
      · omega
  exact ⟨nextRoom,by omega⟩

#print axioms same_terminal_lower_eight_impossible
#print axioms same_u26_nine_one_fourteen_lower_four_exit_interior
end P196.Research.LowerFourExitInterior
