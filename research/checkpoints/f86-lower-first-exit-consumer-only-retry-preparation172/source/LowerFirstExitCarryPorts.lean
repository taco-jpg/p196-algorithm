import LowerNineFiniteMatchedExit
import ExistingNeutralBandRunSupplier
namespace P196.Research.LowerFirstExitCarryPorts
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

/- This adapter only instantiates the repository's existing band_carry theorem.
   It is not a new proof of the neutral-run law. -/
private theorem existing_nine_band_carry
    (X : Nat → Nat) (N a b : Nat) (hX : Admissible N X)
    (hab : a < b) (hb : b ≤ N) (run : PaperBandBudgets.Band X a b 9) :
    carry X b = carry X a := by
  have current := PaperBandBudgets.band_carry X N a b 9 hX hab hb run b hab (Nat.le_refl b)
  have bit := row_bit X N a hX (by omega)
  simp only [PaperBandBudgets.kappa] at current
  omega

theorem same_lower_neutral_exit_carries
    (U : Nat → Nat) (L s j base : Nat)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hcU : carry U L = 0) (start : s < j) (room : j < L)
    (atStart : U s = 10 ∨ U s = 11)
    (atExit : U j = base) (baseBound : base ≤ 8)
    (runU : ∀ k, s < k → k < j → U k = 9) :
    carry U j = 1 ∧ carry U (j + 1) = 0 ∧ carry U (L - j) = 0 ∧
    carry (T U L) j = 0 ∧
    T U L j = 2 * base + 1 + carry U (L - (j + 1)) ∧
    T U L s ≤ 3 ∧ carry (T U L) (s + 1) = 0 ∧
    (∀ k, s < k → k < j → T U L k = 9) := by
  have bandU : PaperBandBudgets.Band U (s + 1) j 9 := by
    intro k lo hi
    exact runU k (by omega) hi
  have lowStartBit := row_bit U L s hU (by omega)
  have lowStartEquation := row_low U s
  have lowStart : carry U (s + 1) = 1 := by
    rcases atStart with ten | eleven
    · rw [ten] at lowStartEquation
      omega
    · rw [eleven] at lowStartEquation
      omega
  have exitBackBit := row_bit U L (L - (j + 1)) hU (Nat.sub_le _ _)
  have exitHighEquation := row_high U L j hU room
  rw [atExit] at exitHighEquation
  have backExit : carry U (L - j) = 0 := by omega
  have lowExit : carry U j = 1 := by
    by_cases same : j = s + 1
    · simpa only [same] using lowStart
    · have inner : s + 1 < j := by omega
      have equal := existing_nine_band_carry U L (s + 1) j hU inner (by omega) bandU
      omega
  have backStart : carry U (L - (s + 1)) = 0 := by
    by_cases same : j = s + 1
    · simpa only [same] using backExit
    · have mirror := PaperBandBudgets.band_mirror U L (s + 1) j 9 hU (by omega) bandU
      have equal := existing_nine_band_carry U L (L - j) (L - (s + 1)) hU
        (by omega) (Nat.sub_le _ _) mirror
      omega
  have lowAfterEquation := row_low U j
  rw [atExit,lowExit] at lowAfterEquation
  have lowAfter : carry U (j + 1) = 0 := by omega
  have startEmission := row_ng U L s hU (by omega) hcU
  change T U L s = _ at startEmission
  rw [backStart] at startEmission
  have smallStartT : T U L s ≤ 3 := by
    rcases atStart with ten | eleven
    · rw [ten] at startEmission
      omega
    · rw [eleven] at startEmission
      omega
  have tStartBit := row_bit (T U L) L s hT (by omega)
  have tStartEquation := row_low (T U L) s
  have lowStartT : carry (T U L) (s + 1) = 0 := by omega
  have bandT : PaperBandBudgets.Band (T U L) (s + 1) j 9 := by
    by_cases nonempty : s + 1 < j
    · have next := PaperBandBudgets.nine_run_no_overflow U L (s + 1) j hU
        nonempty (by omega) bandU hcU
      change PaperBandBudgets.Band (T U L) (s + 1) j
        (9 * (2 - carry U (s + 1) - carry U (L - j))) at next
      simpa only [lowStart,backExit,Nat.reduceSub,Nat.reduceMul] using next
    · intro k lo hi
      omega
  have lowExitT : carry (T U L) j = 0 := by
    by_cases same : j = s + 1
    · simpa only [same] using lowStartT
    · have equal := existing_nine_band_carry (T U L) L (s + 1) j hT
        (by omega) (by omega) bandT
      omega
  have exitEmission := row_ng U L j hU room hcU
  change T U L j = _ at exitEmission
  rw [atExit,lowExit] at exitEmission
  have smallLow : base + 1 < 10 := by omega
  have smallBack : base + carry U (L - (j + 1)) < 10 := by omega
  simp only [Nat.mod_eq_of_lt smallLow,Nat.mod_eq_of_lt smallBack] at exitEmission
  refine ⟨lowExit,lowAfter,backExit,lowExitT,by omega,smallStartT,lowStartT,?_⟩
  intro k lo hi
  exact bandT k (by omega) hi

theorem same_lower_zero_exit_profile
    (U : Nat → Nat) (L s j : Nat)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L))
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (nonempty : s + 1 < j) (room : j < L)
    (atStart : U s = 10 ∨ U s = 11) (atExit : U j = 0)
    (runU : ∀ k, s < k → k < j → U k = 9) :
    carry U j = 1 ∧ carry (T U L) j = 0 ∧ carry (R U L) j = 1 ∧
    carry U (j + 1) = 0 ∧ carry (T U L) (j + 1) = 0 ∧
    carry (R U L) (j + 1) = 0 ∧
    carry U (L - j) = 0 ∧ carry (T U L) (L - j) = 0 ∧
    carry (R U L) (L - j) = 0 ∧
    T U L j = 1 + carry U (L - (j + 1)) ∧
    R U L j = 2 + 2 * carry U (L - (j + 1)) + carry (T U L) (L - (j + 1)) ∧
    Q U L j = 5 + 4 * carry U (L - (j + 1)) +
      2 * carry (T U L) (L - (j + 1)) + carry (R U L) (L - (j + 1)) ∧
    (∀ k, s < k → k < j → R U L k = 18) := by
  obtain ⟨ul,ulAfter,uh,tl,tValue,tSmall,tlStart,tRun⟩ :=
    same_lower_neutral_exit_carries U L s j 0 hU hT hcU (by omega) room
      atStart atExit (Nat.zero_le 8) runU
  have ue := row_bit U L (L - (j + 1)) hU (Nat.sub_le _ _)
  have te := row_bit (T U L) L (L - (j + 1)) hT (Nat.sub_le _ _)
  have re := row_bit (R U L) L (L - (j + 1)) hR (Nat.sub_le _ _)
  have tExact : T U L j = 1 + carry U (L - (j + 1)) := by omega
  have tBound : T U L j ≤ 2 := by omega
  have tHigh := row_high (T U L) L j hT room
  have th : carry (T U L) (L - j) = 0 := by omega
  have bandT : PaperBandBudgets.Band (T U L) (s + 1) j 9 := by
    intro k lo hi
    exact tRun k (by omega) hi
  have mirrorT := PaperBandBudgets.band_mirror (T U L) L (s + 1) j 9 hT (by omega) bandT
  have equalBack := existing_nine_band_carry (T U L) L (L - j) (L - (s + 1)) hT
    (by omega) (Nat.sub_le _ _) mirrorT
  have thStart : carry (T U L) (L - (s + 1)) = 0 := by omega
  have tlBit := row_bit (T U L) L s hT (by omega)
  have startR := row_ng (T U L) L s hT (by omega) hcT
  change R U L s = _ at startR
  rw [thStart] at startR
  have rSmall : R U L s ≤ 7 := by omega
  have rlBit := row_bit (R U L) L s hR (by omega)
  have rStartEquation := row_low (R U L) s
  have rlStart : carry (R U L) (s + 1) = 0 := by omega
  have bandR : PaperBandBudgets.Band (R U L) (s + 1) j 18 := by
    have next := PaperBandBudgets.nine_run_no_overflow (T U L) L (s + 1) j hT
      nonempty (by omega) bandT hcT
    change PaperBandBudgets.Band (R U L) (s + 1) j
      (9 * (2 - carry (T U L) (s + 1) - carry (T U L) (L - j))) at next
    simpa only [tlStart,th,Nat.reduceSub,Nat.reduceMul] using next
  have rlEquation := PaperBandBudgets.band_carry (R U L) L (s + 1) j 18 hR
    nonempty (by omega) bandR j nonempty (Nat.le_refl j)
  have rl : carry (R U L) j = 1 := by
    simpa only [PaperBandBudgets.kappa,rlStart,Nat.add_zero,Nat.reduceDiv] using rlEquation
  have tAfterEquation := row_low (T U L) j
  have tlAfter : carry (T U L) (j + 1) = 0 := by omega
  have exitR := row_ng (T U L) L j hT room hcT
  change R U L j = _ at exitR
  have rExact : R U L j = 2 + 2 * carry U (L - (j + 1)) +
      carry (T U L) (L - (j + 1)) := by omega
  have rBound : R U L j ≤ 5 := by omega
  have rHigh := row_high (R U L) L j hR room
  have rh : carry (R U L) (L - j) = 0 := by omega
  have rAfterEquation := row_low (R U L) j
  have rlAfter : carry (R U L) (j + 1) = 0 := by omega
  have exitQ := row_ng (R U L) L j hR room hcR
  change Q U L j = _ at exitQ
  have qExact : Q U L j = 5 + 4 * carry U (L - (j + 1)) +
      2 * carry (T U L) (L - (j + 1)) + carry (R U L) (L - (j + 1)) := by omega
  refine ⟨ul,tl,rl,ulAfter,tlAfter,rlAfter,uh,th,rh,tExact,rExact,qExact,?_⟩
  intro k lo hi
  exact bandR k (by omega) hi

theorem same_lower_zero_exit_next_profile
    (A P U : Nat → Nat) (V W L s j : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L))
    (hWV : W = V + 1) (hLW : L = W + 1) (room : j + 1 < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ k, k < V + 1 → nextColumns A V k = P k)
    (hPU : ∀ k, k < W + 1 → nextColumns P W k = U k)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hMatch : Matched A V j 0) (pTen : P j = 10)
    (pLow : carry P (j + 1) = 1)
    (nonempty : s + 1 < j) (atStart : U s = 10 ∨ U s = 11)
    (atExit : U j = 0) (runU : ∀ k, s < k → k < j → U k = 9) :
    U (j + 1) ≤ 9 ∧ Q U L j ≠ 9 ∧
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
        carry (T U L) (L - (j + 2)) = 1 ∧ carry (R U L) (L - (j + 2)) = 1)) := by
  obtain ⟨_ul,_tl,_rl,ulAfter,tlAfter,rlAfter,_uh,_th,_rh,_tValue,_rValue,qValue,_rRun⟩ :=
    same_lower_zero_exit_profile U L s j hU hT hR hcU hcT hcR nonempty
      (by omega) atStart atExit runU
  have phase := (same_matched_ancestor_phase_step A P V j 0 hA room hGrowA hAP
    (Nat.zero_le 9) hMatch).2
  have pBound : P (j + 1) ≤ 10 := by
    rcases phase with ⟨base,bound,_matched,total⟩ | ⟨_lower,total⟩ | ⟨_upper,total⟩
    · omega
    · omega
    · omega
  have pBackBit := row_bit P W (W - (j + 1)) hP (Nat.sub_le _ _)
  have pAfterBit := row_bit P W (W - (j + 2)) hP (Nat.sub_le _ _)
  have pHigh := row_high P W (j + 1) hP (by omega)
  simp only [Nat.add_assoc,Nat.reduceAdd] at pHigh
  have emitP := row_grow P W j hP (by omega) hGrowP
  rw [hPU (j + 1) (by omega),pTen,pLow] at emitP
  have pNextCases :
      (P (j + 1) ≤ 8 ∧ carry P (W - (j + 1)) = 0 ∧
        U (j + 1) = P (j + 1) + 1) ∨
      (P (j + 1) = 9 ∧ U (j + 1) ≤ 1) ∨
      (P (j + 1) = 10 ∧ U (j + 1) = 2) := by
    by_cases low : P (j + 1) ≤ 8
    · have lowSmall : P (j + 1) + 1 < 10 := by omega
      have highSmall : P (j + 1) + carry P (W - (j + 2)) < 10 := by omega
      have backZero : carry P (W - (j + 1)) = 0 := by
        rw [pHigh, Nat.div_eq_of_lt highSmall]
      have emitted := emitP
      rw [backZero] at emitted
      have value : U (j + 1) = P (j + 1) + 1 := by
        simpa only [Nat.add_zero, Nat.mod_self, Nat.mod_eq_of_lt lowSmall] using emitted
      exact Or.inl ⟨low,backZero,value⟩
    · have upper : P (j + 1) = 9 ∨ P (j + 1) = 10 := by omega
      rcases upper with pNine | pTenNext
      · have backSmall : carry P (W - (j + 1)) < 10 := by omega
        have delay : (10 + carry P (W - (j + 1))) % 10 =
            carry P (W - (j + 1)) := by
          simp only [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt backSmall]
        have emitted := emitP
        rw [pNine,delay] at emitted
        exact Or.inr (Or.inl ⟨pNine,by omega⟩)
      · have high := pHigh
        rw [pTenNext] at high
        have backOne : carry P (W - (j + 1)) = 1 := by omega
        have emitted := emitP
        rw [pTenNext,backOne] at emitted
        exact Or.inr (Or.inr ⟨pTenNext,by omega⟩)
  have uBound : U (j + 1) ≤ 9 := by
    rcases pNextCases with low | nine | ten
    · omega
    · omega
    · omega
  have uBackBit := row_bit U L (L - (j + 1)) hU (Nat.sub_le _ _)
  have tBackBit := row_bit (T U L) L (L - (j + 1)) hT (Nat.sub_le _ _)
  have rBackBit := row_bit (R U L) L (L - (j + 1)) hR (Nat.sub_le _ _)
  have uNextBit := row_bit U L (L - (j + 2)) hU (Nat.sub_le _ _)
  have tNextBit := row_bit (T U L) L (L - (j + 2)) hT (Nat.sub_le _ _)
  have rNextBit := row_bit (R U L) L (L - (j + 2)) hR (Nat.sub_le _ _)
  have highConclusion : 9 ≤ Q U L j →
      Q U L j ≠ 9 ∧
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
        carry (T U L) (L - (j + 2)) = 1 ∧ carry (R U L) (L - (j + 2)) = 1) := by
    intro qHigh
    have uBack : carry U (L - (j + 1)) = 1 := by omega
    have uHigh := row_high U L (j + 1) hU (by omega)
    simp only [Nat.add_assoc,Nat.reduceAdd] at uHigh
    have uNine : U (j + 1) = 9 := by omega
    have uNext : carry U (L - (j + 2)) = 1 := by omega
    have pEight : P (j + 1) = 8 := by
      rcases pNextCases with low | nine | ten
      · omega
      · omega
      · omega
    have matchEight : Matched A V (j + 1) 8 := by
      rcases phase with ⟨base,bound,matched,total⟩ | ⟨_lower,total⟩ | ⟨_upper,total⟩
      · have baseEq : base = 8 := by omega
        simpa only [baseEq] using matched
      · omega
      · omega
    have pLowEquation := row_low P (j + 1)
    simp only [Nat.add_assoc,Nat.reduceAdd] at pLowEquation
    have pLowNext : carry P (j + 2) = 0 := by omega
    have emitT := row_ng U L (j + 1) hU (by omega) hcU
    change T U L (j + 1) = _ at emitT
    simp only [Nat.add_assoc,Nat.reduceAdd,uNine,ulAfter,uNext,Nat.add_zero,
      Nat.reduceMod] at emitT
    have tNine : T U L (j + 1) = 9 := by omega
    have tHigh := row_high (T U L) L (j + 1) hT (by omega)
    simp only [Nat.add_assoc,Nat.reduceAdd] at tHigh
    have tBackNext : carry (T U L) (L - (j + 1)) = carry (T U L) (L - (j + 2)) := by omega
    have emitR := row_ng (T U L) L (j + 1) hT (by omega) hcT
    change R U L (j + 1) = _ at emitR
    simp only [Nat.add_assoc,Nat.reduceAdd] at emitR
    have rHigh := row_high (R U L) L (j + 1) hR (by omega)
    simp only [Nat.add_assoc,Nat.reduceAdd] at rHigh
    have emitQ := row_ng (R U L) L (j + 1) hR (by omega) hcR
    change Q U L (j + 1) = _ at emitQ
    simp only [Nat.add_assoc,Nat.reduceAdd] at emitQ
    have notNine : Q U L j ≠ 9 := by
      intro nine
      have tZero : carry (T U L) (L - (j + 2)) = 0 := by omega
      have rZero : carry (R U L) (L - (j + 1)) = 0 := by omega
      have rEighteen : R U L (j + 1) = 18 := by omega
      omega
    have cases : Q U L j = 10 ∨ Q U L j = 11 ∨ Q U L j = 12 := by omega
    refine ⟨notNine,cases,pEight,matchEight,pLowNext,uNine,tNine,uNext,?_,?_,?_⟩
    · intro ten
      have tZero : carry (T U L) (L - (j + 2)) = 0 := by omega
      have rEighteen : R U L (j + 1) = 18 := by omega
      have qNext : Q U L (j + 1) = 16 + carry (R U L) (L - (j + 2)) := by omega
      exact ⟨rEighteen,qNext,by omega,tZero⟩
    · intro eleven
      have tOne : carry (T U L) (L - (j + 2)) = 1 := by omega
      have rNine : R U L (j + 1) = 9 := by omega
      have rZero : carry (R U L) (L - (j + 2)) = 0 := by omega
      have qNext : Q U L (j + 1) = 18 := by omega
      exact ⟨rNine,qNext,tOne,rZero⟩
    · intro twelve
      have tOne : carry (T U L) (L - (j + 2)) = 1 := by omega
      have rNine : R U L (j + 1) = 9 := by omega
      have rOne : carry (R U L) (L - (j + 2)) = 1 := by omega
      have qNext : Q U L (j + 1) = 9 := by omega
      exact ⟨rNine,qNext,tOne,rOne⟩
  refine ⟨uBound,?_,?_⟩
  · intro nine
    exact (highConclusion (by omega)).1 nine
  · intro qHigh
    exact (highConclusion qHigh).2

theorem same_lower_zero_exit_is_nearby
    (U : Nat → Nat) (L s j : Nat)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0) (hcQ : carry (Q U L) L = 1)
    (hcB : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hcC : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ k, k < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) k ≤ 9)
    (nonempty : s + 1 < j) (room : j < L)
    (atStart : U s = 10 ∨ U s = 11) (atExit : U j = 0)
    (runU : ∀ k, s < k → k < j → U k = 9) : j ≤ s + 4 := by
  by_cases short : j ≤ s + 4
  · exact short
  · obtain ⟨_ul,_tl,_rl,_ula,_tla,_rla,_uh,_th,_rh,_tv,_rv,_qv,runR⟩ :=
      same_lower_zero_exit_profile U L s j hU hT hR hcU hcT hcR
        nonempty room atStart atExit runU
    have rOne : R U L (s + 1) = 18 := runR (s + 1) (by omega) (by omega)
    have rTwo : R U L (s + 2) = 18 := runR (s + 2) (by omega) (by omega)
    have rThree : R U L (s + 3) = 18 := runR (s + 3) (by omega) (by omega)
    have rFour : R U L (s + 4) = 18 := runR (s + 4) (by omega) (by omega)
    have lowBitOne := row_bit (R U L) L (s + 1) hR (by omega)
    have lowBitTwo := row_bit (R U L) L (s + 2) hR (by omega)
    have lowTwoEquation := row_low (R U L) (s + 1)
    have lowThreeEquation := row_low (R U L) (s + 2)
    simp only [Nat.add_assoc,Nat.reduceAdd,rOne] at lowTwoEquation
    simp only [Nat.add_assoc,Nat.reduceAdd,rTwo] at lowThreeEquation
    have lowTwo : carry (R U L) (s + 2) = 1 := by omega
    have lowThree : carry (R U L) (s + 3) = 1 := by omega
    have afterThree := row_bit (R U L) L (L - (s + 4)) hR (Nat.sub_le _ _)
    have afterFour := row_bit (R U L) L (L - (s + 5)) hR (Nat.sub_le _ _)
    have highThreeEquation := row_high (R U L) L (s + 3) hR (by omega)
    have highFourEquation := row_high (R U L) L (s + 4) hR (by omega)
    simp only [Nat.add_assoc,Nat.reduceAdd,rThree] at highThreeEquation
    simp only [Nat.add_assoc,Nat.reduceAdd,rFour] at highFourEquation
    have highThree : carry (R U L) (L - (s + 3)) = 1 := by omega
    have highFour : carry (R U L) (L - (s + 4)) = 1 := by omega
    have emitTwo := row_ng (R U L) L (s + 2) hR (by omega) hcR
    have emitThree := row_ng (R U L) L (s + 3) hR (by omega) hcR
    change Q U L (s + 2) = _ at emitTwo
    change Q U L (s + 3) = _ at emitThree
    have qTwo : Q U L (s + 2) = 18 := by
      simpa only [Nat.add_assoc,Nat.reduceAdd,rTwo,lowTwo,highThree,Nat.reduceMod] using emitTwo
    have qThree : Q U L (s + 3) = 18 := by
      simpa only [Nat.add_assoc,Nat.reduceAdd,rThree,lowThree,highFour,Nat.reduceMod] using emitThree
    have qLowBit := row_bit (Q U L) L (s + 2) hQ (by omega)
    have qAfterBit := row_bit (Q U L) L (L - (s + 4)) hQ (Nat.sub_le _ _)
    have qLowEquation := row_low (Q U L) (s + 2)
    have qHighEquation := row_high (Q U L) L (s + 3) hQ (by omega)
    simp only [Nat.add_assoc,Nat.reduceAdd,qTwo] at qLowEquation
    simp only [Nat.add_assoc,Nat.reduceAdd,qThree] at qHighEquation
    have qLow : carry (Q U L) (s + 3) = 1 := by omega
    have qHigh : carry (Q U L) (L - (s + 3)) = 1 := by omega
    have emitB := row_grow (Q U L) L (s + 2) hQ (by omega) hcQ
    have bEighteen : nextColumns (Q U L) L (s + 3) = 18 := by
      simpa only [Nat.add_assoc,Nat.reduceAdd,qTwo,qThree,qLow,qHigh,Nat.reduceMod] using emitB
    have compatible := two_nongrowth_profile_adjacent (nextColumns (Q U L) L) (L + 1)
      hB.2.2.1 hB.2.2.2.1 hcB hcC hsmall (s + 2) (by omega)
    simp only [Nat.add_assoc,Nat.reduceAdd,bEighteen] at compatible
    exact False.elim (compatible.2.2.2.1 (by decide))


theorem same_u26_nine_one_fourteen_lower_first_exit_carry_ports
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
    (((((((((((((((((((((((P 25 = 2 ∧ 31 ≤ V ∧ 33 ≤ L ∧ P 28 = 9 ∧ P 29 = 4 ∧ Matched A V 29 0 ∧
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
        carry (T U L) (L - (j + 2)) = 1 ∧ carry (R U L) (L - (j + 2)) = 1))))) := by
  have previous := P196.Research.LowerNineFiniteMatchedExit.same_u26_nine_one_fourteen_lower_has_finite_matched_exit A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne hFourteen
  refine ⟨previous,?_⟩
  intro headNotEight pTen qEleven uSixteen qTen zeroAt34 lower36 lower37
  obtain ⟨j,base,after,inner,bound,matchAt,pBase,uBase,backAt,lowAfter,word,run,runU⟩ :=
    previous.2 headNotEight pTen qEleven uSixteen qTen zeroAt34 lower36 lower37
  have interior := previous.1.1.1.2 pTen qEleven uSixteen qTen zeroAt34
  have branch := interior.2.2 lower36
  have atStart : U 37 = 10 ∨ U 37 = 11 := by
    rcases branch with matched | continuing
    · obtain ⟨oldBase,_positive,_bound,matched,rest⟩ := matched
      have lowMatch := matched.2
      have lowMismatch := lower37.2.1
      have backMismatch := lower37.2.2
      simp only [Nat.reduceAdd] at lowMatch lowMismatch
      omega
    · exact continuing.2.2.1
  have notZero38 : U 38 ≠ 0 :=
    ((previous.1.1.2 pTen qEleven uSixteen qTen zeroAt34 lower36).2 lower37).1
  clear previous
  have carries := same_lower_neutral_exit_carries U L 37 j base hU hT hcU
    after (by omega) atStart uBase bound runU
  refine ⟨j,base,after,inner,bound,matchAt,pBase,uBase,backAt,lowAfter,word,run,runU,carries,?_⟩
  intro baseZero
  have uZero : U j = 0 := by simpa only [baseZero] using uBase
  have nonempty : 38 < j := by
    by_cases same : j = 38
    · have zero38 : U 38 = 0 := by simpa only [same] using uZero
      exact False.elim (notZero38 zero38)
    · omega
  have zeroProfile := same_lower_zero_exit_profile U L 37 j hU hT hR hcU hcT hcR
    (by omega) (by omega) atStart uZero runU
  have zeroMatch : Matched A V j 0 := by simpa only [baseZero] using matchAt
  have pTenAt : P j = 10 := by simpa only [baseZero,Nat.zero_add] using pBase
  have nextProfile := same_lower_zero_exit_next_profile A P U V W L 37 j
    hA hP hU hT hR hWV hLW inner hGrowA hGrowP hAP hPU hcU hcT hcR
    zeroMatch pTenAt lowAfter (by omega) atStart uZero runU
  have nearby := same_lower_zero_exit_is_nearby U L 37 j hU hT hR hQ hB
    hcU hcT hcR hcQ hcB hcC hsmall (by omega) (by omega) atStart uZero runU
  exact ⟨nonempty,by omega,zeroProfile,nextProfile⟩

#print axioms same_lower_neutral_exit_carries
#print axioms same_lower_zero_exit_profile
#print axioms same_lower_zero_exit_next_profile
#print axioms same_lower_zero_exit_is_nearby
#print axioms same_u26_nine_one_fourteen_lower_first_exit_carry_ports
end P196.Research.LowerFirstExitCarryPorts
