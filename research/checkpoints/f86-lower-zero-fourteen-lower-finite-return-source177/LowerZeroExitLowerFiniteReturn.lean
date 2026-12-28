import LowerZeroExitMatchedFourteen
namespace P196.Research.LowerZeroExitLowerFiniteReturn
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

open P196.Research.LowerFourExitInterior

open P196.Research.LowerLargeExitSupport

open P196.Research.LowerFourReturnSuccessor

open P196.Research.LowerZeroNinePhaseExit

open P196.Research.LowerZeroExitMatchedFourteen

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


private theorem one_low_two_high_lower_bound
    (u t e f : Nat) (eb : e ≤ 1) (fb : f ≤ 1)
    (uh : 1 = (u + e) / 10)
    (tv : t = (u + 1) % 10 + (u + e) % 10)
    (th : 1 = (t + f) / 10) :
    14 ≤ u := by
  by_cases large : 14 ≤ u
  · exact large
  · have cases : u = 9 ∨ 10 ≤ u := by omega
    rcases cases with nine | ten
    · have eOne : e = 1 := by omega
      rw [nine,eOne] at tv
      omega
    · have uMod : (u + 1) % 10 = u + 1 - 10 := by
        rw [Nat.mod_eq_sub_mod (by omega : 10 ≤ u + 1)]
        exact Nat.mod_eq_of_lt (by omega)
      have ueMod : (u + e) % 10 = u + e - 10 := by
        rw [Nat.mod_eq_sub_mod (by omega : 10 ≤ u + e)]
        exact Nat.mod_eq_of_lt (by omega)
      rw [uMod,ueMod] at tv
      omega

private theorem fourteen_one_low_profile
    (t r q e f g : Nat)
    (eb : e ≤ 1) (fb : f ≤ 1) (gb : g ≤ 1)
    (tv : t = (14 + 1) % 10 + (14 + e) % 10)
    (th : 1 = (t + f) / 10)
    (rv : r = t % 10 + (t + f) % 10)
    (rh : 1 = (r + g) / 10)
    (qv : q = r % 10 + (r + g) % 10) :
    t = 9 ∧ r = 9 ∧ q = 9 ∧ e = 0 ∧ f = 1 ∧ g = 1 := by
  have cases : e = 0 ∨ e = 1 := by omega
  rcases cases with eZero | eOne
  · rw [eZero] at tv
    have tNine : t = 9 := by omega
    have fOne : f = 1 := by omega
    rw [tNine,fOne] at rv
    have rNine : r = 9 := by omega
    have gOne : g = 1 := by omega
    rw [rNine,gOne] at qv
    exact ⟨tNine,rNine,by omega,eZero,fOne,gOne⟩
  · rw [eOne] at tv
    have tTen : t = 10 := by omega
    have fMod : (10 + f) % 10 = f := by
      have commuted : 10 + f = f + 10 := by omega
      rw [commuted,Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [tTen,fMod] at rv
    omega

private theorem long_exit_scalar
    (base e f g t r q : Nat)
    (baseBound : base ≤ 8) (eb : e ≤ 1) (fb : f ≤ 1) (gb : g ≤ 1)
    (tv : t = 2 * base + 1 + e)
    (th : 1 = (t + f) / 10)
    (rv : r = t % 10 + (t + f) % 10)
    (rh : 1 = (r + g) / 10)
    (qv : q = r % 10 + (r + g) % 10) :
    (base = 4 ∧ e = 0 ∧ f = 1 ∧ g = 1 ∧ t = 9 ∧ r = 9 ∧ q = 9) ∨
    (base = 6 ∧ e = 1 ∧ f = 1 ∧ g = 1 ∧ t = 14 ∧ r = 9 ∧ q = 9) ∨
    (base = 7 ∧ t = 15 + e ∧ r = 10 + 2 * e + f ∧ q = 4 * e + 2 * f + g) ∨
    (base = 8 ∧ t = 17 + e ∧ r = 14 + 2 * e + f ∧ q = 8 + 4 * e + 2 * f + g) := by
  have hCases : base = 4 ∨ base = 6 ∨ base = 7 ∨ base = 8 := by omega
  rcases hCases with four | six | seven | eight
  · exact Or.inl ⟨four,by omega,by omega,by omega,by omega,by omega,by omega⟩
  · exact Or.inr (Or.inl ⟨six,by omega,by omega,by omega,by omega,by omega,by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨seven,by omega,by omega,by omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨eight,by omega,by omega,by omega⟩))

private theorem four_zero_tail_has_room
    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hWV : W = V + 1) (hLW : L = W + 1) (inside : i < V)
    (hA0 : A 0 = 9) (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ k, k < V + 1 → nextColumns A V k = P k)
    (hPU : ∀ k, k < W + 1 → nextColumns P W k = U k)
    (pFour : P i = 4) (pLow : carry P (i + 1) = 0)
    (uHigh : carry U (L - (i + 1)) = 1) : i + 1 < V := by
  by_cases room : i + 1 < V
  · exact room
  · have atEnd : i + 1 = V := by omega
    have lowA1 : carry A 1 = 0 := by
      change (A 0 + 0) / 10 = 0
      rw [hA0]
    have outerA := next_column_overflow_outer A V hA.1 hGrowA
    rw [hAP 0 (by omega),lowA1,hA0] at outerA
    have pHead : P 0 = 10 := by omega
    have lowP1 : carry P 1 = 1 := by
      change (P 0 + 0) / 10 = 1
      rw [pHead]
    have outerP := next_column_overflow_outer P W hP.1 hGrowP
    rw [hPU 0 (by omega),lowP1,pHead] at outerP
    have uHead : U 0 = 1 := by omega
    have reflected := hP.2.2.2.1 i (by omega)
    have mirrorIndex : W - 1 - i = 1 := by omega
    rw [mirrorIndex,pFour] at reflected
    have pFirst : P 1 = 4 := reflected.symm
    have tailIndex : W - 1 = i + 1 := by omega
    have tailLow : carry P (W - 1) = 0 := by
      simpa only [tailIndex] using pLow
    have firstEmit := row_grow P W 0 hP (by omega) hGrowP
    rw [hPU 1 (by omega),pFirst,lowP1,pHead,tailLow] at firstEmit
    have firstFive : U 1 = 5 := by omega
    have lowU1 : carry U 1 = 0 := by
      change (U 0 + 0) / 10 = 0
      rw [uHead]
    have lowU2 := row_low U 1
    rw [firstFive,lowU1] at lowU2
    have tailUIndex : L - (i + 1) = 2 := by omega
    rw [tailUIndex] at uHigh
    omega

private theorem lower_four_output_fourteen
    (p k u : Nat) (pLower : 9 ≤ p) (pUpper : p ≤ 18) (kb : k ≤ 1)
    (emit : u = p % 10 + (4 + k) % 10) (uLower : 14 ≤ u) :
    u = 14 ∧ p = 9 ∧ k = 1 := by
  have kMod : (4 + k) % 10 = 4 + k := Nat.mod_eq_of_lt (by omega)
  rw [kMod] at emit
  by_cases pSmall : p < 10
  · have pNine : p = 9 := by omega
    rw [pNine] at emit
    exact ⟨by omega,pNine,by omega⟩
  · have pMod : p % 10 = p - 10 := by
      rw [Nat.mod_eq_sub_mod (by omega : 10 ≤ p)]
      exact Nat.mod_eq_of_lt (by omega)
    rw [pMod] at emit
    omega

private theorem nine_one_low_profile
    (t r q e f g : Nat)
    (eb : e ≤ 1) (fb : f ≤ 1) (gb : g ≤ 1)
    (uh : 0 = (9 + e) / 10)
    (tv : t = (9 + 1) % 10 + (9 + e) % 10)
    (th : 1 = (t + f) / 10)
    (rv : r = t % 10 + (t + f) % 10)
    (rh : 1 = (r + g) / 10)
    (qv : q = r % 10 + (r + g) % 10) :
    t = 9 ∧ r = 9 ∧ q = 9 ∧ e = 0 ∧ f = 1 ∧ g = 1 := by
  have eZero : e = 0 := by omega
  rw [eZero] at tv
  have tNine : t = 9 := by omega
  have fOne : f = 1 := by omega
  rw [tNine,fOne] at rv
  have rNine : r = 9 := by omega
  have gOne : g = 1 := by omega
  rw [rNine,gOne] at qv
  exact ⟨tNine,rNine,by omega,eZero,fOne,gOne⟩

private theorem fourteen_or_nine_next_lows
    (U : Nat → Nat) (L n : Nat)
    (uCase : U n = 14 ∨ U n = 9)
    (tNine : T U L n = 9) (rNine : R U L n = 9)
    (uLow : carry U n = 1)
    (tLow : carry (T U L) n = 0) (rLow : carry (R U L) n = 0) :
    carry U (n + 1) = 1 ∧ carry (T U L) (n + 1) = 0 ∧
    carry (R U L) (n + 1) = 0 := by
  have ue := row_low U n
  have te := row_low (T U L) n
  have re := row_low (R U L) n
  rw [uLow] at ue
  rw [tNine,tLow] at te
  rw [rNine,rLow] at re
  rcases uCase with fourteen | nine
  · rw [fourteen] at ue
    exact ⟨by omega,by omega,by omega⟩
  · rw [nine] at ue
    exact ⟨by omega,by omega,by omega⟩

theorem same_zero_exit_fourteen_lower_successor
    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L))
    (hWV : W = V + 1) (hLW : L = W + 1) (inside : i < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ k, k < V + 1 → nextColumns A V k = P k)
    (hPU : ∀ k, k < W + 1 → nextColumns P W k = U k)
    (hA0 : A 0 = 9)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (state : ZeroNineExit A P U V W L i)
    (uFourteen : U i = 14) (lower : LowerMismatch A V i) :
    i + 1 < V ∧ i + 3 < L ∧
    P (i + 1) = 9 ∧ LowerMismatch A V (i + 1) ∧
    carry P (i + 2) = 0 ∧ carry P (W - (i + 1)) = 1 ∧
    U (i + 1) = 14 ∧ T U L (i + 1) = 9 ∧
    R U L (i + 1) = 9 ∧ Q U L (i + 1) = 9 ∧
    carry U (i + 1) = 1 ∧ carry (T U L) (i + 1) = 0 ∧
    carry (R U L) (i + 1) = 0 ∧
    carry U (L - (i + 2)) = 0 ∧
    carry (T U L) (L - (i + 2)) = 1 ∧
    carry (R U L) (L - (i + 2)) = 1 := by
  obtain ⟨uLow,tLow,rLow,_pBack,pLow,selected,profiles⟩ := state
  have pFour : P i = 4 := by
    rcases selected with first | second | third
    · exact first.2.1
    · have incompatible := second.1
      omega
    · have incompatible := third.1
      omega
  obtain ⟨tNine,rNine,_qNine,uHigh,tHigh,rHigh⟩ := profiles uFourteen
  have room := four_zero_tail_has_room A P U V W L i hA hP hWV hLW inside
    hA0 hGrowA hGrowP hAP hPU pFour pLow uHigh
  have uLowEquation := row_low U i
  have tLowEquation := row_low (T U L) i
  have rLowEquation := row_low (R U L) i
  rw [uFourteen,uLow] at uLowEquation
  rw [tNine,tLow] at tLowEquation
  rw [rNine,rLow] at rLowEquation
  have nextUl : carry U (i + 1) = 1 := by omega
  have nextTl : carry (T U L) (i + 1) = 0 := by omega
  have nextRl : carry (R U L) (i + 1) = 0 := by omega
  have eb := row_bit U L (L - (i + 2)) hU (Nat.sub_le _ _)
  have fb := row_bit (T U L) L (L - (i + 2)) hT (Nat.sub_le _ _)
  have gb := row_bit (R U L) L (L - (i + 2)) hR (Nat.sub_le _ _)
  have nextUHigh := row_high U L (i + 1) hU (by omega)
  have nextTHigh := row_high (T U L) L (i + 1) hT (by omega)
  have nextRHigh := row_high (R U L) L (i + 1) hR (by omega)
  simp only [Nat.add_assoc,Nat.reduceAdd,uHigh] at nextUHigh
  simp only [Nat.add_assoc,Nat.reduceAdd,tHigh] at nextTHigh
  simp only [Nat.add_assoc,Nat.reduceAdd,rHigh] at nextRHigh
  have emitT := row_ng U L (i + 1) hU (by omega) hcU
  have emitR := row_ng (T U L) L (i + 1) hT (by omega) hcT
  have emitQ := row_ng (R U L) L (i + 1) hR (by omega) hcR
  change T U L (i + 1) = _ at emitT
  change R U L (i + 1) = _ at emitR
  change Q U L (i + 1) = _ at emitQ
  simp only [Nat.add_assoc,Nat.reduceAdd,nextUl] at emitT
  simp only [Nat.add_assoc,Nat.reduceAdd,nextTl,Nat.add_zero] at emitR
  simp only [Nat.add_assoc,Nat.reduceAdd,nextRl,Nat.add_zero] at emitQ
  have uLower := one_low_two_high_lower_bound (U (i + 1)) (T U L (i + 1))
    (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2)))
    eb fb nextUHigh emitT nextTHigh
  have phase := (same_lower_ancestor_phase_step A P V i hA room hGrowA hAP lower).2
  have pBounds : 9 ≤ P (i + 1) ∧ P (i + 1) ≤ 18 := by
    rcases phase with ⟨nextBase,bound,_match,total⟩ | ⟨_lower,total,_nextBack⟩ <;> omega
  have kBit := row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
  have emitU := row_grow P W i hP (by omega) hGrowP
  rw [hPU (i + 1) (by omega),pFour,pLow] at emitU
  simp only [Nat.add_zero] at emitU
  obtain ⟨nextFourteen,pNine,nextPBack⟩ := lower_four_output_fourteen
    (P (i + 1)) (carry P (W - (i + 1))) (U (i + 1))
    pBounds.1 pBounds.2 kBit emitU uLower
  have nextLower : LowerMismatch A V (i + 1) := by
    rcases phase with ⟨nextBase,_bound,_nextMatched,total⟩ | ⟨nextLower,_total,_nextBack⟩
    · omega
    · exact nextLower
  have nextPLow := row_low P (i + 1)
  simp only [Nat.add_assoc,Nat.reduceAdd,pLow,pNine] at nextPLow
  have nextPLowZero : carry P (i + 2) = 0 := by omega
  rw [nextFourteen] at emitT
  obtain ⟨nextT,nextR,nextQ,nextUh,nextTh,nextRh⟩ :=
    fourteen_one_low_profile (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2)))
      eb fb gb emitT nextTHigh emitR nextRHigh emitQ
  exact ⟨by omega,by omega,pNine,nextLower,nextPLowZero,nextPBack,
    nextFourteen,nextT,nextR,nextQ,nextUl,nextTl,nextRl,nextUh,nextTh,nextRh⟩

theorem same_zero_exit_fourteen_lower_finite_return
    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L))
    (hWV : W = V + 1) (hLW : L = W + 1) (inside : i < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ k, k < V + 1 → nextColumns A V k = P k)
    (hPU : ∀ k, k < W + 1 → nextColumns P W k = U k)
    (hA0 : A 0 = 9) (hHead : Q U L 0 ≠ 8)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (state : ZeroNineExit A P U V W L i)
    (uFourteen : U i = 14) (lower : LowerMismatch A V i) :
    i + 1 < V ∧ P (i + 1) = 9 ∧ LowerMismatch A V (i + 1) ∧
    U (i + 1) = 14 ∧ T U L (i + 1) = 9 ∧ R U L (i + 1) = 9 ∧
    Q U L (i + 1) = 9 ∧
    ∃ j base, i + 1 < j ∧ j + 1 < V ∧ base ≤ 8 ∧
      (base = 4 ∨ base = 7 ∨ base = 8) ∧
      Matched A V j base ∧ P j = base + 10 ∧ U j = base ∧
      carry P (W - j) = 1 ∧ carry P (j + 1) = 1 ∧ j + 3 < L ∧
      V - j < V - i ∧
      (∀ n, i + 1 ≤ n → n < j → LowerMismatch A V n ∧ P n = 9 ∧
        carry P (n + 1) = 0 ∧ carry P (W - n) = 1) ∧
      (∀ n, i + 1 < n → n < j → U n = 9) ∧
      (∀ n, i + 1 ≤ n → n < j →
        carry U n = 1 ∧ carry (T U L) n = 0 ∧ carry (R U L) n = 0 ∧
        T U L n = 9 ∧ R U L n = 9 ∧ Q U L n = 9 ∧
        carry U (L - (n + 1)) = 0 ∧ carry (T U L) (L - (n + 1)) = 1 ∧
        carry (R U L) (L - (n + 1)) = 1) ∧
      carry U j = 1 ∧ carry (T U L) j = 0 ∧ carry (R U L) j = 0 ∧
      carry U (j + 1) = 0 ∧
      carry U (L - j) = 0 ∧ carry (T U L) (L - j) = 1 ∧
      carry (R U L) (L - j) = 1 ∧
      ((base = 4 ∧ T U L j = 9 ∧ R U L j = 9 ∧ Q U L j = 9 ∧
        carry U (L - (j + 1)) = 0 ∧ carry (T U L) (L - (j + 1)) = 1 ∧
        carry (R U L) (L - (j + 1)) = 1) ∨
       (base = 7 ∧ T U L j = 15 + carry U (L - (j + 1)) ∧
        R U L j = 10 + 2 * carry U (L - (j + 1)) + carry (T U L) (L - (j + 1)) ∧
        Q U L j = 4 * carry U (L - (j + 1)) +
          2 * carry (T U L) (L - (j + 1)) + carry (R U L) (L - (j + 1))) ∨
       (base = 8 ∧ T U L j = 17 + carry U (L - (j + 1)) ∧
        R U L j = 14 + 2 * carry U (L - (j + 1)) + carry (T U L) (L - (j + 1)) ∧
        Q U L j = 8 + 4 * carry U (L - (j + 1)) +
          2 * carry (T U L) (L - (j + 1)) + carry (R U L) (L - (j + 1)))) := by
  obtain ⟨nextInside,_nextL,pNine,nextLower,pLow,_pBack,
    seedU,seedT,seedR,seedQ,seedUl,seedTl,seedRl,seedUh,seedTh,seedRh⟩ :=
    same_zero_exit_fourteen_lower_successor A P U V W L i
      hA hP hU hT hR hWV hLW inside hGrowA hGrowP hAP hPU hA0
      hcU hcT hcR state uFourteen lower
  obtain ⟨j,base,after,inner,bound,matched,pBase,uBase,backAt,lowAfter,
    word,run,runU⟩ :=
    same_lower_nine_has_finite_matched_exit A P U V W L (i + 1)
      hA hP hU hT hR hWV hLW nextInside hA0 hGrowA hGrowP hAP hPU
      hcU hcT hcR hHead pNine (by simpa only [Nat.add_assoc] using pLow) nextLower
  have profile : ∀ n, i + 1 ≤ n → n < j →
      carry U n = 1 ∧ carry (T U L) n = 0 ∧ carry (R U L) n = 0 ∧
      T U L n = 9 ∧ R U L n = 9 ∧ Q U L n = 9 ∧
      carry U (L - (n + 1)) = 0 ∧ carry (T U L) (L - (n + 1)) = 1 ∧
      carry (R U L) (L - (n + 1)) = 1 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro start finish
      by_cases initial : n = i + 1
      · subst n
        refine ⟨seedUl,seedTl,seedRl,seedT,seedR,seedQ,?_,?_,?_⟩
        · simpa only [Nat.add_assoc] using seedUh
        · simpa only [Nat.add_assoc] using seedTh
        · simpa only [Nat.add_assoc] using seedRh
      · have before : n - 1 < n := by omega
        obtain ⟨prevUl,prevTl,prevRl,prevT,prevR,_prevQ,prevUh,prevTh,prevRh⟩ :=
          ih (n - 1) before (by omega) (by omega)
        have predecessorU : U (n - 1) = 14 ∨ U (n - 1) = 9 := by
          by_cases atSeed : n - 1 = i + 1
          · exact Or.inl (by simpa only [atSeed] using seedU)
          · exact Or.inr (runU (n - 1) (by omega) (by omega))
        have successorIndex : n - 1 + 1 = n := by omega
        obtain ⟨currentUl,currentTl,currentRl⟩ :=
          fourteen_or_nine_next_lows U L (n - 1) predecessorU prevT prevR
            prevUl prevTl prevRl
        rw [successorIndex] at currentUl currentTl currentRl prevUh prevTh prevRh
        have currentU := runU n (by omega) finish
        have eb := row_bit U L (L - (n + 1)) hU (Nat.sub_le _ _)
        have fb := row_bit (T U L) L (L - (n + 1)) hT (Nat.sub_le _ _)
        have gb := row_bit (R U L) L (L - (n + 1)) hR (Nat.sub_le _ _)
        have ue := row_high U L n hU (by omega)
        have te := row_high (T U L) L n hT (by omega)
        have re := row_high (R U L) L n hR (by omega)
        rw [prevUh,currentU] at ue
        rw [prevTh] at te
        rw [prevRh] at re
        have et := row_ng U L n hU (by omega) hcU
        have er := row_ng (T U L) L n hT (by omega) hcT
        have eq := row_ng (R U L) L n hR (by omega) hcR
        change T U L n = _ at et
        change R U L n = _ at er
        change Q U L n = _ at eq
        rw [currentU,currentUl] at et
        simp only [currentTl,Nat.add_zero] at er
        simp only [currentRl,Nat.add_zero] at eq
        obtain ⟨tn,rn,qn,uh,th,rh⟩ := nine_one_low_profile
          (T U L n) (R U L n) (Q U L n)
          (carry U (L - (n + 1))) (carry (T U L) (L - (n + 1)))
          (carry (R U L) (L - (n + 1))) eb fb gb ue et te er re eq
        exact ⟨currentUl,currentTl,currentRl,tn,rn,qn,uh,th,rh⟩
  obtain ⟨prevUl,prevTl,prevRl,prevT,prevR,_prevQ,prevUh,prevTh,prevRh⟩ :=
    profile (j - 1) (by omega) (by omega)
  have predecessorU : U (j - 1) = 14 ∨ U (j - 1) = 9 := by
    by_cases atSeed : j - 1 = i + 1
    · exact Or.inl (by simpa only [atSeed] using seedU)
    · exact Or.inr (runU (j - 1) (by omega) (by omega))
  have successorIndex : j - 1 + 1 = j := by omega
  obtain ⟨currentUl,currentTl,currentRl⟩ :=
    fourteen_or_nine_next_lows U L (j - 1) predecessorU prevT prevR
      prevUl prevTl prevRl
  rw [successorIndex] at currentUl currentTl currentRl prevUh prevTh prevRh
  have afterU := row_low U j
  rw [uBase,currentUl] at afterU
  have nextUl : carry U (j + 1) = 0 := by omega
  have eb := row_bit U L (L - (j + 1)) hU (Nat.sub_le _ _)
  have fb := row_bit (T U L) L (L - (j + 1)) hT (Nat.sub_le _ _)
  have gb := row_bit (R U L) L (L - (j + 1)) hR (Nat.sub_le _ _)
  have te := row_high (T U L) L j hT (by omega)
  have re := row_high (R U L) L j hR (by omega)
  rw [prevTh] at te
  rw [prevRh] at re
  have et := row_ng U L j hU (by omega) hcU
  have er := row_ng (T U L) L j hT (by omega) hcT
  have eq := row_ng (R U L) L j hR (by omega) hcR
  change T U L j = _ at et
  change R U L j = _ at er
  change Q U L j = _ at eq
  rw [uBase,currentUl] at et
  have firstSmall : base + 1 < 10 := by omega
  have secondSmall : base + carry U (L - (j + 1)) < 10 := by omega
  rw [Nat.mod_eq_of_lt firstSmall,Nat.mod_eq_of_lt secondSmall] at et
  have tValue : T U L j = 2 * base + 1 + carry U (L - (j + 1)) := by omega
  simp only [currentTl,Nat.add_zero] at er
  simp only [currentRl,Nat.add_zero] at eq
  have selected := long_exit_scalar base (carry U (L - (j + 1)))
    (carry (T U L) (L - (j + 1))) (carry (R U L) (L - (j + 1)))
    (T U L j) (R U L j) (Q U L j) bound eb fb gb tValue te er re eq
  have noSix : base ≠ 6 := by
    intro six
    rcases selected with four | sixCase | seven | eight
    · have different := four.1
      omega
    · obtain ⟨_six,uh,th,rh,tFourteen,_rNine,_qNine⟩ := sixCase
      exact same_matched_lower_high_triple_impossible A P U V W L j base
        hA hP hU hT hR hWV hLW inner hGrowA hGrowP hAP hPU hcU hcT
        (by omega) matched pBase lowAfter (by omega) (by omega) uh th rh
    · have different := seven.1
      omega
    · have different := eight.1
      omega
  have cases : base = 4 ∨ base = 7 ∨ base = 8 := by
    rcases selected with four | six | seven | eight
    · exact Or.inl four.1
    · exact False.elim (noSix six.1)
    · exact Or.inr (Or.inl seven.1)
    · exact Or.inr (Or.inr eight.1)
  refine ⟨nextInside,pNine,nextLower,seedU,seedT,seedR,seedQ,
    j,base,after,inner,bound,cases,matched,pBase,uBase,backAt,lowAfter,word,
    by omega,run,runU,profile,currentUl,currentTl,currentRl,nextUl,
    prevUh,prevTh,prevRh,?_⟩
  rcases selected with four | six | seven | eight
  · obtain ⟨b,e,f,g,t,r,q⟩ := four
    exact Or.inl ⟨b,t,r,q,e,f,g⟩
  · exact False.elim (noSix six.1)
  · exact Or.inr (Or.inl seven)
  · exact Or.inr (Or.inr eight)

theorem same_u26_nine_one_fourteen_lower_zero_exit_lower_finite_return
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
    (((((((((((((((((((((((((((((((P 25 = 2 ∧ 31 ≤ V ∧ 33 ≤ L ∧ P 28 = 9 ∧ P 29 = 4 ∧ Matched A V 29 0 ∧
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
        (41 < j → base = 4 → j + 2 < V ∧ j + 4 < L))) ∧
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
        (41 < j → base = 4 → j + 2 < V ∧ j + 4 < L) ∧
        (41 < j → base = 7 → 2 ≤ Q U L j ∧ Q U L j ≤ 6) ∧
        (41 < j → base = 8 → 10 ≤ Q U L j ∧ Q U L j ≤ 15))) ∧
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
        (41 < j → base = 4 → j + 2 < V ∧ j + 4 < L) ∧
        (41 < j → base = 7 → 2 ≤ Q U L j ∧ Q U L j ≤ 6) ∧
        (41 < j → base = 8 → 10 ≤ Q U L j ∧ Q U L j ≤ 15) ∧
        (41 < j → base = 4 → U (j + 1) = 4 →
    (T U L (j + 1) = 9 ∧ R U L (j + 1) = 9 ∧ Q U L (j + 1) = 9 ∧
    carry U (L - (j + 2)) = 1 ∧ carry (T U L) (L - (j + 2)) = 1 ∧
    carry (R U L) (L - (j + 2)) = 1 ∧
    carry U (j + 2) = 0 ∧ carry (T U L) (j + 2) = 0 ∧
    carry (R U L) (j + 2) = 0 ∧
    ((U (j + 2) = 9 ∧ P (j + 2) = 9 ∧ Matched A V (j + 2) 4 ∧
        carry P (W - (j + 2)) = 0 ∧ carry P (j + 3) = 1 ∧ j + 3 < V) ∨
     (U (j + 2) = 14 ∧ P (j + 2) = 4 ∧ LowerMismatch A V (j + 2) ∧
        carry P (W - (j + 2)) = 0 ∧ carry P (j + 3) = 0) ∨
     (U (j + 2) = 17 ∧ P (j + 2) = 7 ∧ Matched A V (j + 2) 2 ∧
        carry P (W - (j + 2)) = 0 ∧ carry P (j + 3) = 0 ∧ j + 3 < V) ∨
     (U (j + 2) = 18 ∧ P (j + 2) = 8 ∧ Matched A V (j + 2) 3 ∧
        carry P (W - (j + 2)) = 0 ∧ carry P (j + 3) = 0 ∧ j + 3 < V)) ∧
    ((U (j + 2) = 9 ∨ U (j + 2) = 14) →
      T U L (j + 2) = 9 ∧ R U L (j + 2) = 9 ∧ Q U L (j + 2) = 9 ∧
      carry U (L - (j + 3)) = 1 ∧ carry (T U L) (L - (j + 3)) = 1 ∧
      carry (R U L) (L - (j + 3)) = 1))))) ∧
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
        (41 < j → base = 4 → j + 2 < V ∧ j + 4 < L) ∧
        (41 < j → base = 7 → 2 ≤ Q U L j ∧ Q U L j ≤ 6) ∧
        (41 < j → base = 8 → 10 ≤ Q U L j ∧ Q U L j ≤ 15) ∧
        (41 < j → base = 4 → U (j + 1) = 4 →
    (T U L (j + 1) = 9 ∧ R U L (j + 1) = 9 ∧ Q U L (j + 1) = 9 ∧
    carry U (L - (j + 2)) = 1 ∧ carry (T U L) (L - (j + 2)) = 1 ∧
    carry (R U L) (L - (j + 2)) = 1 ∧
    carry U (j + 2) = 0 ∧ carry (T U L) (j + 2) = 0 ∧
    carry (R U L) (j + 2) = 0 ∧
    ((U (j + 2) = 9 ∧ P (j + 2) = 9 ∧ Matched A V (j + 2) 4 ∧
        carry P (W - (j + 2)) = 0 ∧ carry P (j + 3) = 1 ∧ j + 3 < V) ∨
     (U (j + 2) = 14 ∧ P (j + 2) = 4 ∧ LowerMismatch A V (j + 2) ∧
        carry P (W - (j + 2)) = 0 ∧ carry P (j + 3) = 0) ∨
     (U (j + 2) = 17 ∧ P (j + 2) = 7 ∧ Matched A V (j + 2) 2 ∧
        carry P (W - (j + 2)) = 0 ∧ carry P (j + 3) = 0 ∧ j + 3 < V) ∨
     (U (j + 2) = 18 ∧ P (j + 2) = 8 ∧ Matched A V (j + 2) 3 ∧
        carry P (W - (j + 2)) = 0 ∧ carry P (j + 3) = 0 ∧ j + 3 < V)) ∧
    ((U (j + 2) = 9 ∨ U (j + 2) = 14) →
      T U L (j + 2) = 9 ∧ R U L (j + 2) = 9 ∧ Q U L (j + 2) = 9 ∧
      carry U (L - (j + 3)) = 1 ∧ carry (T U L) (L - (j + 3)) = 1 ∧
      carry (R U L) (L - (j + 3)) = 1))) ∧
        (41 < j → base = 4 → U (j + 1) = 4 → U (j + 2) = 9 →
        ∃ k, j + 2 < k ∧ k < V ∧
          (∀ n, j + 2 ≤ n → n < k → ZeroNinePhase A P U V W L n) ∧
          ZeroNineExit A P U V W L k))) ∧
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
        (41 < j → base = 4 → j + 2 < V ∧ j + 4 < L) ∧
        (41 < j → base = 7 → 2 ≤ Q U L j ∧ Q U L j ≤ 6) ∧
        (41 < j → base = 8 → 10 ≤ Q U L j ∧ Q U L j ≤ 15) ∧
        (41 < j → base = 4 → U (j + 1) = 4 →
    (T U L (j + 1) = 9 ∧ R U L (j + 1) = 9 ∧ Q U L (j + 1) = 9 ∧
    carry U (L - (j + 2)) = 1 ∧ carry (T U L) (L - (j + 2)) = 1 ∧
    carry (R U L) (L - (j + 2)) = 1 ∧
    carry U (j + 2) = 0 ∧ carry (T U L) (j + 2) = 0 ∧
    carry (R U L) (j + 2) = 0 ∧
    ((U (j + 2) = 9 ∧ P (j + 2) = 9 ∧ Matched A V (j + 2) 4 ∧
        carry P (W - (j + 2)) = 0 ∧ carry P (j + 3) = 1 ∧ j + 3 < V) ∨
     (U (j + 2) = 14 ∧ P (j + 2) = 4 ∧ LowerMismatch A V (j + 2) ∧
        carry P (W - (j + 2)) = 0 ∧ carry P (j + 3) = 0) ∨
     (U (j + 2) = 17 ∧ P (j + 2) = 7 ∧ Matched A V (j + 2) 2 ∧
        carry P (W - (j + 2)) = 0 ∧ carry P (j + 3) = 0 ∧ j + 3 < V) ∨
     (U (j + 2) = 18 ∧ P (j + 2) = 8 ∧ Matched A V (j + 2) 3 ∧
        carry P (W - (j + 2)) = 0 ∧ carry P (j + 3) = 0 ∧ j + 3 < V)) ∧
    ((U (j + 2) = 9 ∨ U (j + 2) = 14) →
      T U L (j + 2) = 9 ∧ R U L (j + 2) = 9 ∧ Q U L (j + 2) = 9 ∧
      carry U (L - (j + 3)) = 1 ∧ carry (T U L) (L - (j + 3)) = 1 ∧
      carry (R U L) (L - (j + 3)) = 1))) ∧
        (41 < j → base = 4 → U (j + 1) = 4 → U (j + 2) = 9 →
        ∃ k, j + 2 < k ∧ k < V ∧
          (∀ n, j + 2 ≤ n → n < k → ZeroNinePhase A P U V W L n) ∧
          ZeroNineExit A P U V W L k) ∧
        (41 < j → base = 4 → U (j + 1) = 4 → U (j + 2) = 9 →
        ∃ k, j + 2 < k ∧ k < V ∧
          (∀ n, j + 2 ≤ n → n < k → ZeroNinePhase A P U V W L n) ∧
          ZeroNineExit A P U V W L k ∧
          (U k = 14 → Matched A V k 0 →
            k + 2 < V ∧ k + 4 < L ∧
    P (k + 1) = 9 ∧ Matched A V (k + 1) 9 ∧
    carry P (k + 2) = 0 ∧ carry P (W - (k + 1)) = 1 ∧
    U (k + 1) = 14 ∧ T U L (k + 1) = 9 ∧
    R U L (k + 1) = 9 ∧ Q U L (k + 1) = 9 ∧
    carry U (k + 1) = 1 ∧ carry (T U L) (k + 1) = 0 ∧
    carry (R U L) (k + 1) = 0 ∧
    carry U (L - (k + 2)) = 0 ∧
    carry (T U L) (L - (k + 2)) = 1 ∧
    carry (R U L) (L - (k + 2)) = 1)))) ∧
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
        (41 < j → base = 4 → j + 2 < V ∧ j + 4 < L) ∧
        (41 < j → base = 7 → 2 ≤ Q U L j ∧ Q U L j ≤ 6) ∧
        (41 < j → base = 8 → 10 ≤ Q U L j ∧ Q U L j ≤ 15) ∧
        (41 < j → base = 4 → U (j + 1) = 4 →
    (T U L (j + 1) = 9 ∧ R U L (j + 1) = 9 ∧ Q U L (j + 1) = 9 ∧
    carry U (L - (j + 2)) = 1 ∧ carry (T U L) (L - (j + 2)) = 1 ∧
    carry (R U L) (L - (j + 2)) = 1 ∧
    carry U (j + 2) = 0 ∧ carry (T U L) (j + 2) = 0 ∧
    carry (R U L) (j + 2) = 0 ∧
    ((U (j + 2) = 9 ∧ P (j + 2) = 9 ∧ Matched A V (j + 2) 4 ∧
        carry P (W - (j + 2)) = 0 ∧ carry P (j + 3) = 1 ∧ j + 3 < V) ∨
     (U (j + 2) = 14 ∧ P (j + 2) = 4 ∧ LowerMismatch A V (j + 2) ∧
        carry P (W - (j + 2)) = 0 ∧ carry P (j + 3) = 0) ∨
     (U (j + 2) = 17 ∧ P (j + 2) = 7 ∧ Matched A V (j + 2) 2 ∧
        carry P (W - (j + 2)) = 0 ∧ carry P (j + 3) = 0 ∧ j + 3 < V) ∨
     (U (j + 2) = 18 ∧ P (j + 2) = 8 ∧ Matched A V (j + 2) 3 ∧
        carry P (W - (j + 2)) = 0 ∧ carry P (j + 3) = 0 ∧ j + 3 < V)) ∧
    ((U (j + 2) = 9 ∨ U (j + 2) = 14) →
      T U L (j + 2) = 9 ∧ R U L (j + 2) = 9 ∧ Q U L (j + 2) = 9 ∧
      carry U (L - (j + 3)) = 1 ∧ carry (T U L) (L - (j + 3)) = 1 ∧
      carry (R U L) (L - (j + 3)) = 1))) ∧
        (41 < j → base = 4 → U (j + 1) = 4 → U (j + 2) = 9 →
        ∃ k, j + 2 < k ∧ k < V ∧
          (∀ n, j + 2 ≤ n → n < k → ZeroNinePhase A P U V W L n) ∧
          ZeroNineExit A P U V W L k) ∧
        (41 < j → base = 4 → U (j + 1) = 4 → U (j + 2) = 9 →
        ∃ k, j + 2 < k ∧ k < V ∧
          (∀ n, j + 2 ≤ n → n < k → ZeroNinePhase A P U V W L n) ∧
          ZeroNineExit A P U V W L k ∧
          (U k = 14 → Matched A V k 0 →
            k + 2 < V ∧ k + 4 < L ∧
    P (k + 1) = 9 ∧ Matched A V (k + 1) 9 ∧
    carry P (k + 2) = 0 ∧ carry P (W - (k + 1)) = 1 ∧
    U (k + 1) = 14 ∧ T U L (k + 1) = 9 ∧
    R U L (k + 1) = 9 ∧ Q U L (k + 1) = 9 ∧
    carry U (k + 1) = 1 ∧ carry (T U L) (k + 1) = 0 ∧
    carry (R U L) (k + 1) = 0 ∧
    carry U (L - (k + 2)) = 0 ∧
    carry (T U L) (L - (k + 2)) = 1 ∧
    carry (R U L) (L - (k + 2)) = 1)) ∧
        (41 < j → base = 4 → U (j + 1) = 4 → U (j + 2) = 9 →
        ∃ k, j + 2 < k ∧ k < V ∧
          (∀ n, j + 2 ≤ n → n < k → ZeroNinePhase A P U V W L n) ∧
          ZeroNineExit A P U V W L k ∧
          (U k = 14 → Matched A V k 0 → k + 2 < V ∧ k + 4 < L ∧
    P (k + 1) = 9 ∧ Matched A V (k + 1) 9 ∧
    carry P (k + 2) = 0 ∧ carry P (W - (k + 1)) = 1 ∧
    U (k + 1) = 14 ∧ T U L (k + 1) = 9 ∧
    R U L (k + 1) = 9 ∧ Q U L (k + 1) = 9 ∧
    carry U (k + 1) = 1 ∧ carry (T U L) (k + 1) = 0 ∧
    carry (R U L) (k + 1) = 0 ∧
    carry U (L - (k + 2)) = 0 ∧
    carry (T U L) (L - (k + 2)) = 1 ∧
    carry (R U L) (L - (k + 2)) = 1) ∧
          (U k = 14 → LowerMismatch A V k → k + 1 < V ∧ P (k + 1) = 9 ∧ LowerMismatch A V (k + 1) ∧
    U (k + 1) = 14 ∧ T U L (k + 1) = 9 ∧ R U L (k + 1) = 9 ∧
    Q U L (k + 1) = 9 ∧
    ∃ r nextBase, k + 1 < r ∧ r + 1 < V ∧ nextBase ≤ 8 ∧
      (nextBase = 4 ∨ nextBase = 7 ∨ nextBase = 8) ∧
      Matched A V r nextBase ∧ P r = nextBase + 10 ∧ U r = nextBase ∧
      carry P (W - r) = 1 ∧ carry P (r + 1) = 1 ∧ r + 3 < L ∧
      V - r < V - k ∧
      (∀ n, k + 1 ≤ n → n < r → LowerMismatch A V n ∧ P n = 9 ∧
        carry P (n + 1) = 0 ∧ carry P (W - n) = 1) ∧
      (∀ n, k + 1 < n → n < r → U n = 9) ∧
      (∀ n, k + 1 ≤ n → n < r →
        carry U n = 1 ∧ carry (T U L) n = 0 ∧ carry (R U L) n = 0 ∧
        T U L n = 9 ∧ R U L n = 9 ∧ Q U L n = 9 ∧
        carry U (L - (n + 1)) = 0 ∧ carry (T U L) (L - (n + 1)) = 1 ∧
        carry (R U L) (L - (n + 1)) = 1) ∧
      carry U r = 1 ∧ carry (T U L) r = 0 ∧ carry (R U L) r = 0 ∧
      carry U (r + 1) = 0 ∧
      carry U (L - r) = 0 ∧ carry (T U L) (L - r) = 1 ∧
      carry (R U L) (L - r) = 1 ∧
      ((nextBase = 4 ∧ T U L r = 9 ∧ R U L r = 9 ∧ Q U L r = 9 ∧
        carry U (L - (r + 1)) = 0 ∧ carry (T U L) (L - (r + 1)) = 1 ∧
        carry (R U L) (L - (r + 1)) = 1) ∨
       (nextBase = 7 ∧ T U L r = 15 + carry U (L - (r + 1)) ∧
        R U L r = 10 + 2 * carry U (L - (r + 1)) + carry (T U L) (L - (r + 1)) ∧
        Q U L r = 4 * carry U (L - (r + 1)) +
          2 * carry (T U L) (L - (r + 1)) + carry (R U L) (L - (r + 1))) ∨
       (nextBase = 8 ∧ T U L r = 17 + carry U (L - (r + 1)) ∧
        R U L r = 14 + 2 * carry U (L - (r + 1)) + carry (T U L) (L - (r + 1)) ∧
        Q U L r = 8 + 4 * carry U (L - (r + 1)) +
          2 * carry (T U L) (L - (r + 1)) + carry (R U L) (L - (r + 1))))))) := by
  have previous := P196.Research.LowerZeroExitMatchedFourteen.same_u26_nine_one_fourteen_lower_zero_exit_matched_fourteen A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne hFourteen
  refine ⟨previous,?_⟩
  intro headNotEight pTen qEleven uSixteen qTen zeroAt34 lower36 lower37
  obtain ⟨j,base,after,inner,bound,matchAt,pBase,uBase,backAt,lowAfter,word,run,runU,
    carries,zeroCase,longResult,shortCases,sixShort,remainingBases,sevenQ,eightPorts,
    fourPorts,fourRoom,sevenSupport,eightSupport,fourReturn,phaseExit,matchedExit⟩ :=
    previous.2 headNotEight pTen qEleven uSixteen qTen zeroAt34 lower36 lower37
  refine ⟨j,base,after,inner,bound,matchAt,pBase,uBase,backAt,lowAfter,word,run,runU,
    carries,zeroCase,longResult,shortCases,sixShort,remainingBases,sevenQ,eightPorts,
    fourPorts,fourRoom,sevenSupport,eightSupport,fourReturn,phaseExit,matchedExit,?_⟩
  intro long four uFour uNine
  obtain ⟨k,afterK,insideK,runK,stateK,matchedAtK⟩ := matchedExit long four uFour uNine
  refine ⟨k,afterK,insideK,runK,stateK,matchedAtK,?_⟩
  intro uFourteen lowerAtK
  exact same_zero_exit_fourteen_lower_finite_return A P U V W L k
    hA hP hU hT hR hWV hLW insideK hGrowA hGrowP hAP hPU hA0 headNotEight
    hcU hcT hcR stateK uFourteen lowerAtK

#print axioms same_zero_exit_fourteen_lower_successor
#print axioms same_zero_exit_fourteen_lower_finite_return
#print axioms same_u26_nine_one_fourteen_lower_zero_exit_lower_finite_return
end P196.Research.LowerZeroExitLowerFiniteReturn
