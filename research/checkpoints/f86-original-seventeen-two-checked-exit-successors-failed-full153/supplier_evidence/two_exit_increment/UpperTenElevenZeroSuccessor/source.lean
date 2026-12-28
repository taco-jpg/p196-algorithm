import UpperTenElevenZeroOneRefinement
namespace P196.Research.UpperTenElevenZeroSuccessor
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

private theorem row_bit (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i ≤ N) : carry X i ≤ 1 :=
  carry_bounded X N hX.2.2.1 i hi


private theorem row_high (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) :
    carry X (N - i) = (X i + carry X (N - (i + 1))) / 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using (folded_carry_transition X N i hi hX.2.2.2.1).2


private theorem row_low (X : Nat → Nat) (i : Nat) :
    carry X (i + 1) = (X i + carry X i) / 10 := rfl


private theorem row_ng (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) (hc : carry X N = 0) :
    nextColumns X N i = (X i + carry X i) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using folded_emission_no_overflow X N i hi hX.2.2.2.1 hc


private theorem row_grow (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i + 1 < N) (hc : carry X N = 1) :
    nextColumns X N (i + 1) = (X (i + 1) + carry X (i + 1)) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hi0 : i < N := by omega
  have hind : N - 1 - i = N - (i + 1) := by omega
  have hd : extended X N (N - (i + 1)) =
      (X i + carry X (N - (i + 1))) % 10 := by
    simpa only [hind] using folded_delay_update X N i hi0 hX.2.2.2.1
  have h := folded_emission_overflow X N (i + 1) hi hc
  rw [hd] at h
  exact h


private theorem offset_value (p offset base : Nat) (sum : p = offset + base) :
    base = p - offset := by omega


private theorem matched_next_from_numeric_value (A P : Nat → Nat) (V i base value : Nat)
    (hA : Admissible V A) (room : i + 1 < V) (grow : carry A V = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hBase : base ≤ 9) (matched : Matched A V i base)
    (hp : P (i + 1) = value) (notLower : value + 1 ≠ base) (notUpper : value ≠ base + 10) :
    Matched A V (i + 1) (value - base) := by
  have phase := (same_matched_ancestor_phase_step A P V i base hA room grow hAP hBase matched).2
  rcases phase with ⟨next,_bound,nextMatched,sum⟩ | ⟨_lower,sum⟩ | ⟨_upper,sum⟩
  · have val := offset_value value base next (hp.symm.trans sum)
    simpa only [val] using nextMatched
  · exact False.elim (notLower (by simpa only [hp] using sum))
  · exact False.elim (notUpper (hp.symm.trans sum))


private theorem matched_next_lower (A P : Nat → Nat) (V i base : Nat)
    (hA : Admissible V A) (room : i + 1 < V) (grow : carry A V = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hBase : base ≤ 9) (matched : Matched A V i base) :
    base ≤ P (i + 1) + 1 := by
  have phase := (same_matched_ancestor_phase_step A P V i base hA room grow hAP hBase matched).2
  rcases phase with ⟨next,_bound,_matched,sum⟩ | ⟨_lower,sum⟩ | ⟨_upper,sum⟩ <;> omega

private theorem low_zero_after_small (x k : Nat) (bound : x ≤ 5) (bit : k ≤ 1) :
    (x + k) / 10 = 0 := by omega

private theorem zero_nine_small_successor (p u t a : Nat)
    (lower : 6 ≤ p) (upper : p ≤ 9) (aBit : a ≤ 1) (tSmall : t ≤ 9)
    (emitU : u = (p + 1) % 10 + 9)
    (emitT : t = u % 10 + (u + a) % 10) :
    p = 9 ∧ u = 9 ∧ t = 9 ∧ a = 1 := by
  by_cases pNine : p = 9
  · have uNine : u = 9 := by simpa only [pNine,Nat.reduceAdd,Nat.reduceMod] using emitU
    have aCases : a = 0 ∨ a = 1 := by omega
    rcases aCases with aZero | aOne
    · have tEighteen : t = 18 := by
        simpa only [uNine,aZero,Nat.add_zero,Nat.reduceMod,Nat.reduceAdd] using emitT
      omega
    · have tNine : t = 9 := by
        simpa only [uNine,aOne,Nat.reduceAdd,Nat.reduceMod] using emitT
      exact ⟨pNine,uNine,tNine,aOne⟩
  · have pSmall : p + 1 < 10 := by omega
    rw [Nat.mod_eq_of_lt pSmall] at emitU
    have uHigh : 10 ≤ u := by omega
    have uLow : u - 10 < 10 := by omega
    have uaHigh : 10 ≤ u + a := by omega
    have uaLow : u + a - 10 < 10 := by omega
    rw [Nat.mod_eq_sub_mod uHigh,Nat.mod_eq_of_lt uLow,
      Nat.mod_eq_sub_mod uaHigh,Nat.mod_eq_of_lt uaLow] at emitT
    omega

private theorem eighteen_low_zero_emission (q c : Nat) (bit : c ≤ 1)
    (emit : q = 18 % 10 + (18 + c) % 10) : q = 16 ∨ q = 17 := by
  have cases : c = 0 ∨ c = 1 := by omega
  rcases cases with zero | one
  · exact Or.inl (by simpa only [zero,Nat.add_zero,Nat.reduceMod,Nat.reduceAdd] using emit)
  · exact Or.inr (by simpa only [one,Nat.reduceAdd,Nat.reduceMod] using emit)

theorem same_zero_matched_nine_successor
    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U) (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hWV : W = V + 1) (hLW : L = W + 1)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hA0 : A 0 ≤ 9) (room : i + 1 < V)
    (matched : Matched A V i 7 ∨ Matched A V i 9)
    (pNine : P i = 9) (pLow : carry P (i + 1) = 1)
    (pBack : carry P (W - (i + 1)) = 0)
    (uZero : U i = 0) (tTwo : T U L i = 2) (rFive : R U L i = 5)
    (tBack : carry (T U L) (L - (i + 1)) = 0)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0) :
    i + 2 < V ∧ P (i + 1) = 9 ∧ U (i + 1) = 9 ∧
    T U L (i + 1) = 9 ∧ R U L (i + 1) = 18 ∧
    (Q U L (i + 1) = 16 ∨ Q U L (i + 1) = 17) ∧
    carry U (i + 1) = 0 ∧ carry (T U L) (i + 1) = 0 ∧ carry (R U L) (i + 1) = 0 ∧
    carry P (i + 2) = 1 ∧ carry P (W - (i + 2)) = 0 ∧
    carry U (L - (i + 2)) = 1 ∧ carry (T U L) (L - (i + 2)) = 0 ∧
    carry (R U L) (L - (i + 1)) = 1 ∧
    (Matched A V (i + 1) 2 ∨ Matched A V (i + 1) 0) := by
  have pRoom : i + 1 < W := by omega
  have uRoom : i + 1 < L := by omega
  have pLower : 6 ≤ P (i + 1) := by
    rcases matched with seven | nine
    · have bound := matched_next_lower A P V i 7 hA room hGrowA hAP (by decide) seven
      omega
    · have bound := matched_next_lower A P V i 9 hA room hGrowA hAP (by decide) nine
      omega
  have pAfterBit := row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)
  have pHigh := row_high P W (i + 1) hP pRoom
  simp only [Nat.add_assoc,Nat.reduceAdd,pBack] at pHigh
  have pUpper : P (i + 1) ≤ 9 := by omega
  have lowU : carry U (i + 1) = 0 := by
    rw [row_low U i]
    exact low_zero_after_small (U i) (carry U i) (by omega)
      (row_bit U L i hU (by omega))
  have lowT : carry (T U L) (i + 1) = 0 := by
    rw [row_low (T U L) i]
    exact low_zero_after_small (T U L i) (carry (T U L) i) (by omega)
      (row_bit (T U L) L i hT (by omega))
  have lowR : carry (R U L) (i + 1) = 0 := by
    rw [row_low (R U L) i]
    exact low_zero_after_small (R U L i) (carry (R U L) i) (by omega)
      (row_bit (R U L) L i hR (by omega))
  have aBit := row_bit U L (L - (i + 2)) hU (Nat.sub_le _ _)
  have bBit := row_bit (T U L) L (L - (i + 2)) hT (Nat.sub_le _ _)
  have cBit := row_bit (R U L) L (L - (i + 2)) hR (Nat.sub_le _ _)
  have tHigh := row_high (T U L) L (i + 1) hT uRoom
  simp only [Nat.add_assoc,Nat.reduceAdd,tBack] at tHigh
  have tSmall : T U L (i + 1) ≤ 9 := by omega
  have emitU : U (i + 1) = (P (i + 1) + 1) % 10 + 9 := by
    have he := row_grow P W i hP pRoom hGrowP
    simpa only [hPU (i + 1) (by omega),pNine,pLow,pBack,Nat.add_zero,Nat.reduceMod] using he
  have emitT : T U L (i + 1) = U (i + 1) % 10 +
      (U (i + 1) + carry U (L - (i + 2))) % 10 := by
    have he := row_ng U L (i + 1) hU uRoom hcU
    change T U L (i + 1) = _ at he
    simpa only [Nat.add_assoc,Nat.reduceAdd,lowU,Nat.add_zero] using he
  obtain ⟨pNext,uNext,tNext,aOne⟩ := zero_nine_small_successor
    (P (i + 1)) (U (i + 1)) (T U L (i + 1)) (carry U (L - (i + 2)))
    pLower pUpper aBit tSmall emitU emitT
  have bZero : carry (T U L) (L - (i + 2)) = 0 := by rw [tNext] at tHigh; omega
  have rNext : R U L (i + 1) = 18 := by
    have he := row_ng (T U L) L (i + 1) hT uRoom hcT
    change R U L (i + 1) = _ at he
    simpa only [Nat.add_assoc,Nat.reduceAdd,tNext,lowT,bZero,Nat.add_zero,Nat.reduceMod] using he
  have emitQ : Q U L (i + 1) = 18 % 10 +
      (18 + carry (R U L) (L - (i + 2))) % 10 := by
    have he := row_ng (R U L) L (i + 1) hR uRoom hcR
    change Q U L (i + 1) = _ at he
    simpa only [Nat.add_assoc,Nat.reduceAdd,rNext,lowR,Nat.add_zero] using he
  have qNext := eighteen_low_zero_emission (Q U L (i + 1))
    (carry (R U L) (L - (i + 2))) cBit emitQ
  have pLowAfter : carry P (i + 2) = 1 := by
    have he := row_low P (i + 1)
    simpa only [Nat.add_assoc,Nat.reduceAdd,pNext,pLow,Nat.reduceDiv] using he
  have pBackAfter : carry P (W - (i + 2)) = 0 := by rw [pNext] at pHigh; omega
  have rBack : carry (R U L) (L - (i + 1)) = 1 := by
    have he := row_high (R U L) L (i + 1) hR uRoom
    simp only [Nat.add_assoc,Nat.reduceAdd,rNext] at he
    omega
  have nextMatched : (i + 2 < V ∧ Matched A V (i + 1) 2) ∨
      (i + 2 < V ∧ Matched A V (i + 1) 0) := by
    rcases matched with seven | nine
    · have matchTwo : Matched A V (i + 1) 2 := by
        simpa only [Nat.reduceSub] using matched_next_from_numeric_value A P V i 7 9
          hA room hGrowA hAP (by decide) seven pNext (by decide) (by decide)
      have nextRoom := matched_terminal_room A V (i + 1) 2 room hA0 hGrowA matchTwo
      exact Or.inl ⟨by simpa only [Nat.add_assoc,Nat.reduceAdd] using nextRoom,matchTwo⟩
    · have matchZero : Matched A V (i + 1) 0 := by
        simpa only [Nat.reduceSub] using matched_next_from_numeric_value A P V i 9 9
          hA room hGrowA hAP (by decide) nine pNext (by decide) (by decide)
      have nextRoom := matched_terminal_room A V (i + 1) 0 room hA0 hGrowA matchZero
      exact Or.inr ⟨by simpa only [Nat.add_assoc,Nat.reduceAdd] using nextRoom,matchZero⟩
  rcases nextMatched with two | zero
  · exact ⟨two.1,pNext,uNext,tNext,rNext,qNext,lowU,lowT,lowR,pLowAfter,pBackAfter,aOne,bZero,rBack,Or.inl two.2⟩
  · exact ⟨zero.1,pNext,uNext,tNext,rNext,qNext,lowU,lowT,lowR,pLowAfter,pBackAfter,aOne,bZero,rBack,Or.inr zero.2⟩

theorem same_u26_nine_one_fourteen_upper_ten_eleven_zero_successor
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
    ((((((((((((((((P 25 = 2 ∧ 31 ≤ V ∧ 33 ≤ L ∧ P 28 = 9 ∧ P 29 = 4 ∧ Matched A V 29 0 ∧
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
    (Matched A V 35 2 ∨ Matched A V 35 0))) := by
  have previous := same_u26_nine_one_fourteen_upper_ten_eleven_zero_one_refinement A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne hFourteen
  refine ⟨previous,?_⟩
  intro pTen qEleven uSixteen qTen
  obtain ⟨_q18,_n4,_n8,_n12,_n13,_n17,_n18,rows,zeroJoin⟩ :=
    previous.2 pTen qEleven uSixteen qTen
  clear previous _q18 _n4 _n8 _n12 _n13 _n17 _n18
  clear hQ hB hV hcQ hcB hcC hsmall hA24 hAl25 hP25 hPl25
    hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25
    hUh26 hTh26 hRh26 hU26 hOne hFourteen pTen qEleven uSixteen qTen
  have zeroResult : U 34 = 0 → Q U L 34 = 11 ∧ 36 < V ∧
      P 35 = 9 ∧ U 35 = 9 ∧ T U L 35 = 9 ∧ R U L 35 = 18 ∧
      (Q U L 35 = 16 ∨ Q U L 35 = 17) ∧
      carry U 35 = 0 ∧ carry (T U L) 35 = 0 ∧ carry (R U L) 35 = 0 ∧
      carry P 36 = 1 ∧ carry P (W - 36) = 0 ∧
      carry U (L - 36) = 1 ∧ carry (T U L) (L - 36) = 0 ∧
      carry (R U L) (L - 35) = 1 ∧
      (Matched A V 35 2 ∨ Matched A V 35 0) := by
    intro zero
    obtain ⟨room,pNine,pLow,_pBack34,pBack35,matched⟩ := zeroJoin zero
    have fields : T U L 34 = 2 ∧ R U L 34 = 5 ∧ carry (T U L) (L - 35) = 0 := by
      rcases rows with h | h | h | h | h <;> omega
    have next := same_zero_matched_nine_successor A P U V W L 34 hA hP hU hT hR
      hWV hLW hGrowA hGrowP hAP hPU (Nat.le_of_eq hA0) room matched pNine pLow pBack35
      zero fields.1 fields.2.1 fields.2.2 hcU hcT hcR
    simp only [Nat.reduceAdd] at next
    have rBack : carry (R U L) (L - 35) = 1 := next.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have qEleven : Q U L 34 = 11 := by
      rcases rows with h | h | h | h | h <;> omega
    exact ⟨qEleven,next⟩
  have notTen : Q U L 34 ≠ 10 := by
    intro ten
    have zero : U 34 = 0 := by rcases rows with h | h | h | h | h <;> omega
    have eleven := (zeroResult zero).1
    omega
  have values : Q U L 34 = 11 ∨ Q U L 34 = 14 ∨ Q U L 34 = 15 ∨ Q U L 34 = 16 := by
    rcases rows with h | h | h | h | h
    · exact False.elim (notTen h.2.2.2.1)
    · exact Or.inl h.2.2.2.1
    · exact Or.inr (Or.inl h.2.2.2.1)
    · exact Or.inr (Or.inr (Or.inl h.2.2.2.1))
    · exact Or.inr (Or.inr (Or.inr h.2.2.2.1))
  exact ⟨notTen,values,zeroResult⟩

#print axioms same_zero_matched_nine_successor
#print axioms same_u26_nine_one_fourteen_upper_ten_eleven_zero_successor
end P196.Research.UpperTenElevenZeroSuccessor
