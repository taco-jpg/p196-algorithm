import UpperTenElevenZeroSmallReturn
namespace P196.Research.UpperTenSmallPhaseSuccessor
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



private theorem upper_room (A : Nat → Nat) (V i : Nat)
    (hA0 : A 0 ≤ 9) (hOne : carry A (V - (i + 2)) = 1) : i + 4 ≤ V := by
  have first : carry A 1 = 0 := by
    change (A 0 + 0) / 10 = 0
    exact Nat.div_eq_of_lt (by omega)
  have notZero : V - (i + 2) ≠ 0 := by
    intro e
    rw [e] at hOne
    change 0 = 1 at hOne
    omega
  have notOne : V - (i + 2) ≠ 1 := by
    intro e
    rw [e,first] at hOne
    omega
  omega


private theorem offset_two_output_bounds (base p k u : Nat)
    (hBase : base ≤ 2) (hk : k ≤ 1)
    (he : u = p % 10 + (base + 2 + k) % 10) :
    base + 2 ≤ u ∧ u ≤ base + 12 := by
  have hm : (base + 2 + k) % 10 = base + 2 + k := Nat.mod_eq_of_lt (by omega)
  have pm : p % 10 < 10 := Nat.mod_lt _ (by decide)
  rw [hm] at he
  omega

private theorem offset_two_normal_output (base p k e u : Nat)
    (hBase : base ≤ 2) (hp : p ≤ base + 9) (hk : k ≤ 1) (heBit : e ≤ 1)
    (hBack : k = (p + e) / 10) (hEmit : u = p % 10 + (base + 2 + k) % 10) :
    ((p ≤ 8 ∧ u = p + base + 2 ∧ k = 0) ∨
     (p = 9 ∧ u = base + 11 + k) ∨
     (10 ≤ p ∧ u + 7 = p + base ∧ k = 1)) := by
  have bm : (base + 2 + k) % 10 = base + 2 + k := Nat.mod_eq_of_lt (by omega)
  rw [bm] at hEmit
  by_cases small : p ≤ 8
  · have k0 : k = 0 := by omega
    have pm : p % 10 = p := Nat.mod_eq_of_lt (by omega)
    rw [pm,k0] at hEmit
    exact Or.inl ⟨small,by omega,k0⟩
  · by_cases nine : p = 9
    · rw [nine] at hEmit
      exact Or.inr (Or.inl ⟨nine,by omega⟩)
    · have k1 : k = 1 := by omega
      have pm : p % 10 + 10 = p := by omega
      exact Or.inr (Or.inr ⟨by omega,by omega,k1⟩)

private theorem offset_two_lower_output (base p k e u : Nat)
    (hBase : base ≤ 2) (heBit : e ≤ 1) (hp : p + 1 = base)
    (hBack : k = (p + e) / 10) (hEmit : u = p % 10 + (base + 2 + k) % 10) :
    k = 0 ∧ u = 2 * base + 1 := by
  have k0 : k = 0 := by omega
  have pm : p % 10 = p := Nat.mod_eq_of_lt (by omega)
  have bm : (base + 2 + k) % 10 = base + 2 := by
    rw [k0,Nat.add_zero]
    exact Nat.mod_eq_of_lt (by omega)
  rw [pm,bm] at hEmit
  exact ⟨k0,by omega⟩

private theorem offset_two_upper_output (base p k e u : Nat)
    (hBase : base ≤ 2) (heBit : e ≤ 1) (hp : p = base + 10)
    (hBack : k = (p + e) / 10) (hEmit : u = p % 10 + (base + 2 + k) % 10) :
    k = 1 ∧ u = 2 * base + 3 := by
  have k1 : k = 1 := by omega
  have pm : p % 10 = base := by omega
  have bm : (base + 2 + k) % 10 = base + 3 := by
    rw [k1]
    exact Nat.mod_eq_of_lt (by omega)
  rw [pm,bm] at hEmit
  exact ⟨k1,by omega⟩

private theorem lower_one_normal_output (base p k e u : Nat)
    (hBase : base ≤ 8) (heBit : e ≤ 1) (hp : p = base + 10)
    (hBack : k = (p + e) / 10) (hEmit : u = p % 10 + (1 + k) % 10) :
    k = 1 ∧ u = base + 2 := by
  have k1 : k = 1 := by omega
  have pm : p % 10 = base := by omega
  rw [pm,k1] at hEmit
  exact ⟨k1,by omega⟩

private theorem lower_one_nine_output (k u : Nat) (hk : k ≤ 1)
    (hEmit : u = 9 % 10 + (1 + k) % 10) : u = 10 ∨ u = 11 := by
  have hm : (1 + k) % 10 = 1 + k := Nat.mod_eq_of_lt (by omega)
  rw [hm] at hEmit
  omega

theorem same_offset_two_low_zero_successor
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
      UpperMismatch A V (i + 1) ∧ carry P (W - (i + 1)) = 1 ∧ i + 4 ≤ V ∧ i + 6 ≤ L)) := by
  have phase := (same_matched_ancestor_phase_step A P V i base hA hi hGrowA hAP (by omega) hMatch).2
  have kBit := row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
  have eBit := row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)
  have backP : carry P (W - (i + 1)) = (P (i + 1) + carry P (W - (i + 2))) / 10 := by
    simpa only [Nat.add_assoc] using row_high P W (i + 1) hP (by omega)
  have emitU : U (i + 1) = P (i + 1) % 10 + (base + 2 + carry P (W - (i + 1))) % 10 := by
    have he := row_grow P W i hP (by omega) hGrowP
    rw [hPU (i + 1) (by omega),hLow,Nat.add_zero,hCurrent] at he
    exact he
  obtain ⟨uLo,uHi⟩ := offset_two_output_bounds base (P (i + 1)) (carry P (W - (i + 1))) (U (i + 1)) hBase kBit emitU
  rcases phase with ⟨nextBase,nextBound,nextMatch,sum⟩ | ⟨lower,sum⟩ | ⟨upper,sum⟩
  · have baseValue : nextBase = P (i + 1) - base := by omega
    rw [baseValue] at nextMatch
    have room := matched_terminal_room A V (i + 1) (P (i + 1) - base) hi hA0 hGrowA nextMatch
    have output := offset_two_normal_output base (P (i + 1)) (carry P (W - (i + 1)))
      (carry P (W - (i + 2))) (U (i + 1)) hBase (by omega) kBit eBit backP emitU
    exact ⟨by omega,by omega,uLo,uHi,Or.inl ⟨by omega,by omega,nextMatch,by omega,by omega,output⟩⟩
  · obtain ⟨k0,uValue⟩ := offset_two_lower_output base (P (i + 1)) (carry P (W - (i + 1)))
      (carry P (W - (i + 2))) (U (i + 1)) hBase eBit sum backP emitU
    exact ⟨by omega,by omega,uLo,uHi,Or.inr (Or.inl ⟨by omega,sum,uValue,lower,k0⟩)⟩
  · obtain ⟨k1,uValue⟩ := offset_two_upper_output base (P (i + 1)) (carry P (W - (i + 1)))
      (carry P (W - (i + 2))) (U (i + 1)) hBase eBit sum backP emitU
    have delta := row_bit A V (V - (i + 2)) hA (Nat.sub_le _ _)
    have nextHigh : carry A (V - (i + 1)) = (A (i + 1) + carry A (V - (i + 2))) / 10 := row_high A V (i + 1) hA hi
    rw [upper.1,upper.2.2] at nextHigh
    have deltaOne : carry A (V - (i + 2)) = 1 := by omega
    have room := upper_room A V i hA0 deltaOne
    exact ⟨by omega,by omega,uLo,uHi,Or.inr (Or.inr ⟨sum,uValue,upper,k1,room,by omega⟩)⟩

theorem same_lower_one_low_zero_successor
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
      carry P (i + 2) = 0 ∧ carry A (V - (i + 2)) = 0)) := by
  have emitU : U (i + 1) = P (i + 1) % 10 + (1 + carry P (W - (i + 1))) % 10 := by
    have he := row_grow P W i hP (by omega) hGrowP
    rw [hPU (i + 1) (by omega),hLow,Nat.add_zero,hCurrent] at he
    exact he
  have lowP : carry P (i + 2) = P (i + 1) / 10 := by
    have he := row_low P (i + 1)
    simpa only [Nat.add_assoc,hLow,Nat.add_zero] using he
  by_cases terminal : i + 1 = V
  · have lowA1 : carry A 1 = 0 := by
      change (A 0 + 0) / 10 = 0
      rw [hA0]
    have outer := next_column_overflow_outer A V hA.1 hGrowA
    rw [hAP 0 (by omega),lowA1,hA0] at outer
    have pHead : P 0 = 10 := by omega
    have symmetry := hP.2.2.2.1 (i + 1) (by omega)
    have reflected : W - 1 - (i + 1) = 0 := by omega
    rw [reflected,pHead] at symmetry
    have firstP : carry P 1 = 1 := by
      change (P 0 + 0) / 10 = 1
      rw [pHead]
    have index : W - (i + 1) = 1 := by omega
    have backOne : carry P (W - (i + 1)) = 1 := by rw [index,firstP]
    rw [symmetry,backOne] at emitU
    rw [symmetry] at lowP
    exact Or.inl ⟨terminal,symmetry,emitU,backOne,lowP⟩
  · have room : i + 1 < V := by omega
    have phase := (same_lower_ancestor_phase_step A P V i hA room hGrowA hAP hLower).2
    rcases phase with ⟨base,bound,matched,sum⟩ | ⟨lower,pNine,_backA⟩
    · have eBit := row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)
      have backP : carry P (W - (i + 1)) = (P (i + 1) + carry P (W - (i + 2))) / 10 := by
        simpa only [Nat.add_assoc] using row_high P W (i + 1) hP (by omega)
      obtain ⟨k1,uValue⟩ := lower_one_normal_output base (P (i + 1)) (carry P (W - (i + 1)))
        (carry P (W - (i + 2))) (U (i + 1)) bound eBit sum backP emitU
      have plOne : carry P (i + 2) = 1 := by rw [sum] at lowP; omega
      have nextRoom := matched_terminal_room A V (i + 1) base room (Nat.le_of_eq hA0) hGrowA matched
      exact Or.inr (Or.inl ⟨room,base,bound,matched,sum,uValue,k1,plOne,by omega,by omega⟩)
    · have kBit := row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
      rw [pNine] at emitU
      have out := lower_one_nine_output (carry P (W - (i + 1))) (U (i + 1)) kBit emitU
      rw [pNine] at lowP
      exact Or.inr (Or.inr ⟨room,lower,pNine,out,lowP,_backA⟩)

theorem same_u26_nine_one_fourteen_upper_ten_small_phase_successor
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
      carry P (36 + 2) = 0 ∧ carry A (V - (36 + 2)) = 0)))))) := by
  have previous := same_u26_nine_one_fourteen_upper_ten_eleven_zero_small_return A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne hFourteen
  refine ⟨previous,?_⟩
  intro pTen qEleven uSixteen qTen zero
  obtain ⟨_notNine,_uLo,_uHi,_pSum,pSmall,pLow,_range16,_range17,phase⟩ :=
    previous.2 pTen qEleven uSixteen qTen zero
  have room : 36 < V := (((previous.1.2 pTen qEleven uSixteen qTen).2.2 zero).2.1)
  clear previous _notNine _uLo _uHi _pSum _range16 _range17
  clear hV hA24 hAl25 hP25 hPl25 hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24
    hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne hFourteen pTen qEleven uSixteen qTen zero
  rcases phase with ⟨nextRoom,base,_bound,matched,pCases⟩ | ⟨qSixteen,uEleven,pOne,lower⟩
  · rcases pCases with self | offset
    · have selfMatched : Matched A V 36 (P 36) := by simpa only [self] using matched
      have port := same_self_matched_low_zero_successor A P U V W L 36 hA hP hWV hLW
        nextRoom (Nat.le_of_eq hA0) hGrowA hGrowP hAP hPU (by omega) pLow selfMatched
      exact Or.inl ⟨nextRoom,selfMatched,by simpa only [Nat.reduceAdd] using port⟩
    · have baseSmall : base ≤ 2 := by omega
      have port := same_offset_two_low_zero_successor A P U V W L 36 base hA hP hWV hLW
        nextRoom (Nat.le_of_eq hA0) hGrowA hGrowP hAP hPU baseSmall offset pLow matched
      exact Or.inr (Or.inl ⟨nextRoom,base,baseSmall,offset,matched,by simpa only [Nat.reduceAdd] using port⟩)
  · have port := same_lower_one_low_zero_successor A P U V W L 36 hA hP hWV hLW room
      hA0 hGrowA hGrowP hAP hPU pOne pLow lower
    exact Or.inr (Or.inr ⟨qSixteen,uEleven,pOne,lower,by simpa only [Nat.reduceAdd] using port⟩)

#print axioms same_offset_two_low_zero_successor
#print axioms same_lower_one_low_zero_successor
#print axioms same_u26_nine_one_fourteen_upper_ten_small_phase_successor
end P196.Research.UpperTenSmallPhaseSuccessor
