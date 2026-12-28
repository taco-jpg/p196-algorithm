import NormalOneFourteenFiltered
namespace P196.Research.NormalOneFourteenNextAncestor
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24 P196.Research.NineMatchedAncestorPorts
open P196.Research.UniformOneBoundary P196.Research.NormalOneFourteenExit
open P196.Research.NormalOneFourteenCompletePorts P196.Research.FrameHighExitNext
open P196.Research.NormalOneFourteenFiltered
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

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

private theorem normal_transfer_bounds (base a alpha beta p : Nat)
    (ha : a ≤ 18) (hAlpha : alpha ≤ 1) (_hBeta : beta ≤ 1)
    (hLow : beta = (a + alpha) / 10) (he : a + base = p + 9 * beta) :
    base ≤ p ∧ p ≤ base + 9 := by
  omega

private theorem low_zero_next_output_bounds (base p k u : Nat)
    (hBase : base ≤ 7) (hk : k ≤ 1)
    (he : u = p % 10 + (base + k) % 10) : base ≤ u ∧ u ≤ base + 10 := by
  have hm : (base + k) % 10 = base + k := Nat.mod_eq_of_lt (by omega)
  have pm : p % 10 < 10 := Nat.mod_lt _ (by decide)
  rw [hm] at he
  omega

private theorem lower_output (base p k e u : Nat)
    (hBase : base ≤ 7) (heBit : e ≤ 1) (hp : p + 1 = base)
    (hBack : k = (p + e) / 10) (hEmit : u = p % 10 + (base + k) % 10) :
    k = 0 ∧ u + 1 = 2 * base := by
  have k0 : k = 0 := by omega
  have pm : p % 10 = p := Nat.mod_eq_of_lt (by omega)
  have bm : (base + k) % 10 = base := by rw [k0,Nat.add_zero]; exact Nat.mod_eq_of_lt (by omega)
  rw [pm,bm] at hEmit
  exact ⟨k0,by omega⟩

private theorem upper_output (base p k e u : Nat)
    (hBase : base ≤ 7) (heBit : e ≤ 1) (hp : p = base + 10)
    (hBack : k = (p + e) / 10) (hEmit : u = p % 10 + (base + k) % 10) :
    k = 1 ∧ u = 2 * base + 1 := by
  have k1 : k = 1 := by omega
  have pm : p % 10 = base := by omega
  have bm : (base + k) % 10 = base + 1 := by rw [k1]; exact Nat.mod_eq_of_lt (by omega)
  rw [pm,bm] at hEmit
  exact ⟨k1,by omega⟩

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

theorem same_self_matched_low_zero_successor
    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hWV : W = V + 1) (hLW : L = W + 1) (hi : i + 1 < V)
    (hA0 : A 0 ≤ 9) (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hSmall : P i ≤ 7) (hLow : carry P (i + 1) = 0)
    (hMatch : Matched A V i (P i)) :
    P i ≤ P (i + 1) + 1 ∧ P (i + 1) ≤ P i + 10 ∧
    P i ≤ U (i + 1) ∧ U (i + 1) ≤ P i + 10 ∧
    ((P i ≤ P (i + 1) ∧ P (i + 1) ≤ P i + 9 ∧
      Matched A V (i + 1) (P (i + 1) - P i) ∧ i + 2 < V ∧ i + 4 < L) ∨
     (0 < P i ∧ P (i + 1) + 1 = P i ∧ U (i + 1) + 1 = 2 * P i ∧
      A (i + 1) = 9 ∧ carry A (V - i) = 1 ∧ carry A (V - (i + 1)) = 0 ∧
      carry A (V - (i + 2)) = 0 ∧ carry A (i + 2) = 1 ∧
      carry P (W - (i + 1)) = 0) ∨
     (P (i + 1) = P i + 10 ∧ U (i + 1) = 2 * P i + 1 ∧
      A (i + 1) = 9 ∧ carry A (V - i) = 0 ∧ carry A (V - (i + 1)) = 1 ∧
      carry A (V - (i + 2)) = 1 ∧ carry A (i + 2) = 0 ∧
      carry P (W - (i + 1)) = 1 ∧ i + 4 ≤ V ∧ i + 6 ≤ L)) := by
  have transfer := same_matched_ancestor_transfer A P V i (P i) hA hi hGrowA hAP (by omega) hMatch
  have lowA : carry A (i + 2) = (A (i + 1) + carry A (V - i)) / 10 := by
    have e := row_low A (i + 1)
    rw [hMatch.2] at e
    simpa only [Nat.add_assoc] using e
  have backP : carry P (W - (i + 1)) = (P (i + 1) + carry P (W - (i + 2))) / 10 := by
    simpa only [Nat.add_assoc] using row_high P W (i + 1) hP (by omega)
  have emitU : U (i + 1) = P (i + 1) % 10 + (P i + carry P (W - (i + 1))) % 10 := by
    have e := row_grow P W i hP (by omega) hGrowP
    rw [hPU (i + 1) (by omega),hLow,Nat.add_zero] at e
    exact e
  have aBound := hA.2.2.1 (i + 1) hi
  have alphaBit := row_bit A V (V - i) hA (Nat.sub_le _ _)
  have betaBit := row_bit A V (V - (i + 1)) hA (Nat.sub_le _ _)
  have eBit := row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)
  have kBit := row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
  obtain ⟨uLo,uHi⟩ := low_zero_next_output_bounds (P i) (P (i + 1))
    (carry P (W - (i + 1))) (U (i + 1)) hSmall kBit emitU
  rcases transfer with normal | lower | upper
  · obtain ⟨balance,matched⟩ := normal
    obtain ⟨pLo,pHi⟩ := normal_transfer_bounds (P i) (A (i + 1))
      (carry A (V - i)) (carry A (V - (i + 1))) (P (i + 1))
      aBound alphaBit betaBit (matched.symm.trans lowA) balance
    have nextMatch : Matched A V (i + 1) (P (i + 1) - P i) := by
      refine ⟨?_,?_⟩
      · omega
      · simpa only [Nat.add_assoc] using matched
    have room := matched_terminal_room A V (i + 1) (P (i + 1) - P i) hi hA0 hGrowA nextMatch
    exact ⟨by omega,by omega,uLo,uHi,Or.inl ⟨pLo,pHi,nextMatch,by omega,by omega⟩⟩
  · obtain ⟨a9,alpha1,beta0,delta0,low1,pLower⟩ := lower
    obtain ⟨k0,uLower⟩ := lower_output (P i) (P (i + 1)) (carry P (W - (i + 1)))
      (carry P (W - (i + 2))) (U (i + 1)) hSmall eBit pLower backP emitU
    exact ⟨by omega,by omega,uLo,uHi,Or.inr (Or.inl ⟨by omega,pLower,uLower,a9,alpha1,beta0,delta0,low1,k0⟩)⟩
  · obtain ⟨a9,alpha0,beta1,delta1,low0,pUpper⟩ := upper
    obtain ⟨k1,uUpper⟩ := upper_output (P i) (P (i + 1)) (carry P (W - (i + 1)))
      (carry P (W - (i + 2))) (U (i + 1)) hSmall eBit pUpper backP emitU
    have room := upper_room A V i hA0 delta1
    exact ⟨by omega,by omega,uLo,uHi,Or.inr (Or.inr ⟨pUpper,uUpper,a9,alpha0,beta1,delta1,low0,k1,room,by omega⟩)⟩

theorem same_u26_nine_one_fourteen_next_ancestor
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
    ((((P 25 = 2 ∧ 31 ≤ V ∧ 33 ≤ L ∧ P 28 = 9 ∧ P 29 = 4 ∧ Matched A V 29 0 ∧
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
      carry P (W - (30 + 1)) = 1 ∧ 30 + 4 ≤ V ∧ 30 + 6 ≤ L))) := by
  have previous := same_u26_nine_one_fourteen_filtered_successor A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne hFourteen
  refine ⟨previous,?_⟩
  intro pSmall
  obtain ⟨⟨⟨older,v32,_l34,_ancestor⟩,_filter⟩,_rows,_upperRoom⟩ := previous
  obtain ⟨_p25,_v31,_l33,_p28,_p29,_match29,_ul,_tl,_rl,_values,ports⟩ := older
  have match30 : Matched A V 30 (P 30) := by
    rcases ports with normal | upper
    · exact normal.2.2.2.2.2
    · omega
  have pl31 : carry P 31 = 0 := by
    have bit := row_bit P W 30 hP (by omega)
    have e : carry P 31 = (P 30 + carry P 30) / 10 := rfl
    exact e.trans (Nat.div_eq_of_lt (by omega))
  exact same_self_matched_low_zero_successor A P U V W L 30 hA hP hWV hLW
    (by omega) (by omega) hGrowA hGrowP hAP hPU pSmall pl31 match30

#print axioms same_self_matched_low_zero_successor
#print axioms same_u26_nine_one_fourteen_next_ancestor
end P196.Research.NormalOneFourteenNextAncestor
