import NormalOneFourteenWrapFilter
namespace P196.Research.UpperTenSuccessor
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

theorem same_upper_ten_successor
    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hWV : W = V + 1) (hLW : L = W + 1) (hi : i + 1 < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hA0 : A 0 ≤ 9) (hAi : A i = 9) (hAl : carry A (i + 1) = 0)
    (hAh : carry A (V - (i + 1)) = 1) (hPi : P i = 10) :
    9 ≤ A (i + 1) ∧ P (i + 1) ≤ 9 ∧ U (i + 1) ≤ 9 ∧
    ((A (i + 1) = 9 ∧ P (i + 1) = 9 ∧ U (i + 1) ≤ 1 ∧
      carry A (V - (i + 2)) = 1 ∧ carry A (i + 2) = 0 ∧
      carry P (W - (i + 1)) = U (i + 1) ∧ carry P (i + 2) = 1 ∧
      i + 4 ≤ V ∧ i + 6 ≤ L) ∨
     (10 ≤ A (i + 1) ∧ P (i + 1) + 10 = A (i + 1) ∧
      U (i + 1) + 9 = A (i + 1) ∧ carry P (W - (i + 1)) = 0 ∧
      Matched A V (i + 1) (A (i + 1) - 9) ∧ carry P (i + 2) = 0 ∧
      i + 2 < V ∧ i + 4 < L)) := by
  have aAfter := row_bit A V (V - (i + 2)) hA (Nat.sub_le _ _)
  have aHigh : carry A (V - (i + 1)) =
      (A (i + 1) + carry A (V - (i + 2))) / 10 := row_high A V (i + 1) hA hi
  rw [hAh] at aHigh
  have aBound := hA.2.2.1 (i + 1) hi
  have aLower : 9 ≤ A (i + 1) := by omega
  have pEmit : P (i + 1) = A (i + 1) % 10 := by
    have he := row_grow A V i hA hi hGrowA
    rw [hAP (i + 1) (by omega),hAi,hAl,hAh] at he
    simpa only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using he
  have pBound : P (i + 1) ≤ 9 := by omega
  have lowP : carry P (i + 1) = 1 := by
    have he := row_low P i
    have bit := row_bit P W i hP (by omega)
    rw [hPi] at he
    omega
  have pAfter := row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)
  have pBack : carry P (W - (i + 1)) =
      (P (i + 1) + carry P (W - (i + 2))) / 10 := row_high P W (i + 1) hP (by omega)
  have pBit := row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
  have uEmit : U (i + 1) = (P (i + 1) + 1) % 10 + carry P (W - (i + 1)) := by
    have he := row_grow P W i hP (by omega) hGrowP
    rw [hPU (i + 1) (by omega),hPi,lowP] at he
    have small : (10 + carry P (W - (i + 1))) % 10 = carry P (W - (i + 1)) := by omega
    rw [small] at he
    exact he
  have aLow : carry A (i + 2) = A (i + 1) / 10 := by
    have he := row_low A (i + 1)
    simpa only [hAl,Nat.add_zero] using he
  by_cases aNine : A (i + 1) = 9
  · have pNine : P (i + 1) = 9 := by rw [aNine] at pEmit; exact pEmit
    have aFar : carry A (V - (i + 2)) = 1 := by rw [aNine] at aHigh; omega
    have aLow0 : carry A (i + 2) = 0 := by rw [aNine] at aLow; exact aLow
    have uEq : U (i + 1) = carry P (W - (i + 1)) := by
      rw [pNine] at uEmit
      simpa only [Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using uEmit
    have lowP2 : carry P (i + 2) = 1 := by
      have he : carry P (i + 2) = (P (i + 1) + carry P (i + 1)) / 10 := row_low P (i + 1)
      rw [pNine,lowP] at he
      exact he
    have aZero : carry A 0 = 0 := rfl
    have aOne : carry A 1 = 0 := by
      have he : carry A 1 = (A 0 + carry A 0) / 10 := row_low A 0
      rw [aZero,Nat.add_zero] at he
      omega
    have room : i + 4 ≤ V := by
      by_cases sufficient : i + 4 ≤ V
      · exact sufficient
      · have index : V - (i + 2) = 0 ∨ V - (i + 2) = 1 := by omega
        rcases index with h0 | h1
        · rw [h0,aZero] at aFar
          contradiction
        · rw [h1,aOne] at aFar
          contradiction
    exact ⟨aLower,pBound,by omega,Or.inl ⟨aNine,pNine,by omega,aFar,aLow0,uEq.symm,lowP2,room,by omega⟩⟩
  · have aTen : 10 ≤ A (i + 1) := by omega
    have relation : P (i + 1) + 10 = A (i + 1) := by omega
    have pSmall : P (i + 1) ≤ 8 := by omega
    have back0 : carry P (W - (i + 1)) = 0 := by omega
    have uRelation : U (i + 1) + 9 = A (i + 1) := by
      rw [back0,Nat.add_zero,Nat.mod_eq_of_lt (by omega : P (i + 1) + 1 < 10)] at uEmit
      omega
    have aLow1 : carry A (i + 2) = 1 := by omega
    have matched : Matched A V (i + 1) (A (i + 1) - 9) := by
      constructor
      · rw [hAh]
        omega
      · change carry A (i + 2) = carry A (V - (i + 1))
        omega
    have lowP2 : carry P (i + 2) = 0 := by
      have he : carry P (i + 2) = (P (i + 1) + carry P (i + 1)) / 10 := row_low P (i + 1)
      rw [lowP] at he
      omega
    have room := matched_terminal_room A V (i + 1) (A (i + 1) - 9) hi hA0 hGrowA matched
    exact ⟨aLower,pBound,by omega,Or.inr ⟨aTen,relation,uRelation,back0,matched,lowP2,by omega,by omega⟩⟩

theorem same_u26_nine_one_fourteen_upper_ten_successor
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
    ((((((P 25 = 2 ∧ 31 ≤ V ∧ 33 ≤ L ∧ P 28 = 9 ∧ P 29 = 4 ∧ Matched A V 29 0 ∧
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
      32 < V ∧ 34 < L))) := by
  have previous := same_u26_nine_one_fourteen_wrap_filters A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne hFourteen
  refine ⟨previous,?_⟩
  intro pTen
  obtain ⟨⟨⟨older,_v32,_l34,_ancestor⟩,_filter⟩,_rows,room⟩ := previous.1.1
  obtain ⟨_p25,_v31,_l33,_p28,_p29,_match29,_ul30,_tl30,_rl30,_values,ports⟩ := older
  rcases ports with normal | upper
  · have bound : P 30 ≤ 7 := normal.2.2.1
    omega
  · obtain ⟨_q14,_p10,_u5,a9,_ah29,_ah30,ah31,al31,_ph30⟩ := upper
    have width := room pTen
    have result := same_upper_ten_successor A P U V W L 30 hA hP hWV hLW (by omega)
      hGrowA hGrowP hAP hPU (by omega) a9 al31 ah31 pTen
    simpa only [Nat.reduceAdd] using result

#print axioms same_upper_ten_successor
#print axioms same_u26_nine_one_fourteen_upper_ten_successor
end P196.Research.UpperTenSuccessor
