import UniformOneBoundary

namespace P196.Research.NormalOneFourteenExit
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineSevenTransition
open P196.Research.NineMatchedAncestorPorts P196.Research.FutureNineFourTransition
open P196.Research.UpperMismatchOneSuccessor P196.Research.UniformNineEntry
open P196.Research.NormalMatchedOneSuccessor P196.Research.UniformOneBoundary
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

def FourteenCuts (q u t r : Nat) : Prop :=
  (q = 14 ∧ u = 0 ∧ t = 1 ∧ r = 0) ∨
  (q = 15 ∧ u = 0 ∧ t = 1 ∧ r = 1) ∨
  (q = 16 ∧ u = 1 ∧ t = 0 ∧ r = 0)

def FourteenNextValues (q u : Nat) : Prop :=
  (q = 14 ∧ (u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 9)) ∨
  (q = 15 ∧ (u = 4 ∨ u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9)) ∨
  (q = 16 ∧ (u = 9 ∨ u = 10 ∨ u = 11))

private theorem fourteen_current_scalar (t r q a b c : Nat)
    (h : OneNextRows 14 t r q a b c) :
    (t = 8 ∨ t = 9) ∧ (r = 17 ∨ r = 18) ∧ FourteenCuts q a b c := by
  unfold OneNextRows at h
  unfold FourteenCuts
  omega

private theorem fourteen_next_scalar (q uh th rh u t r a b c : Nat)
    (hu : u ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hCuts : FourteenCuts q uh th rh)
    (huh : (u + a) / 10 = uh) (hth : (t + b) / 10 = th)
    (hrh : (r + c) / 10 = rh)
    (ht : t = (u + 1) % 10 + (u + a) % 10)
    (hr : r = t % 10 + (t + b) % 10) :
    4 ≤ u ∧ u ≤ 11 ∧ FourteenNextValues q u := by
  have uc : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨
      u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9 ∨ u = 10 ∨ u = 11 ∨
      u = 12 ∨ u = 13 ∨ u = 14 ∨ u = 15 ∨ u = 16 ∨ u = 17 ∨ u = 18 := by
    clear ha hb hc hCuts huh hth hrh ht hr
    omega
  have ac : a = 0 ∨ a = 1 := by
    clear hu hb hc hCuts huh hth hrh ht hr uc
    omega
  have bc : b = 0 ∨ b = 1 := by
    clear hu ha hc hCuts huh hth hrh ht hr uc ac
    omega
  have cc : c = 0 ∨ c = 1 := by
    clear hu ha hb hCuts huh hth hrh ht hr uc ac bc
    omega
  rcases hCuts with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ <;>
    rcases uc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ac with rfl | rfl <;> rcases bc with rfl | rfl <;> rcases cc with rfl | rfl <;>
    subst t r <;> simp_all [FourteenNextValues]

private theorem zero_fourteen_ancestor_scalar (a low alpha beta delta p k e u : Nat)
    (ha : a ≤ 18) (hAlpha : alpha ≤ 1) (hk : k ≤ 1) (he : e ≤ 1)
    (hLow : low = (a + alpha) / 10)
    (hTransfer : CarryTransfer 0 a low alpha beta delta p)
    (hBackP : k = (p + e) / 10)
    (hU : u = p % 10 + (4 + k) % 10) (hUpper : u ≤ 11) :
    (p ≤ 7 ∧ u = p + 4 ∧ k = 0 ∧ a = p + 9 * beta ∧ low = beta) ∨
    (p = 10 ∧ u = 5 ∧ a = 9 ∧ alpha = 0 ∧ beta = 1 ∧ delta = 1 ∧ low = 0 ∧ k = 1) := by
  rcases hTransfer with normal | lower | upper
  · obtain ⟨balance, matched⟩ := normal
    have hp9 : p ≤ 9 := by
      clear hk he hBackP hU hUpper
      omega
    have kzero : k = 0 := by
      by_cases zero : k = 0
      · exact zero
      · have kone : k = 1 := by omega
        have pnine : p = 9 := by omega
        rw [kone, pnine] at hU
        omega
    have uexact : u = p + 4 := by omega
    exact Or.inl ⟨by omega, uexact, kzero, by omega, matched⟩
  · have impossible := lower.2.2.2.2.2
    omega
  · obtain ⟨a9,alpha0,beta1,delta1,low0,p10⟩ := upper
    have pten : p = 10 := by omega
    have kone : k = 1 := by omega
    have ufive : u = 5 := by simpa only [pten,kone] using hU
    exact Or.inr ⟨pten,ufive,a9,alpha0,beta1,delta1,low0,kone⟩

theorem same_zero_matched_fourteen_exit
    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hWV : W = V + 1) (hLW : L = W + 1) (hi : i < V)
    (hA0 : A 0 ≤ 9) (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hMatch : Matched A V i 0) (hPi : P i = 4) (hPl : carry P (i + 1) = 0)
    (hUl : carry U (i + 1) = 1) (hTl : carry (T U L) (i + 1) = 0)
    (hRl : carry (R U L) (i + 1) = 1)
    (hCuts : FourteenCuts (Q U L i) (carry U (L - (i + 1)))
      (carry (T U L) (L - (i + 1))) (carry (R U L) (L - (i + 1)))) :
    i + 1 < V ∧ carry U (i + 1) = 1 ∧ carry (T U L) (i + 1) = 0 ∧
    carry (R U L) (i + 1) = 1 ∧ FourteenNextValues (Q U L i) (U (i + 1)) ∧
    ((i + 2 < V ∧ P (i + 1) ≤ 7 ∧ U (i + 1) = P (i + 1) + 4 ∧
      carry P (W - (i + 1)) = 0 ∧ Matched A V (i + 1) (P (i + 1))) ∨
     (Q U L i = 14 ∧ P (i + 1) = 10 ∧ U (i + 1) = 5 ∧ A (i + 1) = 9 ∧
      carry A (V - i) = 0 ∧ carry A (V - (i + 1)) = 1 ∧
      carry A (V - (i + 2)) = 1 ∧ carry A (i + 2) = 0 ∧
      carry P (W - (i + 1)) = 1)) := by
  have room := matched_terminal_room A V i 0 hi hA0 hGrowA hMatch
  have eu : (U (i + 1) + carry U (L - (i + 2))) / 10 = carry U (L - (i + 1)) := by
    simpa only [Nat.add_assoc] using (row_high U L (i + 1) hU (by omega)).symm
  have et : (T U L (i + 1) + carry (T U L) (L - (i + 2))) / 10 = carry (T U L) (L - (i + 1)) := by
    simpa only [Nat.add_assoc] using (row_high (T U L) L (i + 1) hT (by omega)).symm
  have er : (R U L (i + 1) + carry (R U L) (L - (i + 2))) / 10 = carry (R U L) (L - (i + 1)) := by
    simpa only [Nat.add_assoc] using (row_high (R U L) L (i + 1) hR (by omega)).symm
  have emitT : T U L (i + 1) = (U (i + 1) + 1) % 10 + (U (i + 1) + carry U (L - (i + 2))) % 10 := by
    simpa only [T,hUl,Nat.add_assoc] using row_ng U L (i + 1) hU (by omega) hU0
  have emitR : R U L (i + 1) = T U L (i + 1) % 10 + (T U L (i + 1) + carry (T U L) (L - (i + 2))) % 10 := by
    simpa only [R,hTl,Nat.add_zero,Nat.add_assoc] using row_ng (T U L) L (i + 1) hT (by omega) hT0
  obtain ⟨_ulo,uhi,values⟩ := fourteen_next_scalar
    (Q U L i) (carry U (L - (i + 1))) (carry (T U L) (L - (i + 1))) (carry (R U L) (L - (i + 1)))
    (U (i + 1)) (T U L (i + 1)) (R U L (i + 1))
    (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2)))
    (hU.2.2.1 (i + 1) (by omega))
    (row_bit U L (L - (i + 2)) hU (Nat.sub_le _ _))
    (row_bit (T U L) L (L - (i + 2)) hT (Nat.sub_le _ _))
    (row_bit (R U L) L (L - (i + 2)) hR (Nat.sub_le _ _)) hCuts eu et er emitT emitR
  have transfer := same_matched_ancestor_transfer A P V i 0 hA room hGrowA hAP (by omega) hMatch
  have lowA : carry A (i + 2) = (A (i + 1) + carry A (V - i)) / 10 := by
    have e := row_low A (i + 1)
    rw [hMatch.2] at e
    simpa only [Nat.add_assoc] using e
  have backP : carry P (W - (i + 1)) = (P (i + 1) + carry P (W - (i + 2))) / 10 := by
    simpa only [Nat.add_assoc] using row_high P W (i + 1) hP (by omega)
  have emitU : U (i + 1) = P (i + 1) % 10 + (4 + carry P (W - (i + 1))) % 10 := by
    have e := row_grow P W i hP (by omega) hGrowP
    rw [hPU (i + 1) (by omega),hPi,hPl] at e
    simpa only [Nat.add_zero] using e
  have ports := zero_fourteen_ancestor_scalar (A (i + 1)) (carry A (i + 2))
    (carry A (V - i)) (carry A (V - (i + 1))) (carry A (V - (i + 2)))
    (P (i + 1)) (carry P (W - (i + 1))) (carry P (W - (i + 2))) (U (i + 1))
    (hA.2.2.1 (i + 1) room) (row_bit A V (V - i) hA (Nat.sub_le _ _))
    (row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _))
    (row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)) lowA transfer backP emitU uhi
  refine ⟨room,hUl,hTl,hRl,values,?_⟩
  rcases ports with normal | upper
  · obtain ⟨pSmall,uExact,backZero,balance,matched⟩ := normal
    have nextMatch : Matched A V (i + 1) (P (i + 1)) :=
      ⟨balance,by simpa only [Nat.add_assoc] using matched⟩
    have nextRoom := matched_terminal_room A V (i + 1) (P (i + 1)) room hA0 hGrowA nextMatch
    exact Or.inl ⟨by omega,pSmall,uExact,backZero,nextMatch⟩
  · have ufive := upper.2.1
    have qfourteen : Q U L i = 14 := by
      unfold FourteenNextValues at values
      omega
    exact Or.inr ⟨qfourteen,upper⟩

theorem same_u26_nine_one_fourteen_successor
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
    P 25 = 2 ∧ 31 ≤ V ∧ 33 ≤ L ∧ P 28 = 9 ∧ P 29 = 4 ∧ Matched A V 29 0 ∧
    carry U 30 = 1 ∧ carry (T U L) 30 = 0 ∧ carry (R U L) 30 = 1 ∧
    FourteenNextValues (Q U L 29) (U 30) ∧
    ((32 ≤ V ∧ 34 ≤ L ∧ P 30 ≤ 7 ∧ U 30 = P 30 + 4 ∧
      carry P (W - 30) = 0 ∧ Matched A V 30 (P 30)) ∨
     (Q U L 29 = 14 ∧ P 30 = 10 ∧ U 30 = 5 ∧ A 30 = 9 ∧
      carry A (V - 29) = 0 ∧ carry A (V - 30) = 1 ∧ carry A (V - 31) = 1 ∧
      carry A 31 = 0 ∧ carry P (W - 30) = 1)) := by
  obtain ⟨v30,_l32,p28,_oldMatch,state28,_oldCases,ports⟩ :=
    same_u26_nine_u28_one_complete_successor A P U V W L hA hP hU hT hR hQ hB
      hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25
      hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25
      hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne
  have selected : P 25 = 2 ∧ P 29 = 4 ∧ Matched A V 29 0 := by
    rcases ports with normal | lower | zero
    · have u9 := normal.1
      omega
    · have u13 := lower.2.1
      omega
    · exact ⟨zero.1,zero.2.2.1,zero.2.2.2⟩
  obtain ⟨p25,p29,match29⟩ := selected
  obtain ⟨rowData,ul29,tl29,rl29,_qFrame⟩ := same_one_frame_next_rows U L 28
    hU hT hR hQ hB (by omega) hcU hcT hcR hcQ hcB hcC hsmall state28
  have rows29 : OneNextRows (U 29) (T U L 29) (R U L 29) (Q U L 29)
      (carry U (L - 30)) (carry (T U L) (L - 30)) (carry (R U L) (L - 30)) := rowData
  obtain ⟨tCases,rCases,cuts⟩ := fourteen_current_scalar (T U L 29) (R U L 29) (Q U L 29)
    (carry U (L - 30)) (carry (T U L) (L - 30)) (carry (R U L) (L - 30))
    (by simpa only [hFourteen] using rows29)
  have ul30 : carry U 30 = 1 := by
    have e := row_low U 29
    rw [hFourteen,ul29] at e
    exact e
  have tl30 : carry (T U L) 30 = 0 := by
    have e : carry (T U L) 30 = (T U L 29 + 0) / 10 := by
      simpa only [tl29] using row_low (T U L) 29
    rcases tCases with eight | nine
    · rw [eight] at e
      exact e
    · rw [nine] at e
      exact e
  have rl30 : carry (R U L) 30 = 1 := by
    have e : carry (R U L) 30 = (R U L 29 + 0) / 10 := by
      simpa only [rl29] using row_low (R U L) 29
    rcases rCases with seventeen | eighteen
    · rw [seventeen] at e
      exact e
    · rw [eighteen] at e
      exact e
  have pl30 : carry P 30 = 0 := by
    have bit := row_bit P W 29 hP (by omega)
    have e : carry P 30 = (4 + carry P 29) / 10 := by
      simpa only [p29] using row_low P 29
    exact e.trans (Nat.div_eq_of_lt (by omega))
  obtain ⟨room,uLow,tLow,rLow,values,nextPorts⟩ := same_zero_matched_fourteen_exit
    A P U V W L 29 hA hP hU hT hR hWV hLW (by omega) (by omega)
    hGrowA hGrowP hAP hPU hcU hcT match29 p29 pl30 ul30 tl30 rl30 cuts
  refine ⟨p25,by omega,by omega,p28,p29,match29,uLow,tLow,rLow,values,?_⟩
  rcases nextPorts with normal | upper
  · obtain ⟨nextRoom,pSmall,uExact,backZero,nextMatch⟩ := normal
    exact Or.inl ⟨by omega,by omega,pSmall,uExact,backZero,nextMatch⟩
  · exact Or.inr upper

#print axioms same_zero_matched_fourteen_exit
#print axioms same_u26_nine_one_fourteen_successor
end P196.Research.NormalOneFourteenExit
