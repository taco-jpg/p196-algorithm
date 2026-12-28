import FrameHighExitNext
namespace P196.Research.NormalOneFourteenFiltered
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24 P196.Research.NineMatchedAncestorPorts
open P196.Research.FutureNineFrame P196.Research.FutureNineSevenTransition
open P196.Research.NormalOneFourteenExit P196.Research.NormalOneFourteenCompletePorts
open P196.Research.UniformOneBoundary P196.Research.NormalMatchedOneSuccessor
open P196.Research.UpperMismatchOneSuccessor
open P196.Research.FrameHighExitNext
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

def FourteenFilteredRows (q u t r z a b c : Nat) : Prop :=
  ((q = 14 ∧ ((u = 4 ∧ t = 9 ∧ r = 9 ∧ z = 9 ∧ a = 0 ∧ b = 1 ∧ c = 0) ∨
      (u = 4 ∧ t = 10 ∧ r = 0 ∧ z = 1 ∧ a = 1 ∧ b = 0 ∧ c = 0) ∨
      (u = 4 ∧ t = 10 ∧ r = 0 ∧ z = 2 ∧ a = 1 ∧ b = 0 ∧ c = 1) ∨
      (u = 4 ∧ t = 10 ∧ r = 1 ∧ z = 4 ∧ a = 1 ∧ b = 1 ∧ c = 1) ∨
      (u = 5 ∧ t = 11 ∧ r = 2 ∧ z = 5 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
      (u = 5 ∧ t = 11 ∧ r = 2 ∧ z = 6 ∧ a = 0 ∧ b = 0 ∧ c = 1) ∨
      (u = 5 ∧ t = 11 ∧ r = 3 ∧ z = 7 ∧ a = 0 ∧ b = 1 ∧ c = 0) ∨
      (u = 5 ∧ t = 12 ∧ r = 4 ∧ z = 9 ∧ a = 1 ∧ b = 0 ∧ c = 0) ∨
      (u = 5 ∧ t = 12 ∧ r = 4 ∧ z = 10 ∧ a = 1 ∧ b = 0 ∧ c = 1) ∨
      (u = 5 ∧ t = 12 ∧ r = 5 ∧ z = 11 ∧ a = 1 ∧ b = 1 ∧ c = 0) ∨
      (u = 6 ∧ t = 13 ∧ r = 6 ∧ z = 13 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
      (u = 6 ∧ t = 13 ∧ r = 6 ∧ z = 14 ∧ a = 0 ∧ b = 0 ∧ c = 1) ∨
      (u = 6 ∧ t = 13 ∧ r = 7 ∧ z = 15 ∧ a = 0 ∧ b = 1 ∧ c = 0) ∨
      (u = 6 ∧ t = 13 ∧ r = 7 ∧ z = 16 ∧ a = 0 ∧ b = 1 ∧ c = 1) ∨
      (u = 6 ∧ t = 14 ∧ r = 8 ∧ z = 18 ∧ a = 1 ∧ b = 0 ∧ c = 1) ∨
      (u = 6 ∧ t = 14 ∧ r = 9 ∧ z = 9 ∧ a = 1 ∧ b = 1 ∧ c = 0) ∨
      (u = 9 ∧ t = 9 ∧ r = 9 ∧ z = 9 ∧ a = 0 ∧ b = 1 ∧ c = 0))) ∨
  (q = 15 ∧ ((u = 4 ∧ t = 9 ∧ r = 9 ∧ z = 0 ∧ a = 0 ∧ b = 1 ∧ c = 1) ∨
      (u = 6 ∧ t = 14 ∧ r = 9 ∧ z = 0 ∧ a = 1 ∧ b = 1 ∧ c = 1) ∨
      (u = 7 ∧ t = 15 ∧ r = 10 ∧ z = 1 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
      (u = 7 ∧ t = 15 ∧ r = 11 ∧ z = 3 ∧ a = 0 ∧ b = 1 ∧ c = 0) ∨
      (u = 7 ∧ t = 15 ∧ r = 11 ∧ z = 4 ∧ a = 0 ∧ b = 1 ∧ c = 1) ∨
      (u = 7 ∧ t = 16 ∧ r = 12 ∧ z = 5 ∧ a = 1 ∧ b = 0 ∧ c = 0) ∨
      (u = 7 ∧ t = 16 ∧ r = 12 ∧ z = 6 ∧ a = 1 ∧ b = 0 ∧ c = 1) ∨
      (u = 7 ∧ t = 16 ∧ r = 13 ∧ z = 8 ∧ a = 1 ∧ b = 1 ∧ c = 1) ∨
      (u = 8 ∧ t = 17 ∧ r = 14 ∧ z = 9 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
      (u = 8 ∧ t = 17 ∧ r = 14 ∧ z = 10 ∧ a = 0 ∧ b = 0 ∧ c = 1) ∨
      (u = 8 ∧ t = 17 ∧ r = 15 ∧ z = 12 ∧ a = 0 ∧ b = 1 ∧ c = 1) ∨
      (u = 8 ∧ t = 18 ∧ r = 16 ∧ z = 13 ∧ a = 1 ∧ b = 0 ∧ c = 0) ∨
      (u = 8 ∧ t = 18 ∧ r = 16 ∧ z = 14 ∧ a = 1 ∧ b = 0 ∧ c = 1) ∨
      (u = 8 ∧ t = 18 ∧ r = 17 ∧ z = 15 ∧ a = 1 ∧ b = 1 ∧ c = 0) ∨
      (u = 9 ∧ t = 9 ∧ r = 9 ∧ z = 0 ∧ a = 0 ∧ b = 1 ∧ c = 1))) ∨
  (q = 16 ∧ ((u = 9 ∧ t = 0 ∧ r = 0 ∧ z = 2 ∧ a = 1 ∧ b = 0 ∧ c = 1) ∨
      (u = 9 ∧ t = 0 ∧ r = 1 ∧ z = 3 ∧ a = 1 ∧ b = 1 ∧ c = 0) ∨
      (u = 9 ∧ t = 0 ∧ r = 1 ∧ z = 4 ∧ a = 1 ∧ b = 1 ∧ c = 1) ∨
      (u = 10 ∧ t = 1 ∧ r = 2 ∧ z = 5 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
      (u = 10 ∧ t = 1 ∧ r = 3 ∧ z = 7 ∧ a = 0 ∧ b = 1 ∧ c = 0) ∨
      (u = 10 ∧ t = 1 ∧ r = 3 ∧ z = 8 ∧ a = 0 ∧ b = 1 ∧ c = 1) ∨
      (u = 10 ∧ t = 2 ∧ r = 4 ∧ z = 9 ∧ a = 1 ∧ b = 0 ∧ c = 0) ∨
      (u = 10 ∧ t = 2 ∧ r = 5 ∧ z = 11 ∧ a = 1 ∧ b = 1 ∧ c = 0) ∨
      (u = 10 ∧ t = 2 ∧ r = 5 ∧ z = 12 ∧ a = 1 ∧ b = 1 ∧ c = 1) ∨
      (u = 11 ∧ t = 3 ∧ r = 6 ∧ z = 13 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
      (u = 11 ∧ t = 3 ∧ r = 6 ∧ z = 14 ∧ a = 0 ∧ b = 0 ∧ c = 1) ∨
      (u = 11 ∧ t = 3 ∧ r = 7 ∧ z = 16 ∧ a = 0 ∧ b = 1 ∧ c = 1) ∨
      (u = 11 ∧ t = 4 ∧ r = 8 ∧ z = 17 ∧ a = 1 ∧ b = 0 ∧ c = 0) ∨
      (u = 11 ∧ t = 4 ∧ r = 8 ∧ z = 18 ∧ a = 1 ∧ b = 0 ∧ c = 1) ∨
      (u = 11 ∧ t = 4 ∧ r = 9 ∧ z = 9 ∧ a = 1 ∧ b = 1 ∧ c = 0))))

private theorem filtered_scalar (q uh th rh u t r z a b c : Nat)
    (hu : u ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hCuts : FourteenCuts q uh th rh)
    (huh : (u + a) / 10 = uh) (hth : (t + b) / 10 = th)
    (hrh : (r + c) / 10 = rh)
    (ht : t = (u + 1) % 10 + (u + a) % 10)
    (hr : r = t % 10 + (t + b) % 10)
    (hz : z = (r + 1) % 10 + (r + c) % 10)
    (hFilter : ¬ HighExitBad q z) : FourteenFilteredRows q u t r z a b c := by
  have uc : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 ∨ u = 13 ∨ u = 14 ∨ u = 15 ∨ u = 16 ∨ u = 17 ∨ u = 18 := by
    clear ha hb hc hCuts huh hth hrh ht hr hz hFilter
    omega
  have ac : a = 0 ∨ a = 1 := by
    clear hu hb hc hCuts huh hth hrh ht hr hz hFilter uc
    omega
  have bc : b = 0 ∨ b = 1 := by
    clear hu ha hc hCuts huh hth hrh ht hr hz hFilter uc ac
    omega
  have cc : c = 0 ∨ c = 1 := by
    clear hu ha hb hCuts huh hth hrh ht hr hz hFilter uc ac bc
    omega
  rcases hCuts with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ <;>
    rcases uc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ac with rfl | rfl <;> rcases bc with rfl | rfl <;> rcases cc with rfl | rfl <;>
    subst t r z <;> simp [FourteenFilteredRows,HighExitBad] at huh hth hrh hFilter ⊢

theorem same_fourteen_filtered_next_rows
    (U : Nat → Nat) (L i : Nat)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L)) (hi : i + 1 < L)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hUl : carry U (i + 1) = 1) (hTl : carry (T U L) (i + 1) = 0)
    (hRl : carry (R U L) (i + 1) = 1)
    (hCuts : FourteenCuts (Q U L i) (carry U (L - (i + 1)))
      (carry (T U L) (L - (i + 1))) (carry (R U L) (L - (i + 1))))
    (hFilter : ¬ HighExitBad (Q U L i) (Q U L (i + 1))) :
    FourteenFilteredRows (Q U L i) (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1)) (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) := by
  have eu : (U (i + 1) + carry U (L - (i + 2))) / 10 = carry U (L - (i + 1)) := by
    simpa only [Nat.add_assoc] using (row_high U L (i + 1) hU hi).symm
  have et : (T U L (i + 1) + carry (T U L) (L - (i + 2))) / 10 = carry (T U L) (L - (i + 1)) := by
    simpa only [Nat.add_assoc] using (row_high (T U L) L (i + 1) hT hi).symm
  have er : (R U L (i + 1) + carry (R U L) (L - (i + 2))) / 10 = carry (R U L) (L - (i + 1)) := by
    simpa only [Nat.add_assoc] using (row_high (R U L) L (i + 1) hR hi).symm
  have emitT : T U L (i + 1) = (U (i + 1) + 1) % 10 + (U (i + 1) + carry U (L - (i + 2))) % 10 := by
    simpa only [T,hUl,Nat.add_assoc] using row_ng U L (i + 1) hU hi hcU
  have emitR : R U L (i + 1) = T U L (i + 1) % 10 + (T U L (i + 1) + carry (T U L) (L - (i + 2))) % 10 := by
    simpa only [R,hTl,Nat.add_zero,Nat.add_assoc] using row_ng (T U L) L (i + 1) hT hi hcT
  have emitQ : Q U L (i + 1) = (R U L (i + 1) + 1) % 10 + (R U L (i + 1) + carry (R U L) (L - (i + 2))) % 10 := by
    simpa only [Q,hRl,Nat.add_assoc] using row_ng (R U L) L (i + 1) hR hi hcR
  exact filtered_scalar (Q U L i) (carry U (L - (i + 1)))
    (carry (T U L) (L - (i + 1))) (carry (R U L) (L - (i + 1)))
    (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
    (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2)))
    (hU.2.2.1 (i + 1) hi)
    (row_bit U L (L - (i + 2)) hU (Nat.sub_le _ _))
    (row_bit (T U L) L (L - (i + 2)) hT (Nat.sub_le _ _))
    (row_bit (R U L) L (L - (i + 2)) hR (Nat.sub_le _ _))
    hCuts eu et er emitT emitR emitQ hFilter

theorem same_u26_nine_one_fourteen_filtered_successor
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
    (((P 25 = 2 ∧ 31 ≤ V ∧ 33 ≤ L ∧ P 28 = 9 ∧ P 29 = 4 ∧ Matched A V 29 0 ∧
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
    (P 30 = 10 → 33 ≤ V ∧ 35 ≤ L) := by
  have previous := same_u26_nine_one_fourteen_future_restrictions A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne hFourteen
  refine ⟨previous,?_⟩
  obtain ⟨⟨older,v32,l34,_ancestorRows⟩,hFilter⟩ := previous
  obtain ⟨_p25,_v31,_l33,_p28,_p29,_match29,ul30,tl30,rl30,_values,ports⟩ := older
  obtain ⟨_v30,_l32,_oldP28,_oldMatch,state28,_oldCases,_oldPorts⟩ :=
    same_u26_nine_u28_one_complete_successor A P U V W L hA hP hU hT hR hQ hB
      hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25
      hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25
      hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne
  obtain ⟨rowData,_ul29,_tl29,_rl29,_frame⟩ := same_one_frame_next_rows U L 28
    hU hT hR hQ hB (by omega) hcU hcT hcR hcQ hcB hcC hsmall state28
  have cuts : FourteenCuts (Q U L 29) (carry U (L - 30))
      (carry (T U L) (L - 30)) (carry (R U L) (L - 30)) := by
    have rows : OneNextRows 14 (T U L 29) (R U L 29) (Q U L 29)
        (carry U (L - 30)) (carry (T U L) (L - 30)) (carry (R U L) (L - 30)) := by
      simpa only [hFourteen] using rowData
    unfold OneNextRows at rows
    unfold FourteenCuts
    omega
  refine ⟨same_fourteen_filtered_next_rows U L 29 hU hT hR (by omega)
    hcU hcT hcR ul30 tl30 rl30 cuts hFilter,?_⟩
  intro p10
  rcases ports with normal | upper
  · omega
  · obtain ⟨_q14,_p10,_u5,_a9,_alpha,_beta,delta,_low,_back⟩ := upper
    have low1 : carry A 1 = 0 := by simp only [carry,hA0]
    have not32 : V ≠ 32 := by
      intro edge
      rw [edge] at delta
      change carry A 1 = 1 at delta
      omega
    exact ⟨by omega,by omega⟩

#print axioms same_fourteen_filtered_next_rows
#print axioms same_u26_nine_one_fourteen_filtered_successor
end P196.Research.NormalOneFourteenFiltered
