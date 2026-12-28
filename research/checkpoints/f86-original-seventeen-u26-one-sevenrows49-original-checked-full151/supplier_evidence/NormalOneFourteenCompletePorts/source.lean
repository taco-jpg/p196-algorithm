import NormalOneFourteenExit
namespace P196.Research.NormalOneFourteenCompletePorts
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24 P196.Research.NineMatchedAncestorPorts
open P196.Research.NormalOneFourteenExit
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

def FourteenAncestorRows (q p : Nat) : Prop :=
  (q = 14 ∧ (p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 5 ∨ p = 10)) ∨
  (q = 15 ∧ (p = 0 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5)) ∨
  (q = 16 ∧ (p = 5 ∨ p = 6 ∨ p = 7))

private theorem normal_ancestor_values (q p u : Nat)
    (h : FourteenNextValues q u) (he : u = p + 4) : FourteenAncestorRows q p := by
  unfold FourteenNextValues at h
  unfold FourteenAncestorRows
  omega

theorem same_u26_nine_one_fourteen_complete_ports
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
    (P 25 = 2 ∧ 31 ≤ V ∧ 33 ≤ L ∧ P 28 = 9 ∧ P 29 = 4 ∧ Matched A V 29 0 ∧
    carry U 30 = 1 ∧ carry (T U L) 30 = 0 ∧ carry (R U L) 30 = 1 ∧
    FourteenNextValues (Q U L 29) (U 30) ∧
    ((32 ≤ V ∧ 34 ≤ L ∧ P 30 ≤ 7 ∧ U 30 = P 30 + 4 ∧
      carry P (W - 30) = 0 ∧ Matched A V 30 (P 30)) ∨
     (Q U L 29 = 14 ∧ P 30 = 10 ∧ U 30 = 5 ∧ A 30 = 9 ∧
      carry A (V - 29) = 0 ∧ carry A (V - 30) = 1 ∧ carry A (V - 31) = 1 ∧
      carry A 31 = 0 ∧ carry P (W - 30) = 1))) ∧
    32 ≤ V ∧ 34 ≤ L ∧ FourteenAncestorRows (Q U L 29) (P 30) := by
  have previous := same_u26_nine_one_fourteen_successor A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne hFourteen
  refine ⟨previous,?_⟩
  obtain ⟨_p25,v31,_l33,_p28,_p29,_match29,_ul,_tl,_rl,values,ports⟩ := previous
  rcases ports with normal | upper
  · obtain ⟨v32,l34,_pSmall,uExact,_backZero,_nextMatch⟩ := normal
    exact ⟨v32,l34,normal_ancestor_values (Q U L 29) (P 30) (U 30) values uExact⟩
  · obtain ⟨q14,p10,_u5,_a9,_alpha0,_beta1,_delta1,lowZero,_backOne⟩ := upper
    have notEdge : V ≠ 31 := by
      intro edge
      rw [edge] at hGrowA
      omega
    have room : 32 ≤ V := by omega
    refine ⟨room,by omega,?_⟩
    exact Or.inl ⟨q14,Or.inr (Or.inr (Or.inr (Or.inr p10)))⟩

#print axioms same_u26_nine_one_fourteen_complete_ports
end P196.Research.NormalOneFourteenCompletePorts
