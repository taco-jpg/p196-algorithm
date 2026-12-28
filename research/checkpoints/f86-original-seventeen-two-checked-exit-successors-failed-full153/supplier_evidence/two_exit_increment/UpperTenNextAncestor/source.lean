import UpperTenRefinements
import ActualAncestorPhaseClosure
namespace P196.Research.UpperTenNextAncestor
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


def EightMatchedPorts (A P U : Nat → Nat) (V W L i : Nat) : Prop :=
  (P (i + 1) = 8 ∧ U (i + 1) = 16 ∧ LowerMismatch A V (i + 1) ∧
    carry P (W - (i + 1)) = 0 ∧ carry P (i + 2) = 0) ∨
  (P (i + 1) = 9 ∧ (U (i + 1) = 17 ∨ U (i + 1) = 18) ∧
    Matched A V (i + 1) 0 ∧ carry P (i + 2) = 0 ∧ i + 2 < V ∧ i + 4 < L) ∨
  (10 ≤ P (i + 1) ∧ P (i + 1) = U (i + 1) + 1 ∧
    Matched A V (i + 1) (U (i + 1) - 8) ∧ carry P (W - (i + 1)) = 1 ∧
    carry P (i + 2) = 1 ∧ i + 2 < V ∧ i + 4 < L)

def NextUpperSupport (u b c : Nat) : Prop :=
  (b = 0 → c = 0 → u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 ∨ u = 14) ∧
  (b = 0 → c = 1 → u = 9 ∨ u = 12 ∨ u = 13 ∨ u = 14) ∧
  (b = 1 → c = 0 → u = 9 ∨ u = 14 ∨ u = 15 ∨ u = 16 ∨ u = 17) ∧
  (b = 1 → c = 1 → u = 17 ∨ u = 18)

def UpperTenNextValues (q z u : Nat) : Prop :=
  (q = 9 ∧ z = 18 ∧ (u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 ∨ u = 14)) ∨
  (q = 10 ∧ z = 9 ∧ (u = 9 ∨ u = 12 ∨ u = 13 ∨ u = 14)) ∨
  (q = 11 ∧ z = 0 ∧ (u = 9 ∨ u = 14 ∨ u = 15 ∨ u = 16 ∨ u = 17)) ∨
  (q = 11 ∧ z = 1 ∧ (u = 17 ∨ u = 18))

private theorem eight_emission_scalar (p k e u : Nat)
    (hp : 8 ≤ p) (hp18 : p ≤ 18) (hk : k ≤ 1) (he : e ≤ 1)
    (back : k = (p + e) / 10) (emit : u = p % 10 + (8 + k) % 10) :
    9 ≤ u ∧ u ≤ 18 ∧
    (p = 8 → u = 16 ∧ k = 0) ∧
    (p = 9 → u = 17 ∨ u = 18) ∧
    (10 ≤ p → p = u + 1 ∧ k = 1) := by
  have small : 8 + k < 10 := by omega
  rw [Nat.mod_eq_of_lt small] at emit
  by_cases p8 : p = 8
  · subst p
    have k0 : k = 0 := by omega
    simp only [Nat.reduceMod,k0,Nat.add_zero,Nat.reduceAdd] at emit
    omega
  · by_cases p9 : p = 9
    · subst p
      simp only [Nat.reduceMod] at emit
      omega
    · have p10 : 10 ≤ p := by omega
      have k1 : k = 1 := by omega
      have div : p / 10 = 1 := by omega
      have balance := Nat.mod_add_div p 10
      rw [div] at balance
      omega

private theorem next_upper_support_scalar (u t r a y z b c : Nat)
    (lo : 9 ≤ u) (hi : u ≤ 18) (ha : a ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (backU : 1 = (u + a) / 10)
    (backT : b = (t + y) / 10) (backR : c = (r + z) / 10)
    (emitT : t = u % 10 + (u + a) % 10)
    (emitR : r = (t + 1) % 10 + (t + y) % 10) : NextUpperSupport u b c := by
  have us : u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 ∨ u = 13 ∨ u = 14 ∨
      u = 15 ∨ u = 16 ∨ u = 17 ∨ u = 18 := by omega
  have ac : a = 0 ∨ a = 1 := by omega
  have yc : y = 0 ∨ y = 1 := by omega
  have zc : z = 0 ∨ z = 1 := by omega
  rcases us with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ac with rfl | rfl <;> rcases yc with rfl | rfl <;> rcases zc with rfl | rfl <;>
    subst t r b c <;> unfold NextUpperSupport
  all_goals first | decide | omega | (trace_state; fail "support diagnostic")

private theorem next_upper_support_join (q t r z a b c u : Nat)
    (profiles : UpperFiveHighProfiles q t r z a b c)
    (support : NextUpperSupport u b c) : UpperTenNextValues q z u := by
  rcases profiles with h | h | h
  · exact Or.inl ⟨h.1,h.2.2.2.1,support.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2⟩
  · exact Or.inr (Or.inl ⟨h.1,h.2.2.2.1,support.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2⟩)
  · obtain ⟨q11,_t9,_r0,zCases,_a1,b1,cz⟩ := h
    rcases zCases with z0 | z1
    · exact Or.inr (Or.inr (Or.inl ⟨q11,z0,support.2.2.1 b1 (cz.trans z0)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨q11,z1,support.2.2.2 b1 (cz.trans z1)⟩))

private theorem next_values_low_cases (q z u : Nat)
    (values : UpperTenNextValues q z u) (which : q = 9 ∨ q = 10) : u ≤ 14 := by
  rcases values with h | h | h | h <;> omega

private theorem next_values_sixteen (q z : Nat)
    (values : UpperTenNextValues q z 16) : q = 11 ∧ z = 0 := by
  rcases values with h | h | h | h <;> omega

theorem same_eight_matched_nine_next_ancestor
    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hWV : W = V + 1) (hLW : L = W + 1)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hHead : A 0 ≤ 9) (hi : i < V) (hPi : P i = 8)
    (hPl : carry P (i + 1) = 0) (hMatch : Matched A V i 9) :
    8 ≤ P (i + 1) ∧ P (i + 1) ≤ 18 ∧ 9 ≤ U (i + 1) ∧ U (i + 1) ≤ 18 ∧
    EightMatchedPorts A P U V W L i := by
  have room : i + 1 < V := matched_terminal_room A V i 9 hi hHead hGrowA hMatch
  have phase := (same_matched_ancestor_phase_step A P V i 9 hA room hGrowA hAP
    (by decide : 9 ≤ 9) hMatch).2
  have pBound : P (i + 1) ≤ 18 := hP.2.2.1 (i + 1) (by omega)
  have pLower : 8 ≤ P (i + 1) := by
    rcases phase with ⟨base,_bound,_match,sum⟩ | ⟨_lower,sum⟩ | ⟨_upper,sum⟩ <;> omega
  have kBit := row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
  have eBit := row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)
  have back : carry P (W - (i + 1)) =
      (P (i + 1) + carry P (W - (i + 2))) / 10 := row_high P W (i + 1) hP (by omega)
  have emit : U (i + 1) = P (i + 1) % 10 + (8 + carry P (W - (i + 1))) % 10 := by
    have he := row_grow P W i hP (by omega) hGrowP
    rw [hPU (i + 1) (by omega),hPi,hPl,Nat.add_zero] at he
    exact he
  have emission := eight_emission_scalar (P (i + 1)) (carry P (W - (i + 1)))
    (carry P (W - (i + 2))) (U (i + 1)) pLower pBound kBit eBit back emit
  have low : carry P (i + 2) = P (i + 1) / 10 := by
    have he := row_low P (i + 1)
    simpa only [hPl,Nat.add_zero] using he
  refine ⟨pLower,pBound,emission.1,emission.2.1,?_⟩
  rcases phase with ⟨base,_bound,matched,sum⟩ | ⟨lower,sum⟩ | ⟨_upper,sum⟩
  · have nextRoom : i + 2 < V := by
      simpa only [Nat.add_assoc,Nat.reduceAdd] using
        matched_terminal_room A V (i + 1) base room hHead hGrowA matched
    have nextL : i + 4 < L := by omega
    by_cases p9 : P (i + 1) = 9
    · have base0 : base = 0 := by omega
      have match0 : Matched A V (i + 1) 0 := by simpa only [base0] using matched
      have low0 : carry P (i + 2) = 0 := by simpa only [p9,Nat.reduceDiv] using low
      exact Or.inr (Or.inl ⟨p9,emission.2.2.2.1 p9,match0,low0,nextRoom,nextL⟩)
    · have p10 : 10 ≤ P (i + 1) := by omega
      obtain ⟨relation,back1⟩ := emission.2.2.2.2 p10
      have baseEq : base = U (i + 1) - 8 := by omega
      have matchedNext : Matched A V (i + 1) (U (i + 1) - 8) := by
        simpa only [baseEq] using matched
      have div : P (i + 1) / 10 = 1 := by omega
      have low1 : carry P (i + 2) = 1 := low.trans div
      exact Or.inr (Or.inr ⟨p10,relation,matchedNext,back1,low1,nextRoom,nextL⟩)
  · have p8 : P (i + 1) = 8 := by omega
    obtain ⟨u16,back0⟩ := emission.2.2.1 p8
    have low0 : carry P (i + 2) = 0 := by simpa only [p8,Nat.reduceDiv] using low
    exact Or.inl ⟨p8,u16,lower,back0,low0⟩
  · omega

private theorem same_high_profile_next_support
    (U : Nat → Nat) (L i : Nat)
    (hU : Admissible L U) (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hi : i + 1 < L) (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hUi : U i = 9) (hTi : T U L i = 9) (hRi : R U L i ≤ 9)
    (hUl : carry U i = 0) (hTl : carry (T U L) i = 1) (hRl : carry (R U L) i = 0)
    (hUh : carry U (L - (i + 1)) = 1) (hNext : 9 ≤ U (i + 1)) :
    carry U (i + 1) = 0 ∧ carry (T U L) (i + 1) = 1 ∧ carry (R U L) (i + 1) = 0 ∧
    NextUpperSupport (U (i + 1)) (carry (T U L) (L - (i + 1)))
      (carry (R U L) (L - (i + 1))) := by
  have ul : carry U (i + 1) = 0 := by rw [row_low U i,hUi,hUl]
  have tl : carry (T U L) (i + 1) = 1 := by rw [row_low (T U L) i,hTi,hTl]
  have rl : carry (R U L) (i + 1) = 0 := by
    rw [row_low (R U L) i,hRl,Nat.add_zero]
    exact Nat.div_eq_of_lt (Nat.lt_succ_of_le hRi)
  have backU : 1 = (U (i + 1) + carry U (L - (i + 2))) / 10 := by
    simpa only [hUh] using row_high U L (i + 1) hU hi
  have backT : carry (T U L) (L - (i + 1)) =
      (T U L (i + 1) + carry (T U L) (L - (i + 2))) / 10 := row_high (T U L) L (i + 1) hT hi
  have backR : carry (R U L) (L - (i + 1)) =
      (R U L (i + 1) + carry (R U L) (L - (i + 2))) / 10 := row_high (R U L) L (i + 1) hR hi
  have emitT : T U L (i + 1) = U (i + 1) % 10 +
      (U (i + 1) + carry U (L - (i + 2))) % 10 := by
    simpa only [T,ul,Nat.add_zero] using row_ng U L (i + 1) hU hi hcU
  have emitR : R U L (i + 1) = (T U L (i + 1) + 1) % 10 +
      (T U L (i + 1) + carry (T U L) (L - (i + 2))) % 10 := by
    simpa only [R,tl] using row_ng (T U L) L (i + 1) hT hi hcT
  exact ⟨ul,tl,rl,next_upper_support_scalar (U (i + 1)) (T U L (i + 1)) (R U L (i + 1))
    (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2)))
    (carry (T U L) (L - (i + 1))) (carry (R U L) (L - (i + 1)))
    hNext (hU.2.2.1 (i + 1) hi) (row_bit U L (L - (i + 2)) hU (Nat.sub_le _ _))
    (row_bit (T U L) L (L - (i + 2)) hT (Nat.sub_le _ _))
    (row_bit (R U L) L (L - (i + 2)) hR (Nat.sub_le _ _)) backU backT backR emitT emitR⟩

private theorem high_profile_current_bounds (q t r z a b c : Nat)
    (profiles : UpperFiveHighProfiles q t r z a b c) : t = 9 ∧ r ≤ 9 := by
  rcases profiles with h | h | h <;> omega

theorem same_u26_nine_one_fourteen_upper_ten_next_ancestor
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
    ((((((((P 25 = 2 ∧ 31 ≤ V ∧ 33 ≤ L ∧ P 28 = 9 ∧ P 29 = 4 ∧ Matched A V 29 0 ∧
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
    (P 32 = 8 → Q U L 30 = 11 ∧ Q U L 31 = 0)) := by
  have previous := same_u26_nine_one_fourteen_upper_ten_refinements A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne hFourteen
  refine ⟨previous,?_⟩
  intro pTen qHigh
  obtain ⟨_q29,_u30,_rows,lowU31,lowT31,lowR31,_small,high⟩ := previous.2 pTen
  obtain ⟨u31,_a31,p31,matched,lowP32,highU32,profiles⟩ := high qHigh
  have upper := previous.1.2 pTen
  have vRoom : 32 < V := by
    rcases upper.2.2.2 with lower | higher
    · have impossible : 9 ≤ 1 := u31 ▸ lower.2.2.1
      exact False.elim ((by decide : ¬ (9 ≤ 1)) impossible)
    · exact higher.2.2.2.2.2.2.1
  have ancestor := same_eight_matched_nine_next_ancestor A P U V W L 31 hA hP hWV hLW
    hGrowA hGrowP hAP hPU (Nat.le_of_eq hA0) (Nat.lt_of_succ_lt vRoom) p31 lowP32 matched
  simp only [Nat.reduceAdd] at ancestor
  obtain ⟨pLower,pUpper,uLower,uUpper,ports⟩ := ancestor
  have bounds := high_profile_current_bounds (Q U L 30) (T U L 31) (R U L 31) (Q U L 31)
    (carry U (L - 32)) (carry (T U L) (L - 32)) (carry (R U L) (L - 32)) profiles
  have lRoom : 32 < L := by omega
  have support := same_high_profile_next_support U L 31 hU hT hR lRoom hcU hcT
    u31 bounds.1 bounds.2 lowU31 lowT31 lowR31 highU32 uLower
  simp only [Nat.reduceAdd] at support
  obtain ⟨lowU32,lowT32,lowR32,valuesSupport⟩ := support
  have values := next_upper_support_join (Q U L 30) (T U L 31) (R U L 31) (Q U L 31)
    (carry U (L - 32)) (carry (T U L) (L - 32)) (carry (R U L) (L - 32)) (U 32) profiles valuesSupport
  refine ⟨pLower,pUpper,uLower,uUpper,lowU32,lowT32,lowR32,ports,values,?_,?_⟩
  · intro firstTwo
    have uSmall := next_values_low_cases (Q U L 30) (Q U L 31) (U 32) values firstTwo
    rcases ports with lower | zero | normal
    · have u16 : U 32 = 16 := lower.2.1
      exact False.elim ((by decide : ¬ (16 ≤ 14)) (u16 ▸ uSmall))
    · rcases zero.2.1 with u17 | u18
      · exact False.elim ((by decide : ¬ (17 ≤ 14)) (u17 ▸ uSmall))
      · exact False.elim ((by decide : ¬ (18 ≤ 14)) (u18 ▸ uSmall))
    · obtain ⟨_p10,relation,nextMatch,back1,low1,roomV,roomL⟩ := normal
      exact ⟨relation,nextMatch,back1,low1,Nat.succ_le_of_lt roomV,Nat.succ_le_of_lt roomL⟩
  · intro p8
    have u16 : U 32 = 16 := by
      rcases ports with lower | zero | normal
      · exact lower.2.1
      · have p9 : P 32 = 9 := zero.1
        exact False.elim ((by decide : ¬ (8 = 9)) (p8.symm.trans p9))
      · have p10 : 10 ≤ P 32 := normal.1
        exact False.elim ((by decide : ¬ (10 ≤ 8)) (p8 ▸ p10))
    exact next_values_sixteen (Q U L 30) (Q U L 31) (by simpa only [u16] using values)

#print axioms same_eight_matched_nine_next_ancestor
#print axioms same_u26_nine_one_fourteen_upper_ten_next_ancestor
end P196.Research.UpperTenNextAncestor
