import UpperTenNextAncestor
import P196.Actual196NongrowthAdjacency.Profiles
namespace P196.Research.UpperTenNineReduction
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

open P196.Research.UpperTenNextAncestor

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


private theorem eighteen_bad_next_emission (q e b : Nat)
    (bad : q = 4 ∨ q = 13 ∨ q = 18) (he : e ≤ 1)
    (emit : b = (q + 1) % 10 + (18 + (q + e) / 10) % 10) : b = 13 ∨ b = 18 := by
  have cases : e = 0 ∨ e = 1 := by omega
  rcases bad with rfl | rfl | rfl <;> rcases cases with rfl | rfl <;> subst b <;> decide

private theorem three_support_forces_eighteen (u t r q a b c : Nat)
    (bad : u = 9 ∨ u = 12 ∨ u = 14) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (backU : 1 = (u + a) / 10) (backT : 0 = (t + b) / 10) (backR : 0 = (r + c) / 10)
    (emitT : t = u % 10 + (u + a) % 10)
    (emitR : r = (t + 1) % 10 + (t + b) % 10)
    (emitQ : q = r % 10 + (r + c) % 10) : q = 18 := by
  have ac : a = 0 ∨ a = 1 := by omega
  have bc : b = 0 ∨ b = 1 := by omega
  have cc : c = 0 ∨ c = 1 := by omega
  rcases bad with rfl | rfl | rfl <;> rcases ac with rfl | rfl <;>
    rcases bc with rfl | rfl <;> rcases cc with rfl | rfl <;>
    subst t r q <;> first | decide | omega

private theorem nine_profile_bits (q t r z a b c : Nat)
    (profiles : UpperFiveHighProfiles q t r z a b c) (q9 : q = 9) :
    z = 18 ∧ b = 0 ∧ c = 0 := by
  rcases profiles with h | h | h <;> omega

private theorem nine_values_other (q z u : Nat)
    (values : UpperTenNextValues q z u) (q9 : q = 9) (notTwo : ¬ (u = 10 ∨ u = 11)) :
    u = 9 ∨ u = 12 ∨ u = 14 := by
  rcases values with h | h | h | h <;> omega

theorem future_eighteen_excludes_four_thirteen_eighteen
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L + 1) (nextColumns q L))
    (hi : i + 1 < L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (hqi : q i = 18) : q (i + 1) ≠ 4 ∧ q (i + 1) ≠ 13 ∧ q (i + 1) ≠ 18 := by
  let B := nextColumns q L
  change Admissible (L + 1) B at hB
  change carry B (L + 1) = 0 at hB0
  change carry (nextColumns B (L + 1)) (L + 1) = 0 at hC0
  change ∀ j, j < L + 1 → nextColumns (nextColumns B (L + 1)) (L + 1) j ≤ 9 at hsmall
  have ql : carry q (i + 1) = 1 := by
    have bit := row_bit q L i hq (by omega)
    rw [row_low q i,hqi]
    omega
  have compatibility := P196.Actual196NongrowthAdjacency.two_nongrowth_profile_adjacent B (L + 1)
    hB.2.2.1 hB.2.2.2.1 hB0 hC0 hsmall i (Nat.lt.step hi)
  have allowed : B (i + 1) % 5 ≠ 3 := compatibility.2.2.2.1
  have impossible (bad : q (i + 1) = 4 ∨ q (i + 1) = 13 ∨ q (i + 1) = 18) : False := by
    have back : carry q (L - (i + 1)) =
        (q (i + 1) + carry q (L - (i + 2))) / 10 := row_high q L (i + 1) hq hi
    have emit : B (i + 1) = (q (i + 1) + 1) % 10 +
        (18 + (q (i + 1) + carry q (L - (i + 2))) / 10) % 10 := by
      simpa only [B,ql,hqi,back] using row_grow q L i hq hi hg
    have badB := eighteen_bad_next_emission (q (i + 1)) (carry q (L - (i + 2)))
      (B (i + 1)) bad (row_bit q L (L - (i + 2)) hq (Nat.sub_le _ _)) emit
    rcases badB with b13 | b18
    · exact allowed (by rw [b13])
    · exact allowed (by rw [b18])
  exact ⟨fun h => impossible (Or.inl h),fun h => impossible (Or.inr (Or.inl h)),
    fun h => impossible (Or.inr (Or.inr h))⟩

private theorem same_one_zero_zero_three_forces_eighteen
    (U : Nat → Nat) (L i : Nat)
    (hU : Admissible L U) (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hi : i < L) (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (bad : U i = 9 ∨ U i = 12 ∨ U i = 14)
    (hUl : carry U i = 0) (hTl : carry (T U L) i = 1) (hRl : carry (R U L) i = 0)
    (hUh : carry U (L - i) = 1) (hTh : carry (T U L) (L - i) = 0)
    (hRh : carry (R U L) (L - i) = 0) : Q U L i = 18 := by
  have backU : 1 = (U i + carry U (L - (i + 1))) / 10 := by
    simpa only [hUh] using row_high U L i hU hi
  have backT : 0 = (T U L i + carry (T U L) (L - (i + 1))) / 10 := by
    simpa only [hTh] using row_high (T U L) L i hT hi
  have backR : 0 = (R U L i + carry (R U L) (L - (i + 1))) / 10 := by
    simpa only [hRh] using row_high (R U L) L i hR hi
  have emitT : T U L i = U i % 10 + (U i + carry U (L - (i + 1))) % 10 := by
    simpa only [T,hUl,Nat.add_zero] using row_ng U L i hU hi hcU
  have emitR : R U L i = (T U L i + 1) % 10 +
      (T U L i + carry (T U L) (L - (i + 1))) % 10 := by
    simpa only [R,hTl] using row_ng (T U L) L i hT hi hcT
  have emitQ : Q U L i = R U L i % 10 + (R U L i + carry (R U L) (L - (i + 1))) % 10 := by
    simpa only [Q,hRl,Nat.add_zero] using row_ng (R U L) L i hR hi hcR
  exact three_support_forces_eighteen (U i) (T U L i) (R U L i) (Q U L i)
    (carry U (L - (i + 1))) (carry (T U L) (L - (i + 1))) (carry (R U L) (L - (i + 1)))
    bad (row_bit U L (L - (i + 1)) hU (Nat.sub_le _ _))
    (row_bit (T U L) L (L - (i + 1)) hT (Nat.sub_le _ _))
    (row_bit (R U L) L (L - (i + 1)) hR (Nat.sub_le _ _)) backU backT backR emitT emitR emitQ

theorem same_u26_nine_one_fourteen_upper_ten_nine_reduction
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
    (((((((((P 25 = 2 ∧ 31 ≤ V ∧ 33 ≤ L ∧ P 28 = 9 ∧ P 29 = 4 ∧ Matched A V 29 0 ∧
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
     (U 32 = 11 ∧ P 32 = 12 ∧ Matched A V 32 3))) := by
  have previous := same_u26_nine_one_fourteen_upper_ten_next_ancestor A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne hFourteen
  refine ⟨previous,?_⟩
  intro pTen qNine
  have qHigh : 9 ≤ Q U L 30 := Nat.le_of_eq qNine.symm
  obtain ⟨_pl,_pu,_ul,_uu,lowU32,lowT32,lowR32,_ports,values,positive,_lower⟩ := previous.2 pTen qHigh
  obtain ⟨relation,matched,_backP,_lowP,_v34,l36⟩ := positive (Or.inl qNine)
  obtain ⟨_q29,_u30,_rows,_lowU31,_lowT31,_lowR31,_small,high⟩ := previous.1.2 pTen
  obtain ⟨_u31,_a31,_p31,_match31,_lowP32,highU32,profiles⟩ := high qHigh
  obtain ⟨q31,highT32,highR32⟩ := nine_profile_bits (Q U L 30) (T U L 31) (R U L 31)
    (Q U L 31) (carry U (L - 32)) (carry (T U L) (L - 32)) (carry (R U L) (L - 32)) profiles qNine
  have room : 32 < L := Nat.lt_of_lt_of_le (by decide : 32 < 36) l36
  have exclusions := future_eighteen_excludes_four_thirteen_eighteen (Q U L) L 31 hQ hB room hcQ hcB hcC hsmall q31
  simp only [Nat.reduceAdd] at exclusions
  have two : U 32 = 10 ∨ U 32 = 11 := by
    by_cases good : U 32 = 10 ∨ U 32 = 11
    · exact good
    · have bad := nine_values_other (Q U L 30) (Q U L 31) (U 32) values qNine good
      have forbidden := same_one_zero_zero_three_forces_eighteen U L 32 hU hT hR room hcU hcT hcR
        bad lowU32 lowT32 lowR32 highU32 highT32 highR32
      exact False.elim (exclusions.2.2 forbidden)
  refine ⟨exclusions.1,exclusions.2.1,exclusions.2.2,?_⟩
  rcases two with u10 | u11
  · refine Or.inl ⟨u10,?_,?_⟩
    · simpa only [u10,Nat.reduceAdd] using relation
    · simpa only [u10,Nat.reduceSub] using matched
  · refine Or.inr ⟨u11,?_,?_⟩
    · simpa only [u11,Nat.reduceAdd] using relation
    · simpa only [u11,Nat.reduceSub] using matched

#print axioms future_eighteen_excludes_four_thirteen_eighteen
#print axioms same_u26_nine_one_fourteen_upper_ten_nine_reduction
end P196.Research.UpperTenNineReduction
