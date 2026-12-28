import UpperTenElevenProfile
namespace P196.Research.UpperTenElevenAncestorFilter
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

open P196.Research.UpperTenNextAncestor P196.Research.UpperTenNineReduction P196.Research.UpperTenElevenReduction P196.Research.UpperTenElevenProfile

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


private theorem ten_emission_upper (p k e u : Nat)
    (hp : p ≤ 11) (hk : k ≤ 1) (he : e ≤ 1)
    (back : k = (p + e) / 10) (emit : u = (p + 1) % 10 + (10 + k) % 10) : u ≤ 9 := by
  have normalized : (10 + k) % 10 = k := by omega
  rw [normalized] at emit
  by_cases zero : k = 0
  · have bound := Nat.mod_lt (p + 1) (by decide : 0 < 10)
    omega
  · have one : k = 1 := by omega
    have cases : p = 9 ∨ p = 10 ∨ p = 11 := by omega
    rcases cases with h | h | h <;> rw [h] at emit <;> omega

private theorem sixteen_emission_lower (p k e u : Nat)
    (hLower : 6 ≤ p) (hp : p ≤ 17) (_hk : k ≤ 1) (he : e ≤ 1)
    (back : k = (p + e) / 10) (emit : u = (p + 1) % 10 + (16 + k) % 10) : 6 ≤ u := by
  have normalized : (16 + k) % 10 = 6 + k := by omega
  rw [normalized] at emit
  omega

private theorem zero_cuts_force_eighteen (u t r q a b c : Nat)
    (lower : 6 ≤ u) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (backU : 0 = (u + a) / 10) (backT : 0 = (t + b) / 10) (backR : 0 = (r + c) / 10)
    (emitT : t = (u + 1) % 10 + (u + a) % 10)
    (emitR : r = (t + 1) % 10 + (t + b) % 10)
    (emitQ : q = r % 10 + (r + c) % 10) : q = 18 := by
  have u9 : u = 9 := by
    by_cases h9 : u = 9
    · exact h9
    · have hSmall : u + 1 < 10 := by omega
      have hSmallA : u + a < 10 := by omega
      rw [Nat.mod_eq_of_lt hSmall,Nat.mod_eq_of_lt hSmallA] at emitT
      omega
  have a0 : a = 0 := by omega
  have t9 : t = 9 := by omega
  have b0 : b = 0 := by omega
  have r9 : r = 9 := by omega
  have c0 : c = 0 := by omega
  omega

private theorem bounded_high111_impossible (u t r a b c : Nat)
    (upper : u ≤ 9) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (backU : 1 = (u + a) / 10) (backT : 1 = (t + b) / 10) (backR : 1 = (r + c) / 10)
    (emitT : t = u % 10 + (u + a) % 10)
    (emitR : r = (t + 1) % 10 + (t + b) % 10) : False := by
  have ua : u = 9 ∧ a = 1 := by omega
  have t9 : t = 9 := by omega
  have b1 : b = 1 := by omega
  have r0 : r = 0 := by omega
  omega

private theorem fifteen_profile_fields (u t r q a b c : Nat)
    (h : ElevenZeroProfiles u t r q a b c) (u15 : u = 15) :
    t = 10 ∧ r = 1 ∧ q = 2 ∧ a = 0 ∧ b = 0 ∧ c = 0 := by
  rcases h with h | h | h <;> omega

private theorem nine_profile_fields (u t r q a b c : Nat)
    (h : ElevenZeroProfiles u t r q a b c) (u9 : u = 9) :
    t = 9 ∧ r = 0 ∧ (q = 0 ∨ q = 1) ∧ a = 1 ∧ b = 1 ∧ c = q := by
  rcases h with h | h | h <;> omega


theorem same_ten_one_or_sixteen_seven_next_bounds
    (A P U : Nat → Nat) (V W i : Nat) (hA : Admissible V A) (hP : Admissible W P)
    (hWV : W = V + 1) (hHead : A 0 ≤ 9) (hi : i < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hState : (P i = 10 ∧ Matched A V i 1) ∨ (P i = 16 ∧ Matched A V i 7)) :
    (P i = 10 → U (i + 1) ≤ 9) ∧ (P i = 16 → 6 ≤ U (i + 1)) := by
  rcases hState with ⟨p10,matched⟩ | ⟨p16,matched⟩
  · have room := matched_terminal_room A V i 1 hi hHead hGrowA matched
    have phase := (same_matched_ancestor_phase_step A P V i 1 hA room hGrowA hAP (by decide) matched).2
    have pBound : P (i + 1) ≤ 11 := by
      rcases phase with ⟨base,bound,_matched,sum⟩ | ⟨_lower,sum⟩ | ⟨_upper,sum⟩ <;> omega
    have low1 : carry P (i + 1) = 1 := by
      have bit := row_bit P W i hP (by omega)
      rw [row_low P i,p10]
      omega
    have back : carry P (W - (i + 1)) =
        (P (i + 1) + carry P (W - (i + 2))) / 10 := row_high P W (i + 1) hP (by omega)
    have emit : U (i + 1) = (P (i + 1) + 1) % 10 + (10 + carry P (W - (i + 1))) % 10 := by
      simpa only [hPU (i + 1) (by omega),p10,low1] using row_grow P W i hP (by omega) hGrowP
    have upper := ten_emission_upper (P (i + 1)) (carry P (W - (i + 1)))
      (carry P (W - (i + 2))) (U (i + 1)) pBound
      (row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _))
      (row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)) back emit
    exact ⟨fun _ => upper,fun h16 => False.elim (by omega)⟩
  · have room := matched_terminal_room A V i 7 hi hHead hGrowA matched
    have phase := (same_matched_ancestor_phase_step A P V i 7 hA room hGrowA hAP (by decide) matched).2
    have pBounds : 6 ≤ P (i + 1) ∧ P (i + 1) ≤ 17 := by
      rcases phase with ⟨base,bound,_matched,sum⟩ | ⟨_lower,sum⟩ | ⟨_upper,sum⟩ <;> omega
    have low1 : carry P (i + 1) = 1 := by
      have bit := row_bit P W i hP (by omega)
      rw [row_low P i,p16]
      omega
    have back : carry P (W - (i + 1)) =
        (P (i + 1) + carry P (W - (i + 2))) / 10 := row_high P W (i + 1) hP (by omega)
    have emit : U (i + 1) = (P (i + 1) + 1) % 10 + (16 + carry P (W - (i + 1))) % 10 := by
      simpa only [hPU (i + 1) (by omega),p16,low1] using row_grow P W i hP (by omega) hGrowP
    have lower := sixteen_emission_lower (P (i + 1)) (carry P (W - (i + 1)))
      (carry P (W - (i + 2))) (U (i + 1)) pBounds.1 pBounds.2
      (row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _))
      (row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)) back emit
    exact ⟨fun h10 => False.elim (by omega),fun _ => lower⟩

private theorem same_zero_cuts_low110_force_eighteen
    (U : Nat → Nat) (L i : Nat) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hi : i < L) (hcU : carry U L = 0) (hcT : carry (T U L) L = 0) (hcR : carry (R U L) L = 0)
    (lower : 6 ≤ U i) (lowU : carry U i = 1) (lowT : carry (T U L) i = 1) (lowR : carry (R U L) i = 0)
    (highU : carry U (L - i) = 0) (highT : carry (T U L) (L - i) = 0) (highR : carry (R U L) (L - i) = 0) :
    Q U L i = 18 := by
  have backU : 0 = (U i + carry U (L - (i + 1))) / 10 := by
    simpa only [highU] using row_high U L i hU hi
  have backT : 0 = (T U L i + carry (T U L) (L - (i + 1))) / 10 := by
    simpa only [highT] using row_high (T U L) L i hT hi
  have backR : 0 = (R U L i + carry (R U L) (L - (i + 1))) / 10 := by
    simpa only [highR] using row_high (R U L) L i hR hi
  have emitT : T U L i = (U i + 1) % 10 + (U i + carry U (L - (i + 1))) % 10 := by
    simpa only [T,lowU] using row_ng U L i hU hi hcU
  have emitR : R U L i = (T U L i + 1) % 10 + (T U L i + carry (T U L) (L - (i + 1))) % 10 := by
    simpa only [R,lowT] using row_ng (T U L) L i hT hi hcT
  have emitQ : Q U L i = R U L i % 10 + (R U L i + carry (R U L) (L - (i + 1))) % 10 := by
    simpa only [Q,lowR,Nat.add_zero] using row_ng (R U L) L i hR hi hcR
  exact zero_cuts_force_eighteen (U i) (T U L i) (R U L i) (Q U L i)
    (carry U (L - (i + 1))) (carry (T U L) (L - (i + 1))) (carry (R U L) (L - (i + 1)))
    lower (row_bit U L (L - (i + 1)) hU (Nat.sub_le _ _))
    (row_bit (T U L) L (L - (i + 1)) hT (Nat.sub_le _ _))
    (row_bit (R U L) L (L - (i + 1)) hR (Nat.sub_le _ _)) backU backT backR emitT emitR emitQ

private theorem same_bounded_high111_low01_impossible
    (U : Nat → Nat) (L i : Nat) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hi : i < L) (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (upper : U i ≤ 9) (lowU : carry U i = 0) (lowT : carry (T U L) i = 1)
    (highU : carry U (L - i) = 1) (highT : carry (T U L) (L - i) = 1) (highR : carry (R U L) (L - i) = 1) :
    False := by
  have backU : 1 = (U i + carry U (L - (i + 1))) / 10 := by
    simpa only [highU] using row_high U L i hU hi
  have backT : 1 = (T U L i + carry (T U L) (L - (i + 1))) / 10 := by
    simpa only [highT] using row_high (T U L) L i hT hi
  have backR : 1 = (R U L i + carry (R U L) (L - (i + 1))) / 10 := by
    simpa only [highR] using row_high (R U L) L i hR hi
  have emitT : T U L i = U i % 10 + (U i + carry U (L - (i + 1))) % 10 := by
    simpa only [T,lowU,Nat.add_zero] using row_ng U L i hU hi hcU
  have emitR : R U L i = (T U L i + 1) % 10 + (T U L i + carry (T U L) (L - (i + 1))) % 10 := by
    simpa only [R,lowT] using row_ng (T U L) L i hT hi hcT
  exact bounded_high111_impossible (U i) (T U L i) (R U L i)
    (carry U (L - (i + 1))) (carry (T U L) (L - (i + 1))) (carry (R U L) (L - (i + 1)))
    upper (row_bit U L (L - (i + 1)) hU (Nat.sub_le _ _))
    (row_bit (T U L) L (L - (i + 1)) hT (Nat.sub_le _ _))
    (row_bit (R U L) L (L - (i + 1)) hR (Nat.sub_le _ _)) backU backT backR emitT emitR

private theorem future_two_two_excludes_eighteen
    (q : Nat → Nat) (L i : Nat) (hq : Admissible L q)
    (hB : Admissible (L + 1) (nextColumns q L)) (hi : i + 1 < L)
    (hg : carry q L = 1) (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (q2 : q i = 2) (b2 : nextColumns q L i = 2) : q (i + 1) ≠ 18 := by
  intro q18
  let B := nextColumns q L
  have low0 : carry q (i + 1) = 0 := by
    have bit := row_bit q L i hq (by omega)
    rw [row_low q i,q2]
    omega
  have high1 : carry q (L - (i + 1)) = 1 := by
    have he := row_high q L (i + 1) hq hi
    simp only [Nat.add_assoc,Nat.reduceAdd] at he
    rw [q18] at he
    have bit := row_bit q L (L - (i + 2)) hq (Nat.sub_le _ _)
    omega
  have b11 : B (i + 1) = 11 := by
    simpa only [B,q2,q18,low0,high1,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using row_grow q L i hq hi hg
  have compatible := P196.Actual196NongrowthAdjacency.two_nongrowth_profile_adjacent B (L + 1)
    hB.2.2.1 hB.2.2.2.1 hB0 hC0 hsmall i (by omega)
  have bad : ¬ P196.Actual196NongrowthAdjacency.Compatible 2 11 := by decide
  exact bad (by simpa only [B,b2,b11] using compatible)


theorem same_u26_nine_one_fourteen_upper_ten_eleven_ancestor_filter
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
    ((((((((((((P 25 = 2 ∧ 31 ≤ V ∧ 33 ≤ L ∧ P 28 = 9 ∧ P 29 = 4 ∧ Matched A V 29 0 ∧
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
     (U 32 = 16 ∧ (Q U L 32 = 10 ∨ Q U L 32 = 11)))) := by
  have previous := same_u26_nine_one_fourteen_upper_ten_eleven_profile A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne hFourteen
  refine ⟨previous,?_⟩
  intro pTen qEleven
  have qHigh : 9 ≤ Q U L 30 := by simpa only [qEleven] using (by decide : 9 ≤ 11)
  obtain ⟨_pl,_pu,_ul,_uu,lowU32,lowT32,lowR32,_ports,_values,_positive,_lower⟩ := previous.1.1.1.2 pTen qHigh
  obtain ⟨q31,_not17,_not18,_n3,_n8,_n9,_n12,_n17,_n18,ancestorCases⟩ := previous.1.2 pTen qEleven
  obtain ⟨_bBound,_lowB,_lowC,_backB,_backC,_qValues,profile⟩ := previous.2 pTen qEleven
  have rooms : 32 < V ∧ 34 < L := by
    rcases (previous.1.1.1.1.1.2 pTen).2.2.2 with
      ⟨_a,_p,_u,_backA,_lowA,_backP,_lowP,v34,l36⟩ |
      ⟨_a,_eq,_eq2,_backP,_match,_lowP,vRoom,lRoom⟩
    · exact ⟨Nat.lt_of_lt_of_le (by decide : 32 < 34) v34,
        Nat.lt_of_lt_of_le (by decide : 34 < 36) l36⟩
    · exact ⟨vRoom,lRoom⟩
  have room33 : 33 < L := Nat.lt_trans (by decide : 33 < 34) rooms.2
  have not15 : U 32 ≠ 15 := by
    intro u15
    have port : P 32 = 16 ∧ Matched A V 32 7 := by
      rcases ancestorCases with h | h | h | h | h
      · have contradiction : 15 = 9 := u15.symm.trans h.1; omega
      · have contradiction : 15 = 14 := u15.symm.trans h.1; omega
      · exact ⟨h.2.1,h.2.2.1⟩
      · have contradiction : 15 = 16 := u15.symm.trans h.1; omega
      · have contradiction : 15 = 16 := u15.symm.trans h.1; omega
    obtain ⟨t10,r1,q2,uh0,th0,rh0⟩ := fifteen_profile_fields (U 32) (T U L 32) (R U L 32) (Q U L 32)
      (carry U (L - 33)) (carry (T U L) (L - 33)) (carry (R U L) (L - 33)) profile u15
    have bounds := same_ten_one_or_sixteen_seven_next_bounds A P U V W 32 hA hP hWV
      (Nat.le_of_eq hA0) rooms.1 hGrowA hGrowP hAP hPU (Or.inr port)
    have lowU33 : carry U 33 = 1 := by rw [row_low U 32,u15,lowU32]
    have lowT33 : carry (T U L) 33 = 1 := by rw [row_low (T U L) 32,t10,lowT32]
    have lowR33 : carry (R U L) 33 = 0 := by rw [row_low (R U L) 32,r1,lowR32]
    have q18 := same_zero_cuts_low110_force_eighteen U L 33 hU hT hR room33 hcU hcT hcR
      (bounds.2 port.1) lowU33 lowT33 lowR33 uh0 th0 rh0
    have qLow : carry (Q U L) 32 = 0 := by
      have bit := row_bit (Q U L) L 31 hQ (by omega)
      rw [row_low (Q U L) 31,q31]
      omega
    have qBack : carry (Q U L) (L - 32) = 0 := by
      have he := row_high (Q U L) L 32 hQ (by omega)
      simp only [Nat.reduceAdd] at he
      rw [q2] at he
      have bit := row_bit (Q U L) L (L - 33) hQ (Nat.sub_le _ _)
      omega
    have b2 : nextColumns (Q U L) L 32 = 2 := by
      simpa only [q31,q2,qLow,qBack,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using
        row_grow (Q U L) L 31 hQ (by omega) hcQ
    exact future_two_two_excludes_eighteen (Q U L) L 32 hQ hB room33 hcQ hcB hcC hsmall q2 b2 q18
  have nineZero : U 32 = 9 → Q U L 32 = 0 := by
    intro u9
    have port : P 32 = 10 ∧ Matched A V 32 1 := by
      rcases ancestorCases with h | h | h | h | h
      · exact ⟨h.2.1,h.2.2.1⟩
      · have contradiction : 9 = 14 := u9.symm.trans h.1; omega
      · have contradiction : 9 = 15 := u9.symm.trans h.1; omega
      · have contradiction : 9 = 16 := u9.symm.trans h.1; omega
      · have contradiction : 9 = 16 := u9.symm.trans h.1; omega
    obtain ⟨t9,_r0,qCases,uh1,th1,rhEq⟩ := nine_profile_fields (U 32) (T U L 32) (R U L 32) (Q U L 32)
      (carry U (L - 33)) (carry (T U L) (L - 33)) (carry (R U L) (L - 33)) profile u9
    rcases qCases with q0 | q1
    · exact q0
    · have bounds := same_ten_one_or_sixteen_seven_next_bounds A P U V W 32 hA hP hWV
        (Nat.le_of_eq hA0) rooms.1 hGrowA hGrowP hAP hPU (Or.inl port)
      have lowU33 : carry U 33 = 0 := by rw [row_low U 32,u9,lowU32]
      have lowT33 : carry (T U L) 33 = 1 := by rw [row_low (T U L) 32,t9,lowT32]
      exact False.elim (same_bounded_high111_low01_impossible U L 33 hU hT hR room33 hcU hcT
        (bounds.1 port.1) lowU33 lowT33 uh1 th1 (rhEq.trans q1))
  have notQ2 : Q U L 32 ≠ 2 := by
    intro q2
    rcases profile with h | h | h
    · have qCases := h.2.2.2.1; omega
    · exact not15 h.1
    · have qCases := h.2.2.2.1; omega
  refine ⟨not15,notQ2,nineZero,?_⟩
  rcases profile with h | h | h
  · rcases h.1 with u9 | u14
    · exact Or.inl ⟨u9,nineZero u9⟩
    · exact Or.inr (Or.inl ⟨u14,h.2.2.2.1⟩)
  · exact False.elim (not15 h.1)
  · exact Or.inr (Or.inr ⟨h.1,h.2.2.2.1⟩)


#print axioms same_ten_one_or_sixteen_seven_next_bounds
#print axioms same_u26_nine_one_fourteen_upper_ten_eleven_ancestor_filter
end P196.Research.UpperTenElevenAncestorFilter
