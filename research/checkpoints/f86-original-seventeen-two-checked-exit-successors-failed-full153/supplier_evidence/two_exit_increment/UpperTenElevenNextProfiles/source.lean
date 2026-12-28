import UpperTenElevenAncestorFilter
namespace P196.Research.UpperTenElevenNextProfiles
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


private theorem fifteen_emission_upper (p k e u : Nat)
    (hp : p ≤ 16) (hk : k ≤ 1) (he : e ≤ 1)
    (back : k = (p + e) / 10) (emit : u = (p + 1) % 10 + (15 + k) % 10) : u ≤ 14 := by
  have norm : (15 + k) % 10 = 5 + k := by omega
  rw [norm] at emit
  by_cases zero : k = 0
  · have bound := Nat.mod_lt (p + 1) (by decide : 0 < 10)
    omega
  · have one : k = 1 := by omega
    have lower : 9 ≤ p := by omega
    have small : (p + 1) % 10 ≤ 7 := by omega
    omega

private theorem seventeen_emission_lower (p k u : Nat) (hk : k ≤ 1)
    (emit : u = (p + 1) % 10 + (17 + k) % 10) : 7 ≤ u := by
  have norm : (17 + k) % 10 = 7 + k := by omega
  rw [norm] at emit
  omega

private theorem nine_upper_profile (u t r q a b c : Nat)
    (upper : u ≤ 9) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (backU : 1 = (u + a) / 10) (backT : 1 = (t + b) / 10) (_backR : 0 = (r + c) / 10)
    (emitT : t = u % 10 + (u + a) % 10)
    (emitR : r = (t + 1) % 10 + (t + b) % 10)
    (emitQ : q = r % 10 + (r + c) % 10) :
    u = 9 ∧ t = 9 ∧ r = 0 ∧ (q = 0 ∨ q = 1) ∧ a = 1 ∧ b = 1 ∧ c = q := by
  have ua : u = 9 ∧ a = 1 := by
    clear backT _backR emitT emitR emitQ hb hc
    omega
  obtain ⟨u9,a1⟩ := ua
  subst u
  subst a
  have t9 : t = 9 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using emitT
  subst t
  have b1 : b = 1 := by
    clear backU _backR emitR emitQ ha hc
    omega
  subst b
  have r0 : r = 0 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using emitR
  subst r
  omega

private theorem fourteen_input_from_two_high_cuts (u t a b : Nat)
    (upper : u ≤ 14) (ha : a ≤ 1) (hb : b ≤ 1)
    (backU : 1 = (u + a) / 10) (backT : 1 = (t + b) / 10)
    (emitT : t = (u + 1) % 10 + (u + a) % 10) : u = 14 := by
  have range : u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 ∨ u = 13 ∨ u = 14 := by
    clear backT emitT hb
    omega
  have bits : a = 0 ∨ a = 1 := by omega
  rcases range with h | h | h | h | h | h
  all_goals
    subst u
    rcases bits with h | h
    all_goals
      subst a
      simp only [Nat.reduceAdd,Nat.reduceMod] at emitT backU
      omega

private theorem fourteen_upper_profile (u t r q d a b c : Nat)
    (upper : u ≤ 14) (_hd : d ≤ 1) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (backU : 1 = (u + a) / 10) (backT : 1 = (t + b) / 10) (backR : d = (r + c) / 10)
    (emitT : t = (u + 1) % 10 + (u + a) % 10)
    (emitR : r = (t + 1) % 10 + (t + b) % 10)
    (emitQ : q = r % 10 + (r + c) % 10) :
    u = 14 ∧ d = 0 ∧
    ((t = 9 ∧ r = 0 ∧ (q = 0 ∨ q = 1) ∧ a = 0 ∧ b = 1 ∧ c = q) ∨
     (t = 10 ∧ r = 1 ∧ (q = 2 ∨ q = 3) ∧ a = 1 ∧ b = 0 ∧ c + 2 = q) ∨
     (t = 10 ∧ r = 2 ∧ (q = 4 ∨ q = 5) ∧ a = 1 ∧ b = 1 ∧ c + 4 = q)) := by
  have u14 := fourteen_input_from_two_high_cuts u t a b upper ha hb backU backT emitT
  subst u
  have tf : t = 9 + a := by
    clear backU backT backR emitR emitQ _hd hb hc
    omega
  have aCases : a = 0 ∨ a = 1 := by
    clear upper _hd hb hc backU backT backR emitT emitR emitQ tf
    omega
  rcases aCases with a0 | a1
  · subst a
    have t9 : t = 9 := by simpa only [Nat.add_zero] using tf
    subst t
    have b1 : b = 1 := by
      clear backR emitR emitQ _hd hc
      omega
    subst b
    have r0 : r = 0 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using emitR
    subst r
    refine ⟨rfl,by omega,Or.inl ?_⟩
    omega
  · subst a
    have t10 : t = 10 := by simpa only [Nat.reduceAdd] using tf
    subst t
    have bCases : b = 0 ∨ b = 1 := by
      clear upper _hd ha hc backU backT backR emitR emitQ tf
      omega
    rcases bCases with b0 | b1
    · subst b
      have r1 : r = 1 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using emitR
      subst r
      refine ⟨rfl,by omega,Or.inr (Or.inl ?_)⟩
      omega
    · subst b
      have r2 : r = 2 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using emitR
      subst r
      refine ⟨rfl,by omega,Or.inr (Or.inr ?_)⟩
      omega

private theorem seven_lower_profile (u t r q d a b c : Nat)
    (lower : 7 ≤ u) (_hd : d ≤ 1) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (backU : 0 = (u + a) / 10) (backT : 0 = (t + b) / 10) (backR : d = (r + c) / 10)
    (emitT : t = (u + 1) % 10 + (u + a) % 10)
    (emitR : r = (t + 1) % 10 + (t + b) % 10)
    (emitQ : q = r % 10 + (r + c) % 10) :
    u = 9 ∧ t = 9 ∧ r = 9 ∧ a = 0 ∧ b = 0 ∧ c = d ∧
    (d = 0 → q = 18) ∧ (d = 1 → q = 9) := by
  have u9 : u = 9 := by
    clear _hd hc backR emitR emitQ
    by_cases nine : u = 9
    · exact nine
    · have first : u + 1 < 10 := by
        clear backT emitT hb
        omega
      have second : u + a < 10 := by
        clear backT emitT hb
        omega
      rw [Nat.mod_eq_of_lt first,Nat.mod_eq_of_lt second] at emitT
      omega
  subst u
  have a0 : a = 0 := by
    clear _hd hb hc backT backR emitT emitR emitQ
    omega
  subst a
  have t9 : t = 9 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using emitT
  subst t
  have b0 : b = 0 := by
    clear _hd hc backU backR emitR emitQ
    omega
  subst b
  have r9 : r = 9 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using emitR
  subst r
  omega

private theorem modulo_below_twenty (n : Nat) (bound : n < 20) :
    (n < 10 ∧ n % 10 = n) ∨ (10 ≤ n ∧ n % 10 = n - 10) := by
  by_cases small : n < 10
  · exact Or.inl ⟨small,Nat.mod_eq_of_lt small⟩
  · have lower : 10 ≤ n := by omega
    have residual : n - 10 < 10 := by omega
    exact Or.inr ⟨lower,by rw [Nat.mod_eq_sub_mod lower,Nat.mod_eq_of_lt residual]⟩

private theorem ten_nine_forces_eight (p k e : Nat)
    (hp : p ≤ 11) (hk : k ≤ 1) (he : e ≤ 1)
    (back : k = (p + e) / 10)
    (emit : 9 = (p + 1) % 10 + (10 + k) % 10) : p = 8 := by
  have quotientBounds : 10 * k ≤ p + e ∧ p + e < 10 * (k + 1) := by omega
  clear back
  have norm : (10 + k) % 10 = k := by omega
  rw [norm] at emit
  rcases modulo_below_twenty (p + 1) (by omega) with ⟨_small,residual⟩ | ⟨_large,residual⟩
  all_goals rw [residual] at emit; omega

private theorem fifteen_fourteen_forces_eight (p k e : Nat)
    (hp : p ≤ 16) (hk : k ≤ 1) (he : e ≤ 1)
    (back : k = (p + e) / 10)
    (emit : 14 = (p + 1) % 10 + (15 + k) % 10) : p = 8 := by
  have quotientBounds : 10 * k ≤ p + e ∧ p + e < 10 * (k + 1) := by omega
  clear back
  have norm : (15 + k) % 10 = 5 + k := by omega
  rw [norm] at emit
  rcases modulo_below_twenty (p + 1) (by omega) with ⟨_small,residual⟩ | ⟨_large,residual⟩
  all_goals rw [residual] at emit; omega

private theorem seventeen_nine_forces_ten (p k e : Nat)
    (lower : 7 ≤ p) (hp : p ≤ 18) (hk : k ≤ 1) (he : e ≤ 1)
    (back : k = (p + e) / 10)
    (emit : 9 = (p + 1) % 10 + (17 + k) % 10) : p = 10 := by
  have quotientBounds : 10 * k ≤ p + e ∧ p + e < 10 * (k + 1) := by omega
  clear back
  have norm : (17 + k) % 10 = 7 + k := by omega
  rw [norm] at emit
  rcases modulo_below_twenty (p + 1) (by omega) with ⟨_small,residual⟩ | ⟨_large,residual⟩
  all_goals rw [residual] at emit; omega

private theorem eight_nine_forces_ten (p k e : Nat)
    (lower : 9 ≤ p) (hp : p ≤ 18) (hk : k ≤ 1) (he : e ≤ 1)
    (back : k = (p + e) / 10)
    (emit : 9 = p % 10 + (8 + k) % 10) : p = 10 := by
  have quotientBounds : 10 * k ≤ p + e ∧ p + e < 10 * (k + 1) := by omega
  clear back
  have small : 8 + k < 10 := by omega
  rw [Nat.mod_eq_of_lt small] at emit
  rcases modulo_below_twenty p (by omega) with ⟨_small,residual⟩ | ⟨_large,residual⟩
  all_goals rw [residual] at emit; omega

private theorem profile_nine_fields (u t r q a b c : Nat)
    (h : ElevenZeroProfiles u t r q a b c) (u9 : u = 9) (q0 : q = 0) :
    t = 9 ∧ r = 0 ∧ a = 1 ∧ b = 1 ∧ c = 0 := by
  rcases h with h | h | h <;> omega

private theorem profile_fourteen_fields (u t r q a b c : Nat)
    (h : ElevenZeroProfiles u t r q a b c) (u14 : u = 14) :
    t = 9 ∧ r = 0 ∧ (q = 0 ∨ q = 1) ∧ a = 1 ∧ b = 1 ∧ c = q := by
  rcases h with h | h | h <;> omega

private theorem profile_sixteen_fields (u t r q a b c : Nat)
    (h : ElevenZeroProfiles u t r q a b c) (u16 : u = 16) :
    t = 12 ∧ r = 5 ∧ (q = 10 ∨ q = 11) ∧ a = 0 ∧ b = 0 ∧ c = q - 10 := by
  rcases h with h | h | h <;> omega

private theorem offset_value (p offset base : Nat) (sum : p = offset + base) :
    base = p - offset := by omega

private theorem ten_low_carry (c : Nat) (hc : c ≤ 1) : (10 + c) / 10 = 1 := by omega

private theorem eight_emission_lower (p k u : Nat) (hk : k ≤ 1)
    (emit : u = p % 10 + (8 + k) % 10) : 7 ≤ u := by
  have small : 8 + k < 10 := by omega
  rw [Nat.mod_eq_of_lt small] at emit
  omega


theorem same_fifteen_six_or_seventeen_eight_next_bounds
    (A P U : Nat → Nat) (V W i : Nat) (hA : Admissible V A) (hP : Admissible W P)
    (hWV : W = V + 1) (hHead : A 0 ≤ 9) (hi : i < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hState : (P i = 15 ∧ Matched A V i 6) ∨ (P i = 17 ∧ Matched A V i 8)) :
    (P i = 15 → U (i + 1) ≤ 14) ∧ (P i = 17 → 7 ≤ U (i + 1)) := by
  rcases hState with ⟨p15,matched⟩ | ⟨p17,_matched⟩
  · have room := matched_terminal_room A V i 6 hi hHead hGrowA matched
    have phase := (same_matched_ancestor_phase_step A P V i 6 hA room hGrowA hAP (by decide) matched).2
    have pBound : P (i + 1) ≤ 16 := by
      rcases phase with ⟨base,bound,_matched,sum⟩ | ⟨_lower,sum⟩ | ⟨_upper,sum⟩ <;> omega
    have low1 : carry P (i + 1) = 1 := by
      have bit := row_bit P W i hP (by omega)
      rw [row_low P i,p15]
      omega
    have back : carry P (W - (i + 1)) =
        (P (i + 1) + carry P (W - (i + 2))) / 10 := row_high P W (i + 1) hP (by omega)
    have emit : U (i + 1) = (P (i + 1) + 1) % 10 + (15 + carry P (W - (i + 1))) % 10 := by
      simpa only [hPU (i + 1) (by omega),p15,low1] using row_grow P W i hP (by omega) hGrowP
    have upper := fifteen_emission_upper (P (i + 1)) (carry P (W - (i + 1)))
      (carry P (W - (i + 2))) (U (i + 1)) pBound
      (row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _))
      (row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)) back emit
    exact ⟨fun _ => upper,fun h17 => False.elim (by omega)⟩
  · have low1 : carry P (i + 1) = 1 := by
      have bit := row_bit P W i hP (by omega)
      rw [row_low P i,p17]
      omega
    have emit : U (i + 1) = (P (i + 1) + 1) % 10 + (17 + carry P (W - (i + 1))) % 10 := by
      simpa only [hPU (i + 1) (by omega),p17,low1] using row_grow P W i hP (by omega) hGrowP
    have lower := seventeen_emission_lower (P (i + 1)) (carry P (W - (i + 1))) (U (i + 1))
      (row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)) emit
    exact ⟨fun h15 => False.elim (by omega),fun _ => lower⟩

private theorem matched_next_numeric_bounds (A P : Nat → Nat) (V i base : Nat)
    (hA : Admissible V A) (room : i + 1 < V) (grow : carry A V = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hBase : base ≤ 9) (matched : Matched A V i base) :
    base - 1 ≤ P (i + 1) ∧ P (i + 1) ≤ base + 10 := by
  have phase := (same_matched_ancestor_phase_step A P V i base hA room grow hAP hBase matched).2
  rcases phase with ⟨next,bound,_match,sum⟩ | ⟨_lower,sum⟩ | ⟨_upper,sum⟩ <;> omega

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

private theorem actual_row_equations (U : Nat → Nat) (L i : Nat)
    (hU : Admissible L U) (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hi : i < L) (hcU : carry U L = 0) (hcT : carry (T U L) L = 0) (hcR : carry (R U L) L = 0) :
    carry U (L - (i + 1)) ≤ 1 ∧ carry (T U L) (L - (i + 1)) ≤ 1 ∧ carry (R U L) (L - (i + 1)) ≤ 1 ∧
    carry U (L - i) = (U i + carry U (L - (i + 1))) / 10 ∧
    carry (T U L) (L - i) = (T U L i + carry (T U L) (L - (i + 1))) / 10 ∧
    carry (R U L) (L - i) = (R U L i + carry (R U L) (L - (i + 1))) / 10 ∧
    T U L i = (U i + carry U i) % 10 + (U i + carry U (L - (i + 1))) % 10 ∧
    R U L i = (T U L i + carry (T U L) i) % 10 + (T U L i + carry (T U L) (L - (i + 1))) % 10 ∧
    Q U L i = (R U L i + carry (R U L) i) % 10 + (R U L i + carry (R U L) (L - (i + 1))) % 10 := by
  exact ⟨row_bit U L (L - (i + 1)) hU (Nat.sub_le _ _),
    row_bit (T U L) L (L - (i + 1)) hT (Nat.sub_le _ _),
    row_bit (R U L) L (L - (i + 1)) hR (Nat.sub_le _ _),
    row_high U L i hU hi,row_high (T U L) L i hT hi,row_high (R U L) L i hR hi,
    row_ng U L i hU hi hcU,row_ng (T U L) L i hT hi hcT,row_ng (R U L) L i hR hi hcR⟩

private theorem lower_ancestor_next_lower_including_boundary
    (A P : Nat → Nat) (V W i : Nat) (hA : Admissible V A) (hP : Admissible W P)
    (hWV : W = V + 1) (hHead : A 0 = 9) (hi : i < V)
    (hg : carry A V = 1) (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (lower : LowerMismatch A V i) :
    9 ≤ P (i + 1) ∧
    (P (i + 1) = 10 → ((i + 1 < V ∧ Matched A V (i + 1) 0) ∨ i + 1 = V)) := by
  by_cases room : i + 1 < V
  · have phase := same_lower_ancestor_phase_step A P V i hA room hg hAP lower
    rcases phase.2 with ⟨base,bound,matched,sum⟩ | ⟨_lower,sum,_back⟩
    · refine ⟨by omega,?_⟩
      intro p10
      have b0 : base = 0 := by omega
      exact Or.inl ⟨room,by simpa only [b0] using matched⟩
    · exact ⟨by omega,fun p10 => False.elim (by omega)⟩
  · have edge : i + 1 = V := by omega
    have firstCarry : carry A 1 = 0 := by simp only [carry,hHead,Nat.add_zero]
    have first : P 0 = 10 := by
      have emit := next_column_overflow_outer A V hA.1 hg
      rw [hAP 0 (by omega),firstCarry,hHead] at emit
      omega
    have mirror := hP.2.2.2.1 (i + 1) (by omega)
    have index : W - 1 - (i + 1) = 0 := by omega
    rw [index,first] at mirror
    exact ⟨by omega,fun _ => Or.inr edge⟩

private theorem future_zero_excludes_three
    (q : Nat → Nat) (L i : Nat) (hq : Admissible L q)
    (hB : Admissible (L + 1) (nextColumns q L)) (hi : i + 1 < L)
    (hg : carry q L = 1) (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (q0 : q i = 0) : q (i + 1) ≠ 3 := by
  intro q3
  let B := nextColumns q L
  have low0 : carry q (i + 1) = 0 := by
    have bit := row_bit q L i hq (by omega)
    rw [row_low q i,q0]
    omega
  have high0 : carry q (L - (i + 1)) = 0 := by
    have he := row_high q L (i + 1) hq hi
    simp only [Nat.add_assoc,Nat.reduceAdd] at he
    rw [q3] at he
    have bit := row_bit q L (L - (i + 2)) hq (Nat.sub_le _ _)
    omega
  have b3 : B (i + 1) = 3 := by
    simpa only [B,q0,q3,low0,high0,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using row_grow q L i hq hi hg
  have compatible := P196.Actual196NongrowthAdjacency.two_nongrowth_profile_adjacent B (L + 1)
    hB.2.2.1 hB.2.2.2.1 hB0 hC0 hsmall i (by omega)
  have residue := compatible.2.2.2.1
  rw [b3] at residue
  exact residue (by decide)


theorem same_u26_nine_one_fourteen_upper_ten_eleven_next_profiles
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
    (((((((((((((P 25 = 2 ∧ 31 ≤ V ∧ 33 ≤ L ∧ P 28 = 9 ∧ P 29 = 4 ∧ Matched A V 29 0 ∧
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
      (P 32 = 8 → ((33 < V ∧ Matched A V 33 0) ∨ 33 = V)))) := by
  have previous := same_u26_nine_one_fourteen_upper_ten_eleven_ancestor_filter A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne hFourteen
  refine ⟨previous,?_⟩
  intro pTen qEleven
  have qHigh : 9 ≤ Q U L 30 := by simpa only [qEleven] using (by decide : 9 ≤ 11)
  have keptProfile := previous.1
  have keptEleven := keptProfile.1
  have keptNext := keptEleven.1.1
  have keptUpper := keptNext.1.1
  obtain ⟨_pl,_pu,_ul,_uu,lowU32,lowT32,lowR32,_ports,_values,_positive,_lower⟩ := keptNext.2 pTen qHigh
  obtain ⟨_q31,_not17,_not18,_n3,_n8,_n9,_n12,_n17,_n18,ancestorCases⟩ := keptEleven.2 pTen qEleven
  obtain ⟨_bBound,_lowB,_lowC,_backB,_backC,_qValues,profile⟩ := keptProfile.2 pTen qEleven
  obtain ⟨_not15,_notQ2,nineZero,currentCases⟩ := previous.2 pTen qEleven
  have rooms : 32 < V ∧ 34 < L := by
    rcases (keptUpper.2 pTen).2.2.2 with
      ⟨_a,_p,_u,_backA,_lowA,_backP,_lowP,v34,l36⟩ |
      ⟨_a,_eq,_eq2,_backP,_match,_lowP,vRoom,lRoom⟩
    · exact ⟨Nat.lt_of_lt_of_le (by decide : 32 < 34) v34,
        Nat.lt_of_lt_of_le (by decide : 34 < 36) l36⟩
    · exact ⟨vRoom,lRoom⟩
  clear previous keptProfile keptEleven keptNext keptUpper
  clear _pl _pu _ul _uu _ports _values _positive _lower _q31 _not17 _not18
    _n3 _n8 _n9 _n12 _n17 _n18 _bBound _lowB _lowC _backB _backC _qValues _not15 _notQ2
  clear hV hA24 hAl25 hP25 hPl25 hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24
    hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne hFourteen qHigh pTen qEleven
  have room33 : 33 < L := Nat.lt_trans (by decide : 33 < 34) rooms.2
  have roomP : 33 < W := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt rooms.1)
    (by simpa only [hWV] using Nat.lt_succ_self V)
  have row33 := actual_row_equations U L 33 hU hT hR room33 hcU hcT hcR
  simp only [Nat.reduceAdd] at row33
  obtain ⟨aBit,bBit,cBit,backU,backT,backR,emitT,emitR,emitQ⟩ := row33
  have pBack : carry P (W - 33) = (P 33 + carry P (W - 34)) / 10 := row_high P W 33 hP roomP
  have pK := row_bit P W (W - 33) hP (Nat.sub_le _ _)
  have pE := row_bit P W (W - 34) hP (Nat.sub_le _ _)
  have pEmit : U 33 = (P 33 + carry P 33) % 10 + (P 32 + carry P (W - 33)) % 10 := by
    simpa only [hPU 33 (Nat.lt_trans roomP (Nat.lt_succ_self W)),Nat.reduceAdd] using row_grow P W 32 hP roomP hGrowP
  have nineCase : U 32 = 9 → U 33 = 9 ∧ T U L 33 = 9 ∧ R U L 33 = 0 ∧
      (Q U L 33 = 0 ∨ Q U L 33 = 1) ∧ P 33 = 8 ∧ Matched A V 33 7 ∧ carry P 34 = 0 ∧
      carry U (L - 34) = 1 ∧ carry (T U L) (L - 34) = 1 ∧ carry (R U L) (L - 34) = Q U L 33 := by
    intro u9
    have port : P 32 = 10 ∧ Matched A V 32 1 ∧ carry P 33 = 1 := by
      rcases ancestorCases with h | h | h | h | h
      · exact h.2
      · exact False.elim ((by decide : (9 : Nat) ≠ 14) (u9.symm.trans h.1))
      · exact False.elim ((by decide : (9 : Nat) ≠ 15) (u9.symm.trans h.1))
      · exact False.elim ((by decide : (9 : Nat) ≠ 16) (u9.symm.trans h.1))
      · exact False.elim ((by decide : (9 : Nat) ≠ 16) (u9.symm.trans h.1))
    have fields : T U L 32 = 9 ∧ R U L 32 = 0 ∧
        carry U (L - 33) = 1 ∧ carry (T U L) (L - 33) = 1 ∧ carry (R U L) (L - 33) = 0 :=
      profile_nine_fields _ _ _ _ _ _ _ profile u9 (nineZero u9)
    obtain ⟨t9,r0,uh,th,rh⟩ := fields
    clear ancestorCases profile currentCases nineZero
    have lu : carry U 33 = 0 := by rw [row_low U 32,u9,lowU32]
    have lt : carry (T U L) 33 = 1 := by rw [row_low (T U L) 32,t9,lowT32]
    have lr : carry (R U L) 33 = 0 := by rw [row_low (R U L) 32,r0,lowR32]
    have bounds := same_ten_one_or_sixteen_seven_next_bounds A P U V W 32 hA hP hWV
      (Nat.le_of_eq hA0) rooms.1 hGrowA hGrowP hAP hPU (Or.inl ⟨port.1,port.2.1⟩)
    have scalar := nine_upper_profile (U 33) (T U L 33) (R U L 33) (Q U L 33)
      (carry U (L - 34)) (carry (T U L) (L - 34)) (carry (R U L) (L - 34))
      (bounds.1 port.1) aBit bBit cBit (by simpa only [uh] using backU)
      (by simpa only [th] using backT) (by simpa only [rh] using backR)
      (by simpa only [lu,Nat.add_zero] using emitT) (by simpa only [lt] using emitR)
      (by simpa only [lr,Nat.add_zero] using emitQ)
    obtain ⟨un9,tn9,rn0,qCases,a1,b1,cEq⟩ := scalar
    have roomA := matched_terminal_room A V 32 1 rooms.1 (Nat.le_of_eq hA0) hGrowA port.2.1
    have pBound : P 33 ≤ 11 := by
      simpa only [Nat.reduceAdd] using
        (matched_next_numeric_bounds A P V 32 1 hA roomA hGrowA hAP (by decide) port.2.1).2
    have p8 : P 33 = 8 := ten_nine_forces_eight (P 33) (carry P (W - 33)) (carry P (W - 34))
      pBound pK pE pBack (by simpa only [un9,port.1,port.2.2] using pEmit)
    have matched : Matched A V 33 7 := by
      simpa only [Nat.reduceAdd,Nat.reduceSub] using
        matched_next_from_numeric_value A P V 32 1 8 hA roomA hGrowA hAP
          (by decide) port.2.1 p8 (by decide) (by decide)
    have low34 : carry P 34 = 0 := by rw [row_low P 33,p8,port.2.2]
    exact ⟨un9,tn9,rn0,qCases,p8,matched,low34,a1,b1,cEq⟩
  have fourteenCase : U 32 = 14 → Q U L 32 = 0 ∧ U 33 = 14 ∧ P 33 = 8 ∧ Matched A V 33 2 ∧ carry P 34 = 0 ∧
      Q U L 33 ≠ 3 ∧
      ((T U L 33 = 9 ∧ R U L 33 = 0 ∧ (Q U L 33 = 0 ∨ Q U L 33 = 1) ∧
        carry U (L - 34) = 0 ∧ carry (T U L) (L - 34) = 1 ∧ carry (R U L) (L - 34) = Q U L 33) ∨
       (T U L 33 = 10 ∧ R U L 33 = 1 ∧ Q U L 33 = 2 ∧
        carry U (L - 34) = 1 ∧ carry (T U L) (L - 34) = 0 ∧ carry (R U L) (L - 34) = 0) ∨
       (T U L 33 = 10 ∧ R U L 33 = 2 ∧ (Q U L 33 = 4 ∨ Q U L 33 = 5) ∧
        carry U (L - 34) = 1 ∧ carry (T U L) (L - 34) = 1 ∧ carry (R U L) (L - 34) + 4 = Q U L 33)) := by
    intro u14
    have port : P 32 = 15 ∧ Matched A V 32 6 ∧ carry P 33 = 1 := by
      rcases ancestorCases with h | h | h | h | h
      · exact False.elim ((by decide : (14 : Nat) ≠ 9) (u14.symm.trans h.1))
      · exact h.2
      · exact False.elim ((by decide : (14 : Nat) ≠ 15) (u14.symm.trans h.1))
      · exact False.elim ((by decide : (14 : Nat) ≠ 16) (u14.symm.trans h.1))
      · exact False.elim ((by decide : (14 : Nat) ≠ 16) (u14.symm.trans h.1))
    have fields : T U L 32 = 9 ∧ R U L 32 = 0 ∧ (Q U L 32 = 0 ∨ Q U L 32 = 1) ∧
        carry U (L - 33) = 1 ∧ carry (T U L) (L - 33) = 1 ∧ carry (R U L) (L - 33) = Q U L 32 :=
      profile_fourteen_fields _ _ _ _ _ _ _ profile u14
    obtain ⟨t9,r0,qCases,uh,th,rh⟩ := fields
    clear ancestorCases profile currentCases nineZero nineCase
    have qBit : Q U L 32 ≤ 1 := by
      rcases qCases with q0 | q1
      · simpa only [q0] using (by decide : (0 : Nat) ≤ 1)
      · simpa only [q1] using (by decide : (1 : Nat) ≤ 1)
    have lu : carry U 33 = 1 := by rw [row_low U 32,u14,lowU32]
    have lt : carry (T U L) 33 = 1 := by rw [row_low (T U L) 32,t9,lowT32]
    have lr : carry (R U L) 33 = 0 := by rw [row_low (R U L) 32,r0,lowR32]
    have bounds := same_fifteen_six_or_seventeen_eight_next_bounds A P U V W 32 hA hP hWV
      (Nat.le_of_eq hA0) rooms.1 hGrowA hGrowP hAP hPU (Or.inl ⟨port.1,port.2.1⟩)
    have scalar := fourteen_upper_profile (U 33) (T U L 33) (R U L 33) (Q U L 33) (Q U L 32)
      (carry U (L - 34)) (carry (T U L) (L - 34)) (carry (R U L) (L - 34))
      (bounds.1 port.1) qBit aBit bBit cBit (by simpa only [uh] using backU)
      (by simpa only [th] using backT) (by simpa only [rh] using backR)
      (by simpa only [lu] using emitT) (by simpa only [lt] using emitR)
      (by simpa only [lr,Nat.add_zero] using emitQ)
    obtain ⟨un14,q0,nextProfile⟩ := scalar
    have roomA := matched_terminal_room A V 32 6 rooms.1 (Nat.le_of_eq hA0) hGrowA port.2.1
    have pBound : P 33 ≤ 16 := by
      simpa only [Nat.reduceAdd] using
        (matched_next_numeric_bounds A P V 32 6 hA roomA hGrowA hAP (by decide) port.2.1).2
    have p8 : P 33 = 8 := fifteen_fourteen_forces_eight (P 33) (carry P (W - 33)) (carry P (W - 34))
      pBound pK pE pBack (by simpa only [un14,port.1,port.2.2] using pEmit)
    have matched : Matched A V 33 2 := by
      simpa only [Nat.reduceAdd,Nat.reduceSub] using
        matched_next_from_numeric_value A P V 32 6 8 hA roomA hGrowA hAP
          (by decide) port.2.1 p8 (by decide) (by decide)
    have low34 : carry P 34 = 0 := by rw [row_low P 33,p8,port.2.2]
    have notThree := future_zero_excludes_three (Q U L) L 32 hQ hB room33 hcQ hcB hcC hsmall q0
    refine ⟨q0,un14,p8,matched,low34,notThree,?_⟩
    rcases nextProfile with h | h | h
    · exact Or.inl h
    · obtain ⟨tn10,rn1,qnCases,a1,b0,cPlus⟩ := h
      have q2 := qnCases.resolve_right notThree
      have c0 : carry (R U L) (L - 34) = 0 := Nat.add_right_cancel
        (show carry (R U L) (L - 34) + 2 = 0 + 2 from cPlus.trans q2)
      exact Or.inr (Or.inl ⟨tn10,rn1,q2,a1,b0,c0⟩)
    · exact Or.inr (Or.inr h)
  have sixteenCase : U 32 = 16 → U 33 = 9 ∧ T U L 33 = 9 ∧ R U L 33 = 9 ∧ P 33 = 10 ∧ carry P 34 = 1 ∧
      carry U (L - 34) = 0 ∧ carry (T U L) (L - 34) = 0 ∧
      carry (R U L) (L - 34) = Q U L 32 - 10 ∧
      (Q U L 32 = 10 → Q U L 33 = 18) ∧ (Q U L 32 = 11 → Q U L 33 = 9) ∧
      (P 32 = 17 → 33 < V ∧ Matched A V 33 2) ∧
      (P 32 = 8 → ((33 < V ∧ Matched A V 33 0) ∨ 33 = V)) := by
    intro u16
    have ports : (P 32 = 8 ∧ LowerMismatch A V 32 ∧ carry P 33 = 0) ∨
        (P 32 = 17 ∧ Matched A V 32 8 ∧ carry P 33 = 1) := by
      rcases ancestorCases with h | h | h | h | h
      · exact False.elim ((by decide : (16 : Nat) ≠ 9) (u16.symm.trans h.1))
      · exact False.elim ((by decide : (16 : Nat) ≠ 14) (u16.symm.trans h.1))
      · exact False.elim ((by decide : (16 : Nat) ≠ 15) (u16.symm.trans h.1))
      · exact Or.inl ⟨h.2.1,h.2.2.1,h.2.2.2.2⟩
      · exact Or.inr h.2
    have fields : T U L 32 = 12 ∧ R U L 32 = 5 ∧ (Q U L 32 = 10 ∨ Q U L 32 = 11) ∧
        carry U (L - 33) = 0 ∧ carry (T U L) (L - 33) = 0 ∧ carry (R U L) (L - 33) = Q U L 32 - 10 :=
      profile_sixteen_fields _ _ _ _ _ _ _ profile u16
    obtain ⟨t12,r5,qCases,uh,th,rh⟩ := fields
    clear ancestorCases profile currentCases nineZero nineCase fourteenCase
    have dBit : Q U L 32 - 10 ≤ 1 := by
      rcases qCases with q10 | q11
      · simpa only [q10,Nat.reduceSub] using (by decide : (0 : Nat) ≤ 1)
      · simpa only [q11,Nat.reduceSub] using (by decide : (1 : Nat) ≤ 1)
    have lu : carry U 33 = 1 := by rw [row_low U 32,u16,lowU32]
    have lt : carry (T U L) 33 = 1 := by rw [row_low (T U L) 32,t12,lowT32]
    have lr : carry (R U L) 33 = 0 := by rw [row_low (R U L) 32,r5,lowR32]
    have lower : 7 ≤ U 33 := by
      rcases ports with port | port
      · exact eight_emission_lower (P 33) (carry P (W - 33)) (U 33) pK
          (by simpa only [port.1,port.2.2,Nat.add_zero] using pEmit)
      · exact (same_fifteen_six_or_seventeen_eight_next_bounds A P U V W 32 hA hP hWV
          (Nat.le_of_eq hA0) rooms.1 hGrowA hGrowP hAP hPU (Or.inr ⟨port.1,port.2.1⟩)).2 port.1
    have scalar := seven_lower_profile (U 33) (T U L 33) (R U L 33) (Q U L 33) (Q U L 32 - 10)
      (carry U (L - 34)) (carry (T U L) (L - 34)) (carry (R U L) (L - 34))
      lower dBit aBit bBit cBit (by simpa only [uh] using backU)
      (by simpa only [th] using backT) (by simpa only [rh] using backR)
      (by simpa only [lu] using emitT) (by simpa only [lt] using emitR)
      (by simpa only [lr,Nat.add_zero] using emitQ)
    obtain ⟨un9,tn9,rn9,a0,b0,cEq,zeroEighteen,oneNine⟩ := scalar
    have afterP : P 33 = 10 ∧
        (P 32 = 17 → 33 < V ∧ Matched A V 33 2) ∧
        (P 32 = 8 → ((33 < V ∧ Matched A V 33 0) ∨ 33 = V)) := by
      rcases ports with port | port
      · have phase := lower_ancestor_next_lower_including_boundary A P V W 32 hA hP hWV hA0 rooms.1 hGrowA hAP port.2.1
        have p10 := eight_nine_forces_ten (P 33) (carry P (W - 33)) (carry P (W - 34))
          phase.1 (hP.2.2.1 33 roomP) pK pE pBack
          (by simpa only [un9,port.1,port.2.2,Nat.add_zero] using pEmit)
        exact ⟨p10,fun p17 => False.elim ((by decide : (8 : Nat) ≠ 17) (port.1.symm.trans p17)),
          fun _ => phase.2 p10⟩
      · have roomA := matched_terminal_room A V 32 8 rooms.1 (Nat.le_of_eq hA0) hGrowA port.2.1
        have bounds : 7 ≤ P 33 ∧ P 33 ≤ 18 := by
          simpa only [Nat.reduceAdd,Nat.reduceSub] using
            matched_next_numeric_bounds A P V 32 8 hA roomA hGrowA hAP (by decide) port.2.1
        have p10 := seventeen_nine_forces_ten (P 33) (carry P (W - 33)) (carry P (W - 34))
          bounds.1 bounds.2 pK pE pBack (by simpa only [un9,port.1,port.2.2] using pEmit)
        have matched : Matched A V 33 2 := by
          simpa only [Nat.reduceAdd,Nat.reduceSub] using
            matched_next_from_numeric_value A P V 32 8 10 hA roomA hGrowA hAP
              (by decide) port.2.1 p10 (by decide) (by decide)
        exact ⟨p10,fun _ => ⟨roomA,matched⟩,
          fun p8 => False.elim ((by decide : (17 : Nat) ≠ 8) (port.1.symm.trans p8))⟩
    have low34 : carry P 34 = 1 := by
      rw [row_low P 33,afterP.1]
      exact ten_low_carry (carry P 33) (row_bit P W 33 hP (Nat.le_of_lt roomP))
    exact ⟨un9,tn9,rn9,afterP.1,low34,a0,b0,cEq,
      fun q10 => zeroEighteen (by simp only [q10,Nat.reduceSub]),
      fun q11 => oneNine (by simp only [q11,Nat.reduceSub]),afterP.2⟩
  have notOne : Q U L 32 ≠ 1 := by
    intro q1
    rcases currentCases with ⟨_u9,q0⟩ | ⟨u14,_qCases⟩ | ⟨_u16,qCases⟩
    · exact (by decide : (1 : Nat) ≠ 0) (q1.symm.trans q0)
    · exact (by decide : (1 : Nat) ≠ 0) (q1.symm.trans (fourteenCase u14).1)
    · rcases qCases with q10 | q11
      · exact (by decide : (1 : Nat) ≠ 10) (q1.symm.trans q10)
      · exact (by decide : (1 : Nat) ≠ 11) (q1.symm.trans q11)
  exact ⟨notOne,nineCase,fourteenCase,sixteenCase⟩


#print axioms same_fifteen_six_or_seventeen_eight_next_bounds
#print axioms same_u26_nine_one_fourteen_upper_ten_eleven_next_profiles
end P196.Research.UpperTenElevenNextProfiles
