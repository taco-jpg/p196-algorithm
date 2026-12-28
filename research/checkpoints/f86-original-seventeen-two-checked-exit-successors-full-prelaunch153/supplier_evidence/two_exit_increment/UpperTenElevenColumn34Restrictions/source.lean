import UpperTenElevenNextProfiles
namespace P196.Research.UpperTenElevenColumn34Restrictions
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


private theorem modulo_below_twenty (n : Nat) (bound : n < 20) :
    (n < 10 ∧ n % 10 = n) ∨ (10 ≤ n ∧ n % 10 = n - 10) := by
  by_cases small : n < 10
  · exact Or.inl ⟨small,Nat.mod_eq_of_lt small⟩
  · have lower : 10 ≤ n := by omega
    have residual : n - 10 < 10 := by omega
    exact Or.inr ⟨lower,by rw [Nat.mod_eq_sub_mod lower,Nat.mod_eq_of_lt residual]⟩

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

private theorem ten_small_successor_upper (p k e u : Nat)
    (hp : p ≤ 12) (_hk : k ≤ 1) (he : e ≤ 1)
    (back : k = (p + e) / 10)
    (emit : u = (p + 1) % 10 + (10 + k) % 10) : u ≤ 9 := by
  have quotientBounds : 10 * k ≤ p + e ∧ p + e < 10 * (k + 1) := by omega
  clear back
  have norm : (10 + k) % 10 = k := by omega
  rw [norm] at emit
  rcases modulo_below_twenty (p + 1) (by omega) with ⟨_small,residual⟩ | ⟨_large,residual⟩
  all_goals rw [residual] at emit; omega

private theorem eight_two_successor_lower (p k e u : Nat)
    (lower : 1 ≤ p) (hp : p ≤ 12) (hk : k ≤ 1) (he : e ≤ 1)
    (back : k = (p + e) / 10)
    (emit : u = p % 10 + (8 + k) % 10) : 9 ≤ u := by
  have quotientBounds : 10 * k ≤ p + e ∧ p + e < 10 * (k + 1) := by omega
  clear back
  have small : 8 + k < 10 := by omega
  rw [Nat.mod_eq_of_lt small] at emit
  rcases modulo_below_twenty p (by omega) with ⟨_small,residual⟩ | ⟨_large,residual⟩
  all_goals rw [residual] at emit; omega

private theorem eight_high_successor_nine (p k e u : Nat)
    (hp : p ≤ 17) (hk : k ≤ 1) (he : e ≤ 1)
    (back : k = (p + e) / 10)
    (emit : u = p % 10 + (8 + k) % 10) (high : u = 17 ∨ u = 18) : p = 9 := by
  have quotientBounds : 10 * k ≤ p + e ∧ p + e < 10 * (k + 1) := by omega
  clear back
  have small : 8 + k < 10 := by omega
  rw [Nat.mod_eq_of_lt small] at emit
  rcases modulo_below_twenty p (by omega) with ⟨_small,residual⟩ | ⟨_large,residual⟩
  all_goals rw [residual] at emit; omega

private theorem eight_nine_next_values (p k e : Nat)
    (lower : 1 ≤ p) (hp : p ≤ 12) (hk : k ≤ 1) (he : e ≤ 1)
    (back : k = (p + e) / 10)
    (emit : 9 = p % 10 + (8 + k) % 10) : p = 1 ∨ p = 10 := by
  have quotientBounds : 10 * k ≤ p + e ∧ p + e < 10 * (k + 1) := by omega
  clear back
  have small : 8 + k < 10 := by omega
  rw [Nat.mod_eq_of_lt small] at emit
  rcases modulo_below_twenty p (by omega) with ⟨_small,residual⟩ | ⟨_large,residual⟩
  all_goals rw [residual] at emit; omega

private theorem zero_one_row_profile (u t r q d a b c : Nat)
    (lower : 9 ≤ u) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (backU : 0 = (u + a) / 10) (backT : 1 = (t + b) / 10) (backR : d = (r + c) / 10)
    (emitT : t = (u + 1) % 10 + (u + a) % 10)
    (emitR : r = (t + 1) % 10 + (t + b) % 10)
    (emitQ : q = r % 10 + (r + c) % 10) :
    u = 9 ∧ t = 9 ∧ r = 0 ∧ d = 0 ∧ a = 0 ∧ b = 1 ∧ c = q := by
  have ua : u = 9 ∧ a = 0 := by
    clear backT backR emitT emitR emitQ hb hc
    omega
  obtain ⟨u9,a0⟩ := ua
  subst u
  subst a
  have t9 : t = 9 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using emitT
  subst t
  have b1 : b = 1 := by
    clear backR emitR emitQ hc
    omega
  subst b
  have r0 : r = 0 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using emitR
  subst r
  exact ⟨rfl,rfl,rfl,by omega,rfl,rfl,by omega⟩

private theorem three_high_010_large (u t r a b c : Nat)
    (hu : u ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (backU : 1 = (u + a) / 10) (backT : 1 = (t + b) / 10) (backR : 1 = (r + c) / 10)
    (emitT : t = u % 10 + (u + a) % 10)
    (emitR : r = (t + 1) % 10 + (t + b) % 10) : u = 17 ∨ u = 18 := by
  have uLower : 9 ≤ u := by
    clear backT backR emitT emitR hb hc
    omega
  by_cases u9 : u = 9
  · subst u
    have a1 : a = 1 := by
      clear backT backR emitT emitR hb hc
      omega
    subst a
    have t9 : t = 9 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using emitT
    subst t
    have b1 : b = 1 := by
      clear backR emitR hc
      omega
    subst b
    have r0 : r = 0 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using emitR
    subst r
    omega
  · have u10 : 10 ≤ u := by omega
    have un : u % 10 = u - 10 := by
      rw [Nat.mod_eq_sub_mod u10,Nat.mod_eq_of_lt (by omega)]
    have uan : (u + a) % 10 = u + a - 10 := by
      rw [Nat.mod_eq_sub_mod (by omega : 10 ≤ u + a),Nat.mod_eq_of_lt (by omega)]
    rw [un,uan] at emitT
    have tBounds : 9 ≤ t ∧ t ≤ 17 := by
      clear backR emitR hc
      omega
    by_cases t9 : t = 9
    · have b1 : b = 1 := by
        rw [t9] at backT
        clear backU backR emitR hu ha hc un uan
        omega
      have r0 : r = 0 := by simpa only [t9,b1,Nat.reduceAdd,Nat.reduceMod] using emitR
      rw [r0] at backR
      omega
    · have t10 : 10 ≤ t := by omega
      have tn1 : (t + 1) % 10 = t + 1 - 10 := by
        rw [Nat.mod_eq_sub_mod (by omega : 10 ≤ t + 1),Nat.mod_eq_of_lt (by omega)]
      have tnb : (t + b) % 10 = t + b - 10 := by
        rw [Nat.mod_eq_sub_mod (by omega : 10 ≤ t + b),Nat.mod_eq_of_lt (by omega)]
      rw [tn1,tnb] at emitR
      omega

private theorem zero_zero_row_small (u t a b : Nat)
    (hu : u ≤ 9) (ha : a ≤ 1) (hb : b ≤ 1)
    (backU : 0 = (u + a) / 10) (backT : 0 = (t + b) / 10)
    (emitT : t = (u + 1) % 10 + (u + a) % 10) : u ≤ 4 ∨ u = 9 := by
  by_cases u9 : u = 9
  · exact Or.inr u9
  · have first : u + 1 < 10 := by omega
    have second : u + a < 10 := by omega
    rw [Nat.mod_eq_of_lt first,Nat.mod_eq_of_lt second] at emitT
    exact Or.inl (by omega)

private theorem zero_zero_zero_non_eighteen_small (u t r q a b c : Nat)
    (hu : u ≤ 9) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (backU : 0 = (u + a) / 10) (backT : 0 = (t + b) / 10) (backR : 0 = (r + c) / 10)
    (emitT : t = (u + 1) % 10 + (u + a) % 10)
    (emitR : r = (t + 1) % 10 + (t + b) % 10)
    (emitQ : q = r % 10 + (r + c) % 10) (not18 : q ≠ 18) : u ≤ 1 := by
  have tBound : t ≤ 9 := by
    clear backU backR emitT emitR emitQ hu ha hc not18
    omega
  by_cases t9 : t = 9
  · have b0 : b = 0 := by
      rw [t9] at backT
      clear backU backR emitR emitQ hu ha hc not18
      omega
    have r9 : r = 9 := by simpa only [t9,b0,Nat.reduceAdd,Nat.reduceMod] using emitR
    have c0 : c = 0 := by
      rw [r9] at backR
      clear backU backT emitQ hu ha hb not18
      omega
    have q18 : q = 18 := by simpa only [r9,c0,Nat.reduceAdd,Nat.reduceMod] using emitQ
    exact False.elim (not18 q18)
  · have firstT : t + 1 < 10 := by omega
    have secondT : t + b < 10 := by omega
    rw [Nat.mod_eq_of_lt firstT,Nat.mod_eq_of_lt secondT] at emitR
    have tSmall : t ≤ 4 := by
      clear backU backT emitT emitQ hu ha not18
      omega
    by_cases u9 : u = 9
    · subst u
      have a0 : a = 0 := by
        clear backT backR emitT emitR emitQ hb hc not18
        omega
      subst a
      have t9 : t = 9 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using emitT
      omega
    · have firstU : u + 1 < 10 := by omega
      have secondU : u + a < 10 := by omega
      rw [Nat.mod_eq_of_lt firstU,Nat.mod_eq_of_lt secondU] at emitT
      omega

private theorem zero_zero_one_positive (u t r a b c : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (backR : 1 = (r + c) / 10)
    (emitT : t = (u + 1) % 10 + (u + a) % 10)
    (emitR : r = (t + 1) % 10 + (t + b) % 10) : 1 ≤ u := by
  by_cases u0 : u = 0
  · subst u
    have aSmall : a < 10 := by omega
    simp only [Nat.zero_add,Nat.reduceMod,Nat.mod_eq_of_lt aSmall] at emitT
    have tSmall : t + 1 < 10 := by omega
    have tbSmall : t + b < 10 := by omega
    rw [Nat.mod_eq_of_lt tSmall,Nat.mod_eq_of_lt tbSmall] at emitR
    omega
  · omega

private theorem fourteen_small_fields (t r q a b c : Nat)
    (h : (t = 9 ∧ r = 0 ∧ (q = 0 ∨ q = 1) ∧ a = 0 ∧ b = 1 ∧ c = q) ∨
       (t = 10 ∧ r = 1 ∧ q = 2 ∧ a = 1 ∧ b = 0 ∧ c = 0) ∨
       (t = 10 ∧ r = 2 ∧ (q = 4 ∨ q = 5) ∧ a = 1 ∧ b = 1 ∧ c + 4 = q))
    (small : q = 0 ∨ q = 1) : t = 9 ∧ r = 0 ∧ a = 0 ∧ b = 1 ∧ c = q := by
  rcases h with h | h | h <;> omega

private theorem bit_cases (n : Nat) (bound : n ≤ 1) : n = 0 ∨ n = 1 := by omega

private theorem small_positive_cases (n : Nat) (positive : 1 ≤ n) (small : n ≤ 4 ∨ n = 9) :
    n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 9 := by omega



theorem same_small_matched_eight_ten_next_bounds
    (A P U : Nat → Nat) (V W i : Nat) (hA : Admissible V A) (hP : Admissible W P)
    (hWV : W = V + 1) (hHead : A 0 ≤ 9) (hi : i < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hState : (P i = 8 ∧ Matched A V i 2) ∨
      (P i = 10 ∧ (Matched A V i 0 ∨ Matched A V i 2))) :
    (P i = 8 → 9 ≤ U (i + 1)) ∧ (P i = 10 → U (i + 1) ≤ 9) := by
  rcases hState with ⟨p8,matched⟩ | ⟨p10,matchCases⟩
  · have room := matched_terminal_room A V i 2 hi hHead hGrowA matched
    have bounds := matched_next_numeric_bounds A P V i 2 hA room hGrowA hAP (by decide) matched
    have low0 : carry P (i + 1) = 0 := by
      have bit := row_bit P W i hP (by omega)
      rw [row_low P i,p8]
      omega
    have back : carry P (W - (i + 1)) =
        (P (i + 1) + carry P (W - (i + 2))) / 10 := row_high P W (i + 1) hP (by omega)
    have emit : U (i + 1) = P (i + 1) % 10 + (8 + carry P (W - (i + 1))) % 10 := by
      simpa only [hPU (i + 1) (by omega),p8,low0,Nat.add_zero] using
        row_grow P W i hP (by omega) hGrowP
    have lower := eight_two_successor_lower (P (i + 1)) (carry P (W - (i + 1)))
      (carry P (W - (i + 2))) (U (i + 1)) bounds.1 bounds.2
      (row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _))
      (row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)) back emit
    exact ⟨fun _ => lower,fun h10 => False.elim ((by decide : (8 : Nat) ≠ 10) (p8.symm.trans h10))⟩
  · have roomAndBound : i + 1 < V ∧ P (i + 1) ≤ 12 := by
      rcases matchCases with matched | matched
      · have room := matched_terminal_room A V i 0 hi hHead hGrowA matched
        have bound := (matched_next_numeric_bounds A P V i 0 hA room hGrowA hAP (by decide) matched).2
        exact ⟨room,Nat.le_trans bound (by decide : 0 + 10 ≤ 12)⟩
      · have room := matched_terminal_room A V i 2 hi hHead hGrowA matched
        exact ⟨room,(matched_next_numeric_bounds A P V i 2 hA room hGrowA hAP (by decide) matched).2⟩
    have low1 : carry P (i + 1) = 1 := by
      have bit := row_bit P W i hP (by omega)
      rw [row_low P i,p10]
      omega
    have back : carry P (W - (i + 1)) =
        (P (i + 1) + carry P (W - (i + 2))) / 10 := row_high P W (i + 1) hP (by omega)
    have emit : U (i + 1) = (P (i + 1) + 1) % 10 + (10 + carry P (W - (i + 1))) % 10 := by
      simpa only [hPU (i + 1) (by omega),p10,low1] using row_grow P W i hP (by omega) hGrowP
    have upper := ten_small_successor_upper (P (i + 1)) (carry P (W - (i + 1)))
      (carry P (W - (i + 2))) (U (i + 1)) roomAndBound.2
      (row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _))
      (row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)) back emit
    exact ⟨fun h8 => False.elim ((by decide : (10 : Nat) ≠ 8) (p10.symm.trans h8)),fun _ => upper⟩

private theorem same_two_growing_outer_one (A P U : Nat → Nat) (V W : Nat)
    (hA : Admissible V A) (hP : Admissible W P) (hHead : A 0 = 9)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j) : U 0 = 1 := by
  have firstA : carry A 1 = 0 := by simp only [carry,hHead,Nat.add_zero]
  have p0 : P 0 = 10 := by
    have outer := next_column_overflow_outer A V hA.1 hGrowA
    rw [hAP 0 (Nat.zero_lt_succ V),firstA,hHead] at outer
    omega
  have firstP : carry P 1 = 1 := by simp only [carry,p0,Nat.add_zero]
  have outer := next_column_overflow_outer P W hP.1 hGrowP
  rw [hPU 0 (Nat.zero_lt_succ W),firstP,p0] at outer
  omega

private theorem matched_two_next_one_lower (A P : Nat → Nat) (V i : Nat)
    (hA : Admissible V A) (room : i + 1 < V) (grow : carry A V = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (matched : Matched A V i 2) (p1 : P (i + 1) = 1) : LowerMismatch A V (i + 1) := by
  have phase := (same_matched_ancestor_phase_step A P V i 2 hA room grow hAP (by decide) matched).2
  rcases phase with ⟨base,_bound,_matched,sum⟩ | ⟨lower,_sum⟩ | ⟨_upper,sum⟩
  · omega
  · exact lower
  · omega


theorem same_u26_nine_one_fourteen_upper_ten_eleven_column34_restrictions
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
    ((((((((((((((P 25 = 2 ∧ 31 ≤ V ∧ 33 ≤ L ∧ P 28 = 9 ∧ P 29 = 4 ∧ Matched A V 29 0 ∧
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
    (Q U L 32 = 11 → U 34 = 1 ∨ U 34 = 2 ∨ U 34 = 3 ∨ U 34 = 4 ∨ U 34 = 9)))) := by
  have previous := same_u26_nine_one_fourteen_upper_ten_eleven_next_profiles A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne hFourteen
  refine ⟨previous,?_⟩
  intro pTen qEleven
  have qHigh : 9 ≤ Q U L 30 := by simpa only [qEleven] using (by decide : 9 ≤ 11)
  have keptFilter := previous.1
  have keptProfile := keptFilter.1
  have keptEleven := keptProfile.1
  have keptNext := keptEleven.1.1
  have keptUpper := keptNext.1.1
  obtain ⟨_pl,_pu,_ul,_uu,lowU32,lowT32,lowR32,_ports,_values,_positive,_lower⟩ := keptNext.2 pTen qHigh
  obtain ⟨_q31,_not17,_not18,_n3,_n8,_n9,_n12,_n17,_n18,ancestorCases⟩ := keptEleven.2 pTen qEleven
  obtain ⟨_bBound,_lowB,_lowC,_backB,_backC,_qValues,profile⟩ := keptProfile.2 pTen qEleven
  obtain ⟨_not15,_notQ2,nineZero,_currentCases⟩ := keptFilter.2 pTen qEleven
  obtain ⟨_notOne,nineCase,fourteenCase,sixteenCase⟩ := previous.2 pTen qEleven
  have rooms : 32 < V ∧ 34 < L := by
    rcases (keptUpper.2 pTen).2.2.2 with
      ⟨_a,_p,_u,_backA,_lowA,_backP,_lowP,v34,l36⟩ |
      ⟨_a,_eq,_eq2,_backP,_match,_lowP,vRoom,lRoom⟩
    · exact ⟨Nat.lt_of_lt_of_le (by decide : 32 < 34) v34,
        Nat.lt_of_lt_of_le (by decide : 34 < 36) l36⟩
    · exact ⟨vRoom,lRoom⟩
  clear previous keptFilter keptProfile keptEleven keptNext keptUpper
  clear _pl _pu _ul _uu _ports _values _positive _lower _q31 _not17 _not18
    _n3 _n8 _n9 _n12 _n17 _n18 _bBound _lowB _lowC _backB _backC _qValues
    _not15 _notQ2 _currentCases _notOne
  clear hV hA24 hAl25 hP25 hPl25 hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24
    hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne hFourteen qHigh pTen qEleven
  have row34 := actual_row_equations U L 34 hU hT hR rooms.2 hcU hcT hcR
  simp only [Nat.reduceAdd] at row34
  obtain ⟨aBit,bBit,cBit,backU,backT,backR,emitT,emitR,emitQ⟩ := row34
  have pK := row_bit P W (W - 34) hP (Nat.sub_le _ _)
  have pE := row_bit P W (W - 35) hP (Nat.sub_le _ _)
  have nineNext : U 32 = 9 → Q U L 33 = 1 →
      34 < V ∧ (U 34 = 17 ∨ U 34 = 18) ∧ P 34 = 9 ∧ Matched A V 34 2 ∧ carry P 35 = 0 := by
    intro u9 q1
    have port : P 32 = 10 ∧ Matched A V 32 1 ∧ carry P 33 = 1 := by
      rcases ancestorCases with h | h | h | h | h
      · exact h.2
      · exact False.elim ((by decide : (9 : Nat) ≠ 14) (u9.symm.trans h.1))
      · exact False.elim ((by decide : (9 : Nat) ≠ 15) (u9.symm.trans h.1))
      · exact False.elim ((by decide : (9 : Nat) ≠ 16) (u9.symm.trans h.1))
      · exact False.elim ((by decide : (9 : Nat) ≠ 16) (u9.symm.trans h.1))
    obtain ⟨t32,_r32,_uh32,_th32,_rh32⟩ :=
      profile_nine_fields _ _ _ _ _ _ _ profile u9 (nineZero u9)
    obtain ⟨u33,t33,_r33,_qCases,p33,matched,lowP34,uh,th,rh⟩ := nineCase u9
    clear ancestorCases profile nineZero nineCase fourteenCase sixteenCase
    clear _r32 _r33 _uh32 _th32 _rh32 _qCases
    have room33 := matched_terminal_room A V 32 1 rooms.1 (Nat.le_of_eq hA0) hGrowA port.2.1
    have room34 := matched_terminal_room A V 33 7 room33 (Nat.le_of_eq hA0) hGrowA matched
    have roomP : 34 < W := Nat.lt_trans room34 (by simpa only [hWV] using Nat.lt_succ_self V)
    have lowU33 : carry U 33 = 0 := by rw [row_low U 32,u9,lowU32]
    have lowT33 : carry (T U L) 33 = 1 := by rw [row_low (T U L) 32,t32,lowT32]
    have lowU34 : carry U 34 = 0 := by rw [row_low U 33,u33,lowU33]
    have lowT34 : carry (T U L) 34 = 1 := by rw [row_low (T U L) 33,t33,lowT33]
    have highValues := three_high_010_large (U 34) (T U L 34) (R U L 34)
      (carry U (L - 35)) (carry (T U L) (L - 35)) (carry (R U L) (L - 35))
      (hU.2.2.1 34 rooms.2) aBit bBit cBit
      (by simpa only [uh] using backU) (by simpa only [th] using backT)
      (by simpa only [rh,q1] using backR)
      (by simpa only [lowU34,Nat.add_zero] using emitT) (by simpa only [lowT34] using emitR)
    have pBound : P 34 ≤ 17 := by
      simpa only [Nat.reduceAdd] using
        (matched_next_numeric_bounds A P V 33 7 hA room34 hGrowA hAP (by decide) matched).2
    have pBack : carry P (W - 34) = (P 34 + carry P (W - 35)) / 10 := row_high P W 34 hP roomP
    have pEmit : U 34 = P 34 % 10 + (8 + carry P (W - 34)) % 10 := by
      simpa only [hPU 34 (Nat.lt.step roomP),p33,lowP34,Nat.add_zero,Nat.reduceAdd] using
        row_grow P W 33 hP roomP hGrowP
    have p9 := eight_high_successor_nine (P 34) (carry P (W - 34)) (carry P (W - 35))
      (U 34) pBound pK pE pBack pEmit highValues
    have nextMatched : Matched A V 34 2 := by
      simpa only [Nat.reduceAdd,Nat.reduceSub] using
        matched_next_from_numeric_value A P V 33 7 9 hA room34 hGrowA hAP
          (by decide) matched p9 (by decide) (by decide)
    have lowP35 : carry P 35 = 0 := by rw [row_low P 34,p9,lowP34]
    exact ⟨room34,highValues,p9,nextMatched,lowP35⟩
  have fourteenNext : U 32 = 14 → Q U L 33 ≠ 1 ∧
      (Q U L 33 = 0 →
        U 34 = 9 ∧ T U L 34 = 9 ∧ R U L 34 = 0 ∧ (Q U L 34 = 0 ∨ Q U L 34 = 1) ∧
        carry U (L - 35) = 0 ∧ carry (T U L) (L - 35) = 1 ∧
        carry (R U L) (L - 35) = Q U L 34 ∧
        ((P 34 = 1 ∧ LowerMismatch A V 34 ∧ carry P 35 = 0) ∨
         (P 34 = 10 ∧ Matched A V 34 8 ∧ carry P 35 = 1))) := by
    intro u14
    have port : P 32 = 15 ∧ Matched A V 32 6 ∧ carry P 33 = 1 := by
      rcases ancestorCases with h | h | h | h | h
      · exact False.elim ((by decide : (14 : Nat) ≠ 9) (u14.symm.trans h.1))
      · exact h.2
      · exact False.elim ((by decide : (14 : Nat) ≠ 15) (u14.symm.trans h.1))
      · exact False.elim ((by decide : (14 : Nat) ≠ 16) (u14.symm.trans h.1))
      · exact False.elim ((by decide : (14 : Nat) ≠ 16) (u14.symm.trans h.1))
    obtain ⟨t32,_r32,_q32Cases,_uh32,_th32,_rh32⟩ :=
      profile_fourteen_fields _ _ _ _ _ _ _ profile u14
    obtain ⟨_q32,u33,p33,matched,lowP34,_notThree,profile33⟩ := fourteenCase u14
    clear ancestorCases profile nineZero nineCase fourteenCase sixteenCase nineNext
    clear _r32 _q32Cases _uh32 _th32 _rh32 _q32 _notThree
    have room33 := matched_terminal_room A V 32 6 rooms.1 (Nat.le_of_eq hA0) hGrowA port.2.1
    have room34 := matched_terminal_room A V 33 2 room33 (Nat.le_of_eq hA0) hGrowA matched
    have roomP : 34 < W := Nat.lt_trans room34 (by simpa only [hWV] using Nat.lt_succ_self V)
    have lower := (same_small_matched_eight_ten_next_bounds A P U V W 33 hA hP hWV
      (Nat.le_of_eq hA0) room33 hGrowA hGrowP hAP hPU (Or.inl ⟨p33,matched⟩)).1 p33
    have lowU33 : carry U 33 = 1 := by rw [row_low U 32,u14,lowU32]
    have lowT33 : carry (T U L) 33 = 1 := by rw [row_low (T U L) 32,t32,lowT32]
    have lowU34 : carry U 34 = 1 := by rw [row_low U 33,u33,lowU33]
    have smallResult : (Q U L 33 = 0 ∨ Q U L 33 = 1) →
        Q U L 33 = 0 ∧ U 34 = 9 ∧ T U L 34 = 9 ∧ R U L 34 = 0 ∧
        carry U (L - 35) = 0 ∧ carry (T U L) (L - 35) = 1 ∧ carry (R U L) (L - 35) = Q U L 34 := by
      intro small
      obtain ⟨t33,r33,uh,th,rh⟩ := fourteen_small_fields _ _ _ _ _ _ profile33 small
      have lowT34 : carry (T U L) 34 = 1 := by rw [row_low (T U L) 33,t33,lowT33]
      have lowR34 : carry (R U L) 34 = 0 := by
        have bit := row_bit (R U L) L 33 hR (Nat.le_of_lt (Nat.lt_trans (by decide : 33 < 34) rooms.2))
        rw [row_low (R U L) 33,r33,Nat.zero_add]
        exact Nat.div_eq_of_lt (Nat.lt_of_le_of_lt bit (by decide : 1 < 10))
      have scalar := zero_one_row_profile (U 34) (T U L 34) (R U L 34) (Q U L 34) (Q U L 33)
        (carry U (L - 35)) (carry (T U L) (L - 35)) (carry (R U L) (L - 35))
        lower aBit bBit cBit (by simpa only [uh] using backU) (by simpa only [th] using backT)
        (by simpa only [rh] using backR) (by simpa only [lowU34] using emitT)
        (by simpa only [lowT34] using emitR) (by simpa only [lowR34,Nat.add_zero] using emitQ)
      exact ⟨scalar.2.2.2.1,scalar.1,scalar.2.1,scalar.2.2.1,scalar.2.2.2.2⟩
    refine ⟨?_,?_⟩
    · intro q1
      exact (by decide : (1 : Nat) ≠ 0) (q1.symm.trans (smallResult (Or.inr q1)).1)
    · intro q0
      obtain ⟨_zero,un9,tn9,rn0,a0,b1,cEq⟩ := smallResult (Or.inl q0)
      have qCases := bit_cases (Q U L 34) (by simpa only [cEq] using cBit)
      have bounds : 1 ≤ P 34 ∧ P 34 ≤ 12 := by
        simpa only [Nat.reduceAdd,Nat.reduceSub] using
          matched_next_numeric_bounds A P V 33 2 hA room34 hGrowA hAP (by decide) matched
      have pBack : carry P (W - 34) = (P 34 + carry P (W - 35)) / 10 := row_high P W 34 hP roomP
      have pEmit : U 34 = P 34 % 10 + (8 + carry P (W - 34)) % 10 := by
        simpa only [hPU 34 (Nat.lt.step roomP),p33,lowP34,Nat.add_zero,Nat.reduceAdd] using
          row_grow P W 33 hP roomP hGrowP
      have pCases := eight_nine_next_values (P 34) (carry P (W - 34)) (carry P (W - 35))
        bounds.1 bounds.2 pK pE pBack (by simpa only [un9] using pEmit)
      refine ⟨un9,tn9,rn0,qCases,a0,b1,cEq,?_⟩
      rcases pCases with p1 | p10
      · have lowerMismatch := matched_two_next_one_lower A P V 33 hA room34 hGrowA hAP matched p1
        have lowP35 : carry P 35 = 0 := by rw [row_low P 34,p1,lowP34]
        exact Or.inl ⟨p1,lowerMismatch,lowP35⟩
      · have nextMatched : Matched A V 34 8 := by
          simpa only [Nat.reduceAdd,Nat.reduceSub] using
            matched_next_from_numeric_value A P V 33 2 10 hA room34 hGrowA hAP
              (by decide) matched p10 (by decide) (by decide)
        have lowP35 : carry P 35 = 1 := by rw [row_low P 34,p10,lowP34]
        exact Or.inr ⟨p10,nextMatched,lowP35⟩
  have sixteenNext : U 32 = 16 → U 34 ≤ 9 ∧
      (33 = V → U 34 = 1) ∧
      (Q U L 32 = 10 → U 34 = 0 ∨ U 34 = 1) ∧
      (Q U L 32 = 11 → U 34 = 1 ∨ U 34 = 2 ∨ U 34 = 3 ∨ U 34 = 4 ∨ U 34 = 9) := by
    intro u16
    have ports : (P 32 = 8 ∧ LowerMismatch A V 32 ∧ carry P 33 = 0) ∨
        (P 32 = 17 ∧ Matched A V 32 8 ∧ carry P 33 = 1) := by
      rcases ancestorCases with h | h | h | h | h
      · exact False.elim ((by decide : (16 : Nat) ≠ 9) (u16.symm.trans h.1))
      · exact False.elim ((by decide : (16 : Nat) ≠ 14) (u16.symm.trans h.1))
      · exact False.elim ((by decide : (16 : Nat) ≠ 15) (u16.symm.trans h.1))
      · exact Or.inl ⟨h.2.1,h.2.2.1,h.2.2.2.2⟩
      · exact Or.inr h.2
    obtain ⟨t32,r32,_q32Cases,_uh32,_th32,_rh32⟩ :=
      profile_sixteen_fields _ _ _ _ _ _ _ profile u16
    obtain ⟨u33,t33,r33,p33,_lowP34,uh,th,rh,tenEighteen,_elevenNine,normalNext,lowerNext⟩ := sixteenCase u16
    clear ancestorCases profile nineZero nineCase fourteenCase sixteenCase nineNext fourteenNext
    clear _q32Cases _uh32 _th32 _rh32 _lowP34 _elevenNine
    have lowU33 : carry U 33 = 1 := by rw [row_low U 32,u16,lowU32]
    have lowT33 : carry (T U L) 33 = 1 := by rw [row_low (T U L) 32,t32,lowT32]
    have lowR33 : carry (R U L) 33 = 0 := by rw [row_low (R U L) 32,r32,lowR32]
    have lowU34 : carry U 34 = 1 := by rw [row_low U 33,u33,lowU33]
    have lowT34 : carry (T U L) 34 = 1 := by rw [row_low (T U L) 33,t33,lowT33]
    have lowR34 : carry (R U L) 34 = 0 := by rw [row_low (R U L) 33,r33,lowR33]
    have boundary : 33 = V → U 34 = 1 := by
      intro edge
      have width : L = 35 := calc
        L = (V + 1) + 1 := hLW.trans (congrArg (fun n : Nat => n + 1) hWV)
        _ = 35 := by rw [← edge]
      have first := same_two_growing_outer_one A P U V W hA hP hA0 hGrowA hGrowP hAP hPU
      have mirror := hU.2.2.2.1 34 rooms.2
      simpa only [width,Nat.reduceSub,first] using mirror
    have upper : U 34 ≤ 9 := by
      rcases ports with port | port
      · rcases lowerNext port.1 with ⟨room33,matched⟩ | edge
        · exact (same_small_matched_eight_ten_next_bounds A P U V W 33 hA hP hWV
            (Nat.le_of_eq hA0) room33 hGrowA hGrowP hAP hPU (Or.inr ⟨p33,Or.inl matched⟩)).2 p33
        · simpa only [boundary edge] using (by decide : (1 : Nat) ≤ 9)
      · obtain ⟨room33,matched⟩ := normalNext port.1
        exact (same_small_matched_eight_ten_next_bounds A P U V W 33 hA hP hWV
          (Nat.le_of_eq hA0) room33 hGrowA hGrowP hAP hPU (Or.inr ⟨p33,Or.inr matched⟩)).2 p33
    have small := zero_zero_row_small (U 34) (T U L 34) (carry U (L - 35)) (carry (T U L) (L - 35))
      upper aBit bBit (by simpa only [uh] using backU) (by simpa only [th] using backT)
      (by simpa only [lowU34] using emitT)
    refine ⟨upper,boundary,?_,?_⟩
    · intro q10
      have q18 := tenEighteen q10
      have future := future_eighteen_excludes_four_thirteen_eighteen (Q U L) L 33
        hQ hB rooms.2 hcQ hcB hcC hsmall q18
      have bound := zero_zero_zero_non_eighteen_small (U 34) (T U L 34) (R U L 34) (Q U L 34)
        (carry U (L - 35)) (carry (T U L) (L - 35)) (carry (R U L) (L - 35))
        upper aBit bBit cBit (by simpa only [uh] using backU) (by simpa only [th] using backT)
        (by simpa only [rh,q10,Nat.reduceSub] using backR)
        (by simpa only [lowU34] using emitT) (by simpa only [lowT34] using emitR)
        (by simpa only [lowR34,Nat.add_zero] using emitQ) future.2.2
      exact bit_cases (U 34) bound
    · intro q11
      have positive := zero_zero_one_positive (U 34) (T U L 34) (R U L 34)
        (carry U (L - 35)) (carry (T U L) (L - 35)) (carry (R U L) (L - 35))
        aBit bBit cBit (by simpa only [rh,q11,Nat.reduceSub] using backR)
        (by simpa only [lowU34] using emitT) (by simpa only [lowT34] using emitR)
      exact small_positive_cases (U 34) positive small
  exact ⟨nineNext,fourteenNext,sixteenNext⟩

#print axioms same_small_matched_eight_ten_next_bounds
#print axioms same_u26_nine_one_fourteen_upper_ten_eleven_column34_restrictions
end P196.Research.UpperTenElevenColumn34Restrictions
