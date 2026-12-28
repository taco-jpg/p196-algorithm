import SeventeenOneU26OneQ28TwoExclusion
import ZeroDoubleGrowthPort

namespace P196.Research.SeventeenOneU26OneTen28SixteenRows29
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.SeventeenOneU26OneNine27Scalar2829
open P196.Research.SeventeenOneU26OneNine27Transitions2829
open P196.Research.SeventeenOneU26OneNine27TenNineExclusion
open P196.Research.SeventeenOneU26OneQ28TwoExclusion
open P196.Research.ZeroDoubleGrowthPort
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096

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

private theorem one_one_one_large (u t r a b c : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hu : (u + a) / 10 = 1) (ht : (t + b) / 10 = 1) (hr : (r + c) / 10 = 1)
    (et : t = u % 10 + (u + a) % 10)
    (er : r = (t + 1) % 10 + (t + b) % 10) : 17 ≤ u := by
  by_cases h : 17 ≤ u
  · exact h
  have hU : u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 ∨ u = 13 ∨ u = 14 ∨ u = 15 ∨ u = 16 := by omega
  have hA : a = 0 ∨ a = 1 := by omega
  rcases hU with hU | hU | hU | hU | hU | hU | hU | hU <;> rcases hA with hA | hA <;>
    subst u a <;> simp only [Nat.reduceAdd,Nat.reduceMod] at et <;> subst t <;> omega

private theorem two_zero_small (u t a b : Nat)
    (hu : (u + a) / 10 = 0) (ht : (t + b) / 10 = 0)
    (et : t = u % 10 + (u + a) % 10) : u ≤ 4 := by
  have h0 : u < 10 := by omega
  have h1 : u + a < 10 := by omega
  rw [Nat.mod_eq_of_lt h0,Nat.mod_eq_of_lt h1] at et
  omega

private theorem zero_one_zero_small (u t r a b c : Nat)
    (hu : (u + a) / 10 = 0) (ht : (t + b) / 10 = 1) (hr : (r + c) / 10 = 0)
    (et : t = u % 10 + (u + a) % 10)
    (er : r = (t + 1) % 10 + (t + b) % 10) : u ≤ 7 := by
  have h0 : u < 10 := by omega
  have h1 : u + a < 10 := by omega
  rw [Nat.mod_eq_of_lt h0,Nat.mod_eq_of_lt h1] at et
  have hT : t ≤ 18 := by omega
  omega

private def TenCandidates29 : List (Nat × (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) :=
  [
    (3,(4,10,0,1,1,0,1)),
    (3,(4,10,1,2,1,1,0)),
    (3,(4,10,1,3,1,1,1)),
    (3,(5,11,3,6,0,1,0)),
    (3,(5,11,3,7,0,1,1)),
    (3,(5,12,4,8,1,0,0)),
    (3,(5,12,5,10,1,1,0)),
    (3,(5,12,5,11,1,1,1)),
    (3,(6,13,6,12,0,0,0)),
    (3,(6,13,7,15,0,1,1)),
    (3,(6,14,8,16,1,0,0)),
    (3,(6,14,8,17,1,0,1)),
    (4,(4,9,9,9,0,1,1)),
    (4,(6,14,9,9,1,1,1)),
    (4,(7,15,10,0,0,0,0)),
    (4,(7,15,10,1,0,0,1)),
    (4,(7,15,11,2,0,1,0)),
    (4,(7,16,12,5,1,0,1)),
    (4,(7,16,13,6,1,1,0)),
    (4,(7,16,13,7,1,1,1)),
    (4,(8,17,14,9,0,0,1)),
    (4,(8,17,15,10,0,1,0)),
    (4,(8,17,15,11,0,1,1)),
    (4,(8,18,17,14,1,1,0)),
    (4,(8,18,17,15,1,1,1)),
    (4,(9,9,9,9,0,1,1))
  ]

def TenSurvivors29 : List (Nat × (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) :=
  [
    (3,(4,10,0,1,1,0,1)),
    (3,(4,10,1,2,1,1,0)),
    (3,(5,11,3,6,0,1,0)),
    (3,(5,11,3,7,0,1,1)),
    (3,(5,12,4,8,1,0,0)),
    (3,(5,12,5,10,1,1,0)),
    (3,(6,13,7,15,0,1,1)),
    (3,(6,14,8,16,1,0,0)),
    (3,(6,14,8,17,1,0,1)),
    (4,(4,9,9,9,0,1,1)),
    (4,(7,16,12,5,1,0,1)),
    (4,(7,16,13,6,1,1,0)),
    (4,(7,16,13,7,1,1,1)),
    (4,(8,17,15,11,0,1,1)),
    (4,(8,18,17,14,1,1,0)),
    (4,(8,18,17,15,1,1,1))
  ]

private theorem table_ten_candidates (t0 r0 q0 a0 b0 c0 u t r q a b c : Nat)
    (h : ((10,t0,r0,q0,a0,b0,c0),(u,t,r,q,a,b,c)) ∈ allowedPairs) (hTwo : q0 ≠ 2) :
    (q0,(u,t,r,q,a,b,c)) ∈ TenCandidates29 := by
  simp [allowedPairs] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> simp_all [TenCandidates29]

private theorem table_ten_incoming (t0 r0 q0 a0 b0 c0 u t r q a b c : Nat)
    (h : ((10,t0,r0,q0,a0,b0,c0),(u,t,r,q,a,b,c)) ∈ allowedPairs) (hTwo : q0 ≠ 2) :
    t0 = 0 ∧ r0 = 1 := by
  simp [allowedPairs] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega

private theorem ten_candidate_bounds (q0 u t r q a b c : Nat)
    (h : (q0,(u,t,r,q,a,b,c)) ∈ TenCandidates29) : 4 ≤ u ∧ u ≤ 9 := by
  simp [TenCandidates29] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega

private theorem select_ten_survivors (q0 u t r q a b c v tt rr x y z : Nat)
    (h : (q0,(u,t,r,q,a,b,c)) ∈ TenCandidates29) (hNotNine : u ≠ 9)
    (hLower : u + 1 ≤ v) (hUpper : v ≤ u + 10)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hu : a = (v + x) / 10) (ht : b = (tt + y) / 10) (hr : c = (rr + z) / 10)
    (et : tt = v % 10 + (v + x) % 10)
    (er : rr = (tt + t / 10) % 10 + (tt + y) % 10) :
    (q0,(u,t,r,q,a,b,c)) ∈ TenSurvivors29 := by
  simp [TenCandidates29] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  all_goals first
    | exact (by decide)
    | exact False.elim (hNotNine rfl)
    | (have hLarge := one_one_one_large v tt rr x y z hx hy hz hu.symm ht.symm hr.symm et
          (by simpa only [Nat.reduceDiv] using er)
       exact False.elim (by omega))
    | (have hSmall := two_zero_small v tt x y hu.symm ht.symm et
       exact False.elim (by omega))
    | (have hSmall := zero_one_zero_small v tt rr x y z hu.symm ht.symm hr.symm et
          (by simpa only [Nat.reduceDiv] using er)
       exact False.elim (by omega))

theorem same_u26_one_ten28_sixteen_rows29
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
    (hRh26 : carry (R U L) (L - 26) = 1) (hU26 : U 26 = 1) (hU27nine : U 27 = 9) : U 28 = 10 →
    (Q U L 28,(U 29,T U L 29,R U L 29,Q U L 29,carry U (L - 30),
      carry (T U L) (L - 30),carry (R U L) (L - 30))) ∈ TenSurvivors29 := by
  intro hU28
  obtain ⟨hV30,hL32,hA28U,hP28U,hAl29,hPl29,_,hPairs⟩ :=
    same_u26_one_nine27_pairs28_29 A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine
  have hNotTwo := same_u26_one_nine27_q28_two_excluded A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine
  have hNotNine := same_u26_one_nine27_ten_nine_excluded A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine hU28
  rw [hU28] at hPairs
  have hCandidates := table_ten_candidates _ _ _ _ _ _ _ _ _ _ _ _ _ hPairs hNotTwo
  obtain ⟨hT28,hR28⟩ := table_ten_incoming _ _ _ _ _ _ _ _ _ _ _ _ _ hPairs hNotTwo
  obtain ⟨hU29lower,hU29upper⟩ := ten_candidate_bounds _ _ _ _ _ _ _ _ hCandidates
  have hU29eight : U 29 ≤ 8 := by omega
  have hA28 : A 28 = 10 := hA28U.trans hU28
  have hP28 : P 28 = 0 := Nat.add_right_cancel
    (show P 28 + 10 = 0 + 10 from hP28U.trans hU28)
  have hPort := same_zero_double_growth_port A P U V W 28 hA hP hWV
    (Nat.lt_of_lt_of_le (by decide : 29 < 30) hV30) hGrowA hGrowP hAP hPU
    hA0 hA28 hAl29 hP28 hPl29 (Nat.lt_of_lt_of_le (by decide : 0 < 4) hU29lower)
  have hUpper : U 30 ≤ U 29 + 10 := hPort.2.1 ⟨Nat.le_trans (by decide : 1 ≤ 4) hU29lower,hU29eight⟩
  have hLower : U 29 + 1 ≤ U 30 := hPort.2.2.1 ⟨Nat.le_trans (by decide : 3 ≤ 4) hU29lower,hU29eight⟩
  have h28L : 28 ≤ L := Nat.le_trans (by decide : 28 ≤ 32) hL32
  have h30L : 30 < L := Nat.lt_of_lt_of_le (by decide : 30 < 32) hL32
  have ub28 := row_bit U L 28 hU h28L
  have tb28 := row_bit (T U L) L 28 hT h28L
  have ul29 : carry U 29 = 1 := by rw [row_low U 28,hU28]; omega
  have tl29 : carry (T U L) 29 = 0 := by
    rw [row_low (T U L) 28,hT28,Nat.zero_add]
    exact Nat.div_eq_of_lt (Nat.lt_of_le_of_lt tb28 (by decide : 1 < 10))
  have ul30 : carry U 30 = 0 := by
    rw [row_low U 29,ul29]
    exact Nat.div_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_right hU29eight 1) (by decide : 8 + 1 < 10))
  have tl30 : carry (T U L) 30 = T U L 29 / 10 := by rw [row_low (T U L) 29,tl29,Nat.add_zero]
  have ub31 := row_bit U L (L - 31) hU (Nat.sub_le L 31)
  have tb31 := row_bit (T U L) L (L - 31) hT (Nat.sub_le L 31)
  have rb31 := row_bit (R U L) L (L - 31) hR (Nat.sub_le L 31)
  have hu30 := row_high U L 30 hU h30L
  have ht30 := row_high (T U L) L 30 hT h30L
  have hr30 := row_high (R U L) L 30 hR h30L
  have et30 : T U L 30 = U 30 % 10 + (U 30 + carry U (L - 31)) % 10 := by
    simpa only [T,ul30,Nat.add_zero] using row_ng U L 30 hU h30L hcU
  have er30 : R U L 30 = (T U L 30 + T U L 29 / 10) % 10 + (T U L 30 + carry (T U L) (L - 31)) % 10 := by
    simpa only [R,tl30] using row_ng (T U L) L 30 hT h30L hcT
  exact select_ten_survivors _ _ _ _ _ _ _ _ _ _ _ _ _ _ hCandidates hNotNine
    hLower hUpper ub31 tb31 rb31 hu30 ht30 hr30 et30 er30

#print axioms same_u26_one_ten28_sixteen_rows29
end P196.Research.SeventeenOneU26OneTen28SixteenRows29
