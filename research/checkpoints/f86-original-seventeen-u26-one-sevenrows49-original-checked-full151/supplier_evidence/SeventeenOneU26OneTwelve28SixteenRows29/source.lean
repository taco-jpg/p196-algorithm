import SeventeenOneU26OneNine27Transitions2829
import TwoDoubleGrowthPort
import SeventeenOneU26OneFourFutureTails30
import SeventeenOneU26OneNineTwoFutureLower30

namespace P196.Research.SeventeenOneU26OneTwelve28SixteenRows29
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.SeventeenOneU26OneNine27Scalar2829
open P196.Research.SeventeenOneU26OneNine27Transitions2829
open P196.Research.TwoDoubleGrowthPort
open P196.Research.SeventeenOneU26OneFourFutureTails30
open P196.Research.SeventeenOneU26OneNineTwoFutureLower30
open P196.Research.SeventeenOneU26OneForward27
open P196.Research.SeventeenOneU26OneNine27FutureFrame28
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

private theorem one_zero_one_small (u t r q a b c : Nat)
    (hUpper : u≤12) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (hu : (u+a)/10=1) (ht : (t+b)/10=0) (hr : (r+c)/10=1)
    (et : t=u%10+(u+a)%10) (er : r=(t+1)%10+(t+b)%10)
    (eq : q=r%10+(r+c)%10) : q≤9 := by
  have hU : u=9 ∨ u=10 ∨ u=11 ∨ u=12 := by omega
  have hA : a=0 ∨ a=1 := by omega
  have hB : b=0 ∨ b=1 := by omega
  have hC : c=0 ∨ c=1 := by omega
  rcases hU with hU | hU | hU | hU <;> rcases hA with hA | hA <;>
    rcases hB with hB | hB <;> rcases hC with hC | hC <;>
    subst u a b c <;> simp only [Nat.reduceAdd,Nat.reduceMod] at et <;> subst t <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at er <;> subst r <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at eq <;> subst q <;> omega

private theorem three_zero_eighteen (u t r q a b c : Nat)
    (hLower : 4≤u) (ha : a≤1) (hb : b≤1)
    (hu : (u+a)/10=0) (ht : (t+b)/10=0) (hr : (r+c)/10=0)
    (et : t=u%10+(u+a)%10) (er : r=(t+1)%10+(t+b)%10)
    (eq : q=r%10+(r+c)%10) : q=18 := by
  have hSmall := two_zero_small u t a b hu ht et
  have hU : u=4 := by omega
  subst u
  have hA : a=0 ∨ a=1 := by omega
  have hB : b=0 ∨ b=1 := by omega
  have hAB : a=1 ∧ b=0 := by
    rcases hA with hA | hA <;> rcases hB with hB | hB <;>
      subst a b <;> simp only [Nat.reduceAdd,Nat.reduceMod] at et <;> subst t <;>
      simp only [Nat.reduceAdd,Nat.reduceMod] at er <;> subst r <;> omega
  rcases hAB with ⟨rfl,rfl⟩
  have hT : t=9 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using et
  subst t
  have hR : r=9 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using er
  subst r
  have hC : c=0 := by omega
  subst c
  simpa only [Nat.reduceAdd,Nat.reduceMod] using eq

private theorem low_one_three_zero_false (u t r a b c : Nat)
    (hLower : 7≤u) (ha : a≤1) (hb : b≤1)
    (hu : (u+a)/10=0) (ht : (t+b)/10=0) (hr : (r+c)/10=0)
    (et : t=(u+1)%10+(u+a)%10) (er : r=t%10+(t+b)%10) : False := by
  have hU : u=7 ∨ u=8 ∨ u=9 := by omega
  have hA : a=0 ∨ a=1 := by omega
  have hB : b=0 ∨ b=1 := by omega
  rcases hU with hU | hU | hU <;> rcases hA with hA | hA <;> rcases hB with hB | hB <;>
    subst u a b <;> simp only [Nat.reduceAdd,Nat.reduceMod] at et <;> subst t <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at er <;> subst r <;> omega

private def TwelveCandidates29 : List (Nat × (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) :=
  [
    (18,(3,7,14,9,0,0,1)),
    (18,(3,7,15,10,0,1,0)),
    (18,(3,7,15,11,0,1,1)),
    (18,(3,8,17,14,1,1,0)),
    (18,(3,8,17,15,1,1,1)),
    (18,(4,9,18,16,0,0,0)),
    (18,(9,9,18,16,0,0,0)),
    (9,(4,9,9,9,0,1,0)),
    (9,(4,10,0,1,1,0,0)),
    (9,(4,10,0,2,1,0,1)),
    (9,(4,10,1,4,1,1,1)),
    (9,(5,11,2,5,0,0,0)),
    (9,(5,11,2,6,0,0,1)),
    (9,(5,11,3,7,0,1,0)),
    (9,(5,12,4,9,1,0,0)),
    (9,(5,12,4,10,1,0,1)),
    (9,(5,12,5,11,1,1,0)),
    (9,(6,13,6,13,0,0,0)),
    (9,(6,14,9,9,1,1,0)),
    (9,(9,9,9,9,0,1,0))
  ]

def TwelveSurvivors29 : List (Nat × (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) :=
  [
    (18,(3,7,14,9,0,0,1)),
    (18,(3,7,15,10,0,1,0)),
    (18,(3,7,15,11,0,1,1)),
    (18,(3,8,17,14,1,1,0)),
    (18,(3,8,17,15,1,1,1)),
    (18,(4,9,18,16,0,0,0)),
    (9,(4,9,9,9,0,1,0)),
    (9,(4,10,0,1,1,0,0)),
    (9,(5,11,2,5,0,0,0)),
    (9,(5,11,2,6,0,0,1)),
    (9,(5,11,3,7,0,1,0)),
    (9,(5,12,4,9,1,0,0)),
    (9,(5,12,4,10,1,0,1)),
    (9,(5,12,5,11,1,1,0)),
    (9,(6,14,9,9,1,1,0)),
    (9,(9,9,9,9,0,1,0))
  ]

private theorem table_twelve (t0 r0 q0 a0 b0 c0 u t r q a b c : Nat)
    (h : ((12,t0,r0,q0,a0,b0,c0),(u,t,r,q,a,b,c)) ∈ allowedPairs) :
    (q0,(u,t,r,q,a,b,c)) ∈ TwelveCandidates29 ∧ t0=4 := by
  simp [allowedPairs] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> simp_all [TwelveCandidates29]

private theorem select_twelve (q0 u t r q a b c v tt rr qq x y z n : Nat)
    (h : (q0,(u,t,r,q,a,b,c)) ∈ TwelveCandidates29)
    (hFour : u=4 → v≤12) (hSix : u=6 → 4≤v) (hNine : u=9 → 7≤v)
    (hNextLarge : q0=9 → q=2 → 10≤qq)
    (hx : x≤1) (hy : y≤1) (hz : z≤1) (hn : n≤1)
    (hu : a=(v+x)/10) (ht : b=(tt+y)/10) (hr : c=(rr+z)/10)
    (et : tt=(v+(u+1)/10)%10+(v+x)%10)
    (er : rr=(tt+t/10)%10+(tt+y)%10)
    (eq : qq=(rr+(r+n)/10)%10+(rr+z)%10)
    (hBad : ¬((q0=11 ∧ q=18 ∧ qq=18) ∨ (q0=9 ∧ q=2 ∧ qq=9) ∨
      (q0=18 ∧ q=16 ∧ qq=18) ∨ (q0=9 ∧ q=13 ∧ qq=18))) :
    (q0,(u,t,r,q,a,b,c)) ∈ TwelveSurvivors29 := by
  simp [TwelveCandidates29] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  all_goals first
    | exact (by decide)
    | (have hN : n=0 ∨ n=1 := by omega
       rcases hN with rfl | rfl
       all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] at et er eq
       all_goals first
         | (have hUpper := hFour rfl
            have hLarge := one_one_one_large v tt rr x y z hx hy hz hu.symm ht.symm hr.symm et er
            exact False.elim (by omega))
         | (have hUpper := hFour rfl
            have hQ := one_zero_one_small v tt rr qq x y z hUpper hx hy hz hu.symm ht.symm hr.symm et er eq
            have hLarge := hNextLarge rfl rfl
            exact False.elim (by omega))
         | (have hLower := hSix rfl
            have hQ := three_zero_eighteen v tt rr qq x y z hLower hx hy hu.symm ht.symm hr.symm et er eq
            exact False.elim (hBad (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,hQ⟩)))))
         | (have hLower := hNine rfl
            exact False.elim (low_one_three_zero_false v tt rr x y z hLower hx hy hu.symm ht.symm hr.symm et er)))

theorem same_u26_one_twelve28_sixteen_rows29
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
    (hRh26 : carry (R U L) (L - 26) = 1) (hU26 : U 26 = 1) (hU27nine : U 27 = 9) : U 28 = 12 →
    (Q U L 28,(U 29,T U L 29,R U L 29,Q U L 29,carry U (L - 30),
      carry (T U L) (L - 30),carry (R U L) (L - 30))) ∈ TwelveSurvivors29 := by
  intro hU28
  obtain ⟨hV30,hL32,hA28U,hP28U,hAl29,hPl29,_,hPairs⟩ :=
    same_u26_one_nine27_pairs28_29 A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine
  rw [hU28] at hPairs
  obtain ⟨hCandidates,hT28⟩ := table_twelve _ _ _ _ _ _ _ _ _ _ _ _ _ hPairs
  have hA28 : A 28=12 := hA28U.trans hU28
  have hP28 : P 28=2 := Nat.add_right_cancel (show P 28+10=2+10 from hP28U.trans hU28)
  have hPort := same_two_double_growth_port A P U V W 28 hA hP hWV
    (Nat.lt_of_lt_of_le (by decide : 29<30) hV30) hGrowA hGrowP hAP hPU hA28 hAl29 hP28 hPl29
  have h28L : 28≤L := Nat.le_trans (by decide : 28≤32) hL32
  have h29L : 29≤L := Nat.le_trans (by decide : 29≤32) hL32
  have h30L : 30<L := Nat.lt_of_lt_of_le (by decide : 30<32) hL32
  have ub28 := row_bit U L 28 hU h28L
  have tb28 := row_bit (T U L) L 28 hT h28L
  have rn29 := row_bit (R U L) L 29 hR h29L
  have ul29 : carry U 29=1 := by rw [row_low U 28,hU28]; omega
  have tl29 : carry (T U L) 29=0 := by
    rw [row_low (T U L) 28,hT28]
    exact Nat.div_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left tb28 4) (by decide : 4+1<10))
  have ul30 : carry U 30=(U 29+1)/10 := by rw [row_low U 29,ul29]
  have tl30 : carry (T U L) 30=T U L 29/10 := by rw [row_low (T U L) 29,tl29,Nat.add_zero]
  have rl30 : carry (R U L) 30=(R U L 29+carry (R U L) 29)/10 := row_low (R U L) 29
  have ub31 := row_bit U L (L-31) hU (Nat.sub_le L 31)
  have tb31 := row_bit (T U L) L (L-31) hT (Nat.sub_le L 31)
  have rb31 := row_bit (R U L) L (L-31) hR (Nat.sub_le L 31)
  have hu30 := row_high U L 30 hU h30L
  have ht30 := row_high (T U L) L 30 hT h30L
  have hr30 := row_high (R U L) L 30 hR h30L
  have et30 : T U L 30=(U 30+(U 29+1)/10)%10+(U 30+carry U (L-31))%10 := by
    simpa only [T,ul30] using row_ng U L 30 hU h30L hcU
  have er30 : R U L 30=(T U L 30+T U L 29/10)%10+(T U L 30+carry (T U L) (L-31))%10 := by
    simpa only [R,tl30] using row_ng (T U L) L 30 hT h30L hcT
  have eq30 : Q U L 30=(R U L 30+(R U L 29+carry (R U L) 29)/10)%10+(R U L 30+carry (R U L) (L-31))%10 := by
    simpa only [Q,rl30] using row_ng (R U L) L 30 hR h30L hcR
  have hRows27 := same_u26_one_forward27 A P U V W L hA hP hU hT hR hQ hB hV hWV hLW
    hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall
    hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26
  have hSelected : T U L 27 = 9 ∧ R U L 27 = 18 ∧ Q U L 27 = 16 ∧
      carry U (L - 28) = 1 ∧ carry (T U L) (L - 28) = 0 ∧ carry (R U L) (L - 28) = 0 := by
    rcases hRows27.2.2 with h | h | h | h | h | h
    · exact h.2.2.2
    all_goals have he := h.2.2.1; rw [hU27nine] at he; contradiction
  obtain ⟨hT27, hR27, hQ27, hUh28, hTh28, hRh28⟩ := hSelected
  have hRows26 := P196.Research.SeventeenOneNineNineColumn26.same_nine_nine_forward26_seven_rows
    U L hU hT hR hQ hB (Nat.le_trans (by decide : 27 ≤ 32) hL32) hcU hcT hcR hcQ hcB hcC hsmall
    hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26
  have hSel26 : T U L 26 = 4 ∧ Q U L 26 = 9 := by
    rcases hRows26 with h | h | h | h | h | h | h
    · exact ⟨h.2.1,h.2.2.2.1⟩
    all_goals have he := h.1; rw [hU26] at he; contradiction
  obtain ⟨hT26,hQ26⟩ := hSel26

  obtain ⟨ql28,bl28,cl28⟩ := future_low28 (Q U L) L hQ hB
    (Nat.le_trans (by decide : 30 ≤ 32) hL32) hcQ hcB hcC hsmall
    hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hQ26 hQ27
  have hBad := future_four_bad_tails (Q U L) L hQ hB
    (Nat.le_trans (by decide : 31≤32) hL32) hcQ hcB hcC hsmall hQ27 ql28 bl28 cl28
  have hNextLarge := future_sixteen_nine_two_lower30 (Q U L) L hQ hB
    (Nat.le_trans (by decide : 31≤32) hL32) hcQ hcB hcC hsmall hQ27 ql28 bl28 cl28
  exact select_twelve _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hCandidates
    (fun h => (hPort.1 h).2) (fun h => (hPort.2.1 h).2) (fun h => (hPort.2.2 h).2)
    hNextLarge ub31 tb31 rb31 rn29 hu30 ht30 hr30 et30 er30 eq30 hBad

#print axioms same_u26_one_twelve28_sixteen_rows29
end P196.Research.SeventeenOneU26OneTwelve28SixteenRows29
