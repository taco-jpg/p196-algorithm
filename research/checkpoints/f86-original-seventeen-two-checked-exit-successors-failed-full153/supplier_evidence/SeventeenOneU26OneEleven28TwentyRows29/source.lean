import SeventeenOneU26OneEleven28TwentyOneRows29
import SeventeenOneU26OneFourFutureTails30

namespace P196.Research.SeventeenOneU26OneEleven28TwentyRows29
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.SeventeenOneU26OneNine27Scalar2829
open P196.Research.SeventeenOneU26OneNine27Transitions2829
open P196.Research.OneDoubleGrowthPort
open P196.Research.SeventeenOneU26OneEleven28TwentyOneRows29
open P196.Research.SeventeenOneU26OneFourFutureTails30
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

def ElevenTwentyRows29 : List (Nat × (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) :=
  [
    (11,(4,9,9,18,0,1,0)),
    (11,(5,11,3,7,0,1,1)),
    (11,(5,12,4,8,1,0,0)),
    (11,(6,14,8,16,1,0,0)),
    (11,(6,14,8,17,1,0,1)),
    (11,(6,14,9,18,1,1,0)),
    (12,(7,15,11,2,0,1,0)),
    (12,(7,15,11,3,0,1,1)),
    (12,(7,16,13,6,1,1,0)),
    (12,(8,17,15,11,0,1,1)),
    (12,(8,18,16,12,1,0,0)),
    (12,(8,18,17,15,1,1,1)),
    (13,(9,0,0,0,1,0,0)),
    (13,(9,0,0,1,1,0,1)),
    (13,(9,0,1,2,1,1,0)),
    (13,(10,2,5,10,1,1,0)),
    (13,(10,2,5,11,1,1,1)),
    (13,(11,3,7,14,0,1,0)),
    (13,(11,3,7,15,0,1,1)),
    (13,(11,4,8,16,1,0,0))
  ]

private theorem removed_row (t r q a b c : Nat)
    (h : (11,(9,t,r,q,a,b,c)) ∈ ElevenSurvivors29) :
    t=9 ∧ r=9 ∧ q=18 ∧ a=0 ∧ b=1 ∧ c=0 := by
  simpa [ElevenSurvivors29] using h

private theorem incoming_removed (t0 r0 a0 b0 c0 a b c : Nat)
    (h : ((11,t0,r0,11,a0,b0,c0),(9,9,9,18,a,b,c)) ∈ allowedPairs) :
    t0=2 ∧ r0=5 := by
  simp [allowedPairs] at h
  exact ⟨h.1.1,h.1.2.1⟩

private theorem nine_zero_one_zero (u t r q a b c : Nat)
    (hLower : 9 ≤ u) (hb : b ≤ 1)
    (hu : (u+a)/10=0) (ht : (t+b)/10=1) (hr : (r+c)/10=0)
    (et : t=(u+1)%10+(u+a)%10) (er : r=t%10+(t+b)%10)
    (eq : q=r%10+(r+c)%10) : q=18 := by
  have hU : u=9 ∧ a=0 := by omega
  rcases hU with ⟨rfl,rfl⟩
  have hT : t=9 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using et
  subst t
  have hB : b=1 := by omega
  subst b
  have hR : r=9 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using er
  subst r
  have hC : c=0 := by omega
  subst c
  simpa only [Nat.reduceAdd,Nat.reduceMod] using eq

private theorem table_twenty (q0 u t r q a b c : Nat)
    (h : (q0,(u,t,r,q,a,b,c)) ∈ ElevenSurvivors29) (hNo : ¬(q0=11 ∧ u=9)) :
    (q0,(u,t,r,q,a,b,c)) ∈ ElevenTwentyRows29 := by
  simp [ElevenSurvivors29] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> simp_all [ElevenTwentyRows29]

theorem same_u26_one_eleven28_twenty_rows29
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
    (hRh26 : carry (R U L) (L - 26) = 1) (hU26 : U 26 = 1) (hU27nine : U 27 = 9) : U 28 = 11 →
    (Q U L 28,(U 29,T U L 29,R U L 29,Q U L 29,carry U (L - 30),
      carry (T U L) (L - 30),carry (R U L) (L - 30))) ∈ ElevenTwentyRows29 := by
  intro hU28
  have hRows := same_u26_one_eleven28_twentyone_rows29 A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine hU28
  by_cases hRemoved : Q U L 28=11 ∧ U 29=9
  · obtain ⟨hQ28,hU29⟩ := hRemoved
    have hReduced := hRows
    rw [hQ28,hU29] at hReduced
    obtain ⟨hT29,hR29,hQ29,hUh30,hTh30,hRh30⟩ := removed_row _ _ _ _ _ _ hReduced
    obtain ⟨hV30,hL32,hA28U,hP28U,hAl29,hPl29,_,hPairs⟩ :=
      same_u26_one_nine27_pairs28_29 A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine
    rw [hU28,hQ28,hU29,hT29,hR29,hQ29] at hPairs
    obtain ⟨hT28,hR28⟩ := incoming_removed _ _ _ _ _ _ _ _ hPairs
    have hA28 : A 28=11 := hA28U.trans hU28
    have hP28 : P 28=1 := Nat.add_right_cancel
      (show P 28+10=1+10 from hP28U.trans hU28)
    have hPort := same_one_double_growth_port A P U V W 28 hA hP hWV
      (Nat.lt_of_lt_of_le (by decide : 29 < 30) hV30) hGrowA hGrowP hAP hPU
      hA0 hA28 hAl29 hP28 hPl29 (by simpa only [hU29] using (by decide : 5 ≤ 9))
    have hLower : 9 ≤ U 30 := by
      have he := hPort.2.1 ⟨by simpa only [hU29] using (by decide : 5 ≤ 9),by simpa only [hU29] using (by decide : 9 ≤ 9)⟩
      simpa only [hU29] using he.1
    have h28L : 28 ≤ L := Nat.le_trans (by decide : 28 ≤ 32) hL32
    have h30L : 30 < L := Nat.lt_of_lt_of_le (by decide : 30 < 32) hL32
    have ub28 := row_bit U L 28 hU h28L
    have tb28 := row_bit (T U L) L 28 hT h28L
    have rb28 := row_bit (R U L) L 28 hR h28L
    have ul29 : carry U 29=1 := by rw [row_low U 28,hU28]; omega
    have tl29 : carry (T U L) 29=0 := by
      rw [row_low (T U L) 28,hT28]
      exact Nat.div_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left tb28 2) (by decide : 2+1<10))
    have rl29 : carry (R U L) 29=0 := by
      rw [row_low (R U L) 28,hR28]
      exact Nat.div_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left rb28 5) (by decide : 5+1<10))
    have ul30 : carry U 30=1 := by rw [row_low U 29,hU29,ul29]
    have tl30 : carry (T U L) 30=0 := by rw [row_low (T U L) 29,hT29,tl29]
    have rl30 : carry (R U L) 30=0 := by rw [row_low (R U L) 29,hR29,rl29]
    have tb31 := row_bit (T U L) L (L-31) hT (Nat.sub_le L 31)
    have hu30 := row_high U L 30 hU h30L
    have ht30 := row_high (T U L) L 30 hT h30L
    have hr30 := row_high (R U L) L 30 hR h30L
    have et30 : T U L 30=(U 30+1)%10+(U 30+carry U (L-31))%10 := by
      simpa only [T,ul30] using row_ng U L 30 hU h30L hcU
    have er30 : R U L 30=T U L 30%10+(T U L 30+carry (T U L) (L-31))%10 := by
      simpa only [R,tl30,Nat.add_zero] using row_ng (T U L) L 30 hT h30L hcT
    have eq30 : Q U L 30=R U L 30%10+(R U L 30+carry (R U L) (L-31))%10 := by
      simpa only [Q,rl30,Nat.add_zero] using row_ng (R U L) L 30 hR h30L hcR
    have hQ30 := nine_zero_one_zero _ _ _ _ _ _ _ hLower tb31
      (hu30.symm.trans hUh30) (ht30.symm.trans hTh30) (hr30.symm.trans hRh30) et30 er30 eq30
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
      (Nat.le_trans (by decide : 31 ≤ 32) hL32) hcQ hcB hcC hsmall hQ27 ql28 bl28 cl28
    exact False.elim (hBad (Or.inl ⟨hQ28,hQ29,hQ30⟩))
  · exact table_twenty _ _ _ _ _ _ _ _ hRows hRemoved

#print axioms same_u26_one_eleven28_twenty_rows29
end P196.Research.SeventeenOneU26OneEleven28TwentyRows29
