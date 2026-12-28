import SeventeenOneU26OneFiftyTwoPairs2829
import SeventeenOneU26OneThirteenSixteenFutureLower30
import GrowingNineReflectedObstruction

namespace P196.Research.SeventeenOneU26OneElevenThirteenElevenExclusion
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.SeventeenOneU26OneForward27
open P196.Research.SeventeenOneU26OneNine27FutureFrame28
open P196.Research.SeventeenOneU26OneFiftyTwoPairs2829
open P196.Research.SeventeenOneU26OneThirteenSixteenFutureLower30
open P196.Research.GrowingNineReflectedObstruction
open P196.Research.OneDoubleGrowthPort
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

private theorem selected_pair (t0 r0 a0 b0 c0 t r q a b c : Nat)
    (h : ((11,t0,r0,13,a0,b0,c0),(11,t,r,q,a,b,c)) ∈ AllowedPairs52) (hq : q=16) :
    t=4 ∧ r=8 ∧ q=16 ∧ a=1 := by
  simp [AllowedPairs52,Prod.mk.injEq] at h
  rcases h with h | h | h <;> omega

private theorem one_ap_bound (a b p : Nat) (hb : b≤1)
    (hp : p=(a+1)%10+(11+b)%10) : p≤11 := by
  have hm := Nat.mod_lt (a+1) (by decide : 0<10)
  have h : b=0 ∨ b=1 := by omega
  rcases h with rfl | rfl <;> simp only [Nat.reduceAdd,Nat.reduceMod] at hp <;> omega

private theorem finite_nine_port : ∀ (p : Fin 12) (b : Fin 2),
    11=p.val%10+(1+(p.val+b.val)/10)%10 → p.val=9 ∧ b.val=1 := by decide

private theorem nine_port (p b : Nat) (hp : p≤11) (hb : b≤1)
    (he : 11=p%10+(1+(p+b)/10)%10) : p=9 ∧ b=1 :=
  finite_nine_port ⟨p,Nat.lt_succ_of_le hp⟩ ⟨b,Nat.lt_succ_of_le hb⟩ he

private theorem eleven_bit_div (b : Nat) (hb : b≤1) : (11+b)/10=1 := by omega

private theorem small_bit_div (x b : Nat) (hx : x≤8) (hb : b≤1) :
    (x+b)/10=0 := Nat.div_eq_of_lt (by omega)

private theorem mod_nine_port (p u b : Nat) (hp : p≤18) (hb : b≤1)
    (hu : u=p%10) (hh : 1=(u+b)/10) : p=9 ∧ u=9 ∧ b=1 := by
  have hm := Nat.mod_lt p (by decide : 0<10)
  omega

private theorem nine_quotient_bit (b : Nat) (hb : b≤1) (he : 1=(9+b)/10) : b=1 := by omega

private theorem future_forces_tbit (r t b q : Nat) (ht : t≤1) (hb : b≤1)
    (hr : r=t) (hq : q=r%10+(r+b)%10) (hl : 2≤q) : t=1 := by
  have hs : r<10 := by omega
  have hsb : r+b<10 := by omega
  rw [Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hsb] at hq
  omega

theorem same_u26_one_eleven_thirteen_eleven_excluded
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
    (hRh26 : carry (R U L) (L - 26) = 1) (hU26 : U 26 = 1) (hU27nine : U 27 = 9) :
    U 28=11 → Q U L 28=13 → U 29=11 → Q U L 29≠16 := by
  intro hU28 hQ28 hU29 hQ29
  obtain ⟨hV30,hL32,hA28U,hP28U,hAl29,hPl29,_,hPairs⟩ :=
    same_u26_one_nine27_fiftytwo_pairs28_29 A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine
  rw [hU28,hQ28,hU29] at hPairs
  obtain ⟨hT29,hR29,_,hUh30⟩ := selected_pair _ _ _ _ _ _ _ _ _ _ _ hPairs hQ29
  have hA28 : A 28=11 := hA28U.trans hU28
  have hP28 : P 28=1 := Nat.add_right_cancel (show P 28+10=1+10 from hP28U.trans hU28)
  have h29V : 29<V := Nat.lt_of_lt_of_le (by decide : 29<30) hV30
  have h29W : 29<W := by rw [hWV]; exact Nat.lt.step h29V
  have h30L : 30<L := Nat.lt_of_lt_of_le (by decide : 30<32) hL32
  have h31L : 31<L := Nat.lt_of_lt_of_le (by decide : 31<32) hL32
  have hPort := same_one_double_growth_port A P U V W 28 hA hP hWV h29V
    hGrowA hGrowP hAP hPU hA0 hA28 hAl29 hP28 hPl29
    (by simpa only [hU29] using (by decide : 5≤11))
  have h30V : 30<V := hPort.1
  have h30W : 30<W := by rw [hWV]; exact Nat.lt.step h30V
  have h31W : 31<W := by rw [hWV]; exact Nat.succ_lt_succ h30V
  have ab29 := row_bit A V (V-29) hA (Nat.sub_le V 29)
  have pb30 := row_bit P W (W-30) hP (Nat.sub_le W 30)
  have p29eq : P 29=(A 29+1)%10+(11+carry A (V-29))%10 := by
    simpa only [hAP 29 (Nat.lt.step h29V),hAl29,hA28] using row_grow A V 28 hA h29V hGrowA
  have p29bound := one_ap_bound _ _ _ ab29 p29eq
  have ph29 := row_high P W 29 hP h29W
  have u29eq : 11=P 29%10+(1+(P 29+carry P (W-30))/10)%10 := by
    rw [← ph29]
    simpa only [hPU 29 (Nat.lt.step h29W),hU29,hPl29,hP28,Nat.add_zero] using row_grow P W 28 hP h29W hGrowP
  obtain ⟨hP29,hPh30⟩ := nine_port _ _ p29bound pb30 u29eq
  have hPl30 : carry P 30=0 := by rw [row_low P 29,hP29,hPl29]
  have u30eq : U 30=P 30%10 := by
    simpa only [hPU 30 (Nat.lt.step h30W),hPl30,hP29,hPh30,Nat.add_zero] using row_grow P W 29 hP h30W hGrowP
  have ub31 := row_bit U L (L-31) hU (Nat.sub_le L 31)
  have hu30 := row_high U L 30 hU h30L
  rw [hUh30] at hu30
  obtain ⟨hP30,hU30,hUh31⟩ := mod_nine_port _ _ _ (hP.2.2.1 30 h30W) ub31 u30eq hu30
  have pb31 := row_bit P W (W-31) hP (Nat.sub_le W 31)
  have ph30 := row_high P W 30 hP h30W
  rw [hPh30,hP30] at ph30
  have hPh31 := nine_quotient_bit _ pb31 ph30
  have hPl31 : carry P 31=0 := by rw [row_low P 30,hP30,hPl30]
  have ub29 := row_bit U L 29 hU (Nat.le_of_lt (Nat.lt_trans (by decide : 29<30) h30L))
  have tb29 := row_bit (T U L) L 29 hT (Nat.le_of_lt (Nat.lt_trans (by decide : 29<30) h30L))
  have rb29 := row_bit (R U L) L 29 hR (Nat.le_of_lt (Nat.lt_trans (by decide : 29<30) h30L))
  have hUl30 : carry U 30=1 := by rw [row_low U 29,hU29]; exact eleven_bit_div _ ub29
  have hTl30 : carry (T U L) 30=0 := by
    rw [row_low (T U L) 29,hT29]; exact small_bit_div _ _ (by decide : 4≤8) tb29
  have hRl30 : carry (R U L) 30=0 := by
    rw [row_low (R U L) 29,hR29]; exact small_bit_div _ _ (by decide : 8≤8) rb29
  have hUl31 : carry U 31=1 := by rw [row_low U 30,hU30,hUl30]
  have hT30 : T U L 30=0 := by
    simpa only [T,hU30,hUl30,hUh31] using row_ng U L 30 hU h30L hcU
  have tb31 := row_bit (T U L) L (L-31) hT (Nat.sub_le L 31)
  have rb31 := row_bit (R U L) L (L-31) hR (Nat.sub_le L 31)
  have tmod : carry (T U L) (L-31)%10=carry (T U L) (L-31) :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt tb31 (by decide : 1<10))
  have r30eq : R U L 30=carry (T U L) (L-31) := by
    simpa only [R,hT30,hTl30,Nat.zero_add,Nat.add_zero,Nat.zero_mod,tmod] using
      row_ng (T U L) L 30 hT h30L hcT
  have q30eq : Q U L 30=R U L 30%10+(R U L 30+carry (R U L) (L-31))%10 := by
    simpa only [Q,hRl30,Nat.add_zero] using row_ng (R U L) L 30 hR h30L hcR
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
  have q30lower := future_sixteen_thirteen_sixteen_lower30 (Q U L) L hQ hB
    (Nat.le_trans (by decide : 31≤32) hL32) hcQ hcB hcC hsmall hQ27 ql28 bl28 cl28 hQ28 hQ29
  have hTh31 := future_forces_tbit _ _ _ _ tb31 rb31 r30eq q30eq q30lower
  exact growing_nine_reflected_impossible P U W L 30 hP hU hT h31W h31L hGrowP hcU
    hPU hP30 hPl31 hPh31 hUl31 hUh31 hTh31

#print axioms same_u26_one_eleven_thirteen_eleven_excluded
end P196.Research.SeventeenOneU26OneElevenThirteenElevenExclusion
