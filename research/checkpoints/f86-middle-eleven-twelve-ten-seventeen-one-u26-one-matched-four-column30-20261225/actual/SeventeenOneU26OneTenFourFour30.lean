import SeventeenOneU26OneTen28SixteenRows29
import ZeroDoubleGrowthMatchedNext
import SeventeenOneU26OneFourNineFuture30
namespace P196.Research.SeventeenOneU26OneTenFourFour30
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.SeventeenOneU26OneForward27
open P196.Research.SeventeenOneU26OneNine27Scalar2829
open P196.Research.SeventeenOneU26OneNine27Transitions2829
open P196.Research.SeventeenOneU26OneNine27FutureFrame28
open P196.Research.SeventeenOneU26OneTen28SixteenRows29
open P196.Research.ZeroDoubleGrowthPort
open P196.Research.ZeroDoubleGrowthMatchedNext
open P196.Research.SeventeenOneU26OneFourNineFuture30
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

private def FourRows30 : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
  [(7,14,9,9,0,1,1),(8,17,14,9,1,0,1),(9,18,17,14,0,1,0),(9,18,17,15,0,1,1)]
private def tc (u a : Nat) : Nat := u % 10 + (u + a) % 10
private def rc (u a b : Nat) : Nat := tc u a % 10 + (tc u a + b) % 10
private def qc (u a b c : Nat) : Nat := rc u a b % 10 + (rc u a b + c) % 10

private theorem finite_four : ∀ (u : Fin 19) (a b c : Fin 2),
    5 ≤ u.val → (u.val + a.val) / 10 = 0 → (tc u.val a.val + b.val) / 10 = 1 →
    (rc u.val a.val b.val + c.val) / 10 = 1 →
    (qc u.val a.val b.val c.val = 9 ∨ (14 ≤ qc u.val a.val b.val c.val ∧ qc u.val a.val b.val c.val ≤ 16)) →
    (u.val,tc u.val a.val,rc u.val a.val b.val,qc u.val a.val b.val c.val,a.val,b.val,c.val) ∈ FourRows30 := by
  decide

private theorem four_scalar (u t r q a b c : Nat)
    (hu : u ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (hLower : 5 ≤ u)
    (h0 : (u + a) / 10 = 0) (h1 : (t + b) / 10 = 1) (h2 : (r + c) / 10 = 1)
    (et : t = u % 10 + (u + a) % 10)
    (er : r = t % 10 + (t + b) % 10) (eq : q = r % 10 + (r + c) % 10)
    (hq : q = 9 ∨ (14 ≤ q ∧ q ≤ 16)) : (u,t,r,q,a,b,c) ∈ FourRows30 := by
  subst t r q
  exact finite_four ⟨u,Nat.lt_succ_of_le hu⟩ ⟨a,Nat.lt_succ_of_le ha⟩
    ⟨b,Nat.lt_succ_of_le hb⟩ ⟨c,Nat.lt_succ_of_le hc⟩ hLower h0 h1 h2 hq

private theorem select_four_four (t r q a b c : Nat)
    (h : (4,(4,t,r,q,a,b,c)) ∈ TenSurvivors29) :
    t = 9 ∧ r = 9 ∧ q = 9 ∧ a = 0 ∧ b = 1 ∧ c = 1 := by
  simpa [TenSurvivors29] using h

private theorem incoming_four (t0 r0 a0 b0 c0 u t r q a b c : Nat)
    (h : ((10,t0,r0,4,a0,b0,c0),(u,t,r,q,a,b,c)) ∈ allowedPairs) : t0 = 0 ∧ r0 = 1 := by
  simp [allowedPairs] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega

private theorem remove_one (x a : Nat) (h : x + 1 = 4 + 9 * a) : x = 3 + 9 * a := by omega
private theorem ten_bit_div (b : Nat) (hb : b ≤ 1) : (10 + b) / 10 = 1 := by omega
private theorem one_bit_div (b : Nat) (hb : b ≤ 1) : (1 + b) / 10 = 0 := Nat.div_eq_of_lt (by omega)

private theorem p_bound13 (x a b p : Nat) (ha : a ≤ 1) (hb : b ≤ 1)
    (he : p = (x + a) % 10 + (3 + 9 * a + b) % 10) : p ≤ 13 := by
  have hm : (x + a) % 10 ≤ 9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 10))
  have hs : a = 0 ∨ a = 1 := by omega
  rcases hs with h | h <;> subst a <;> simp only [Nat.reduceMul,Nat.reduceAdd] at he <;> omega

private def fromP (p d : Nat) : Nat := p % 10 + (4 + (p + d) / 10) % 10
private theorem finite_ports : ∀ (p : Fin 14) (d : Fin 2),
    (fromP p.val d.val = 7 → p.val = 3 ∨ p.val = 12) ∧
    (fromP p.val d.val = 8 → p.val = 4 ∨ p.val = 13) ∧
    (fromP p.val d.val = 9 → p.val = 5) := by decide
private theorem p_ports (p d u : Nat) (hp : p ≤ 13) (hd : d ≤ 1)
    (hu : u = p % 10 + (4 + (p + d) / 10) % 10) :
    (u = 7 → p = 3 ∨ p = 12) ∧ (u = 8 → p = 4 ∨ p = 13) ∧ (u = 9 → p = 5) := by
  subst u
  exact finite_ports ⟨p,Nat.lt_succ_of_le hp⟩ ⟨d,Nat.lt_succ_of_le hd⟩

theorem same_u26_one_ten_four_four_rows30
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
    (hRh26 : carry (R U L) (L - 26) = 1) (hU26 : U 26 = 1) (hU27nine : U 27 = 9) : U 28 = 10 → Q U L 28 = 4 → U 29 = 4 →
    31 ≤ V ∧ 32 ≤ L ∧ P 29 = 4 ∧ A 29 = 3 + 9 * carry A (V - 29) ∧
    carry A 30 = carry A (V - 29) ∧ carry P 30 = 0 ∧ carry P (W - 29) = 0 ∧
    (((P 30 = 3 ∨ P 30 = 12) ∧ U 30 = 7 ∧ T U L 30 = 14 ∧ R U L 30 = 9 ∧ Q U L 30 = 9 ∧
       carry U (L - 31) = 0 ∧ carry (T U L) (L - 31) = 1 ∧ carry (R U L) (L - 31) = 1) ∨
     ((P 30 = 4 ∨ P 30 = 13) ∧ U 30 = 8 ∧ T U L 30 = 17 ∧ R U L 30 = 14 ∧ Q U L 30 = 9 ∧
       carry U (L - 31) = 1 ∧ carry (T U L) (L - 31) = 0 ∧ carry (R U L) (L - 31) = 1) ∨
     (P 30 = 5 ∧ U 30 = 9 ∧ T U L 30 = 18 ∧ R U L 30 = 17 ∧ Q U L 30 = 14 ∧
       carry U (L - 31) = 0 ∧ carry (T U L) (L - 31) = 1 ∧ carry (R U L) (L - 31) = 0) ∨
     (P 30 = 5 ∧ U 30 = 9 ∧ T U L 30 = 18 ∧ R U L 30 = 17 ∧ Q U L 30 = 15 ∧
       carry U (L - 31) = 0 ∧ carry (T U L) (L - 31) = 1 ∧ carry (R U L) (L - 31) = 1)) := by
  intro hU28 hQ28 hU29
  have hRows29 := same_u26_one_ten28_sixteen_rows29 A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine hU28
  rw [hQ28,hU29] at hRows29
  obtain ⟨hT29,hR29,hQ29,hUh30,hTh30,hRh30⟩ := select_four_four _ _ _ _ _ _ hRows29
  obtain ⟨hV30,hL32,hA28U,hP28U,hAl29,hPl29,_,hPairs⟩ := same_u26_one_nine27_pairs28_29 A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine
  rw [hU28,hQ28] at hPairs
  obtain ⟨hT28,hR28⟩ := incoming_four _ _ _ _ _ _ _ _ _ _ _ _ hPairs
  have hA28 : A 28 = 10 := hA28U.trans hU28
  have hP28 : P 28 = 0 := Nat.add_right_cancel (show P 28 + 10 = 0 + 10 from hP28U.trans hU28)
  have h29V : 29 < V := Nat.lt_of_lt_of_le (by decide : 29 < 30) hV30
  have hFrame := same_zero_double_growth_matched_next A P U V W 28 hA hP hWV h29V
    hGrowA hGrowP hAP hPU hA0 hA28 hAl29 hP28 hPl29
    (by simpa only [hU29] using (by decide : 3 ≤ 4)) (by simpa only [hU29] using (by decide : 4 ≤ 8))
  obtain ⟨h30V,hP29U,hPh29,hPl30,hA29Eq,hAl30⟩ := hFrame
  have hP29 : P 29 = 4 := hP29U.trans hU29
  have hA29 : A 29 = 3 + 9 * carry A (V - 29) := remove_one _ _ (by simpa only [hU29] using hA29Eq)
  have hPort := same_zero_double_growth_port A P U V W 28 hA hP hWV h29V
    hGrowA hGrowP hAP hPU hA0 hA28 hAl29 hP28 hPl29 (by simpa only [hU29] using (by decide : 0 < 4))
  have hU30lower : 5 ≤ U 30 := by
    have he := hPort.2.2.1 ⟨by simpa only [hU29] using (by decide : 3 ≤ 4),by simpa only [hU29] using (by decide : 4 ≤ 8)⟩
    simpa only [hU29] using he
  have h28L : 28 ≤ L := Nat.le_trans (by decide : 28 ≤ 32) hL32
  have h30L : 30 < L := Nat.lt_of_lt_of_le (by decide : 30 < 32) hL32
  have ub28 := row_bit U L 28 hU h28L
  have tb28 := row_bit (T U L) L 28 hT h28L
  have rb28 := row_bit (R U L) L 28 hR h28L
  have ul29 : carry U 29 = 1 := by rw [row_low U 28,hU28]; exact ten_bit_div _ ub28
  have tl29 : carry (T U L) 29 = 0 := by
    rw [row_low (T U L) 28,hT28,Nat.zero_add]
    exact Nat.div_eq_of_lt (Nat.lt_of_le_of_lt tb28 (by decide : 1 < 10))
  have rl29 : carry (R U L) 29 = 0 := by rw [row_low (R U L) 28,hR28]; exact one_bit_div _ rb28
  have ul30 : carry U 30 = 0 := by rw [row_low U 29,hU29,ul29]
  have tl30 : carry (T U L) 30 = 0 := by rw [row_low (T U L) 29,hT29,tl29]
  have rl30 : carry (R U L) 30 = 0 := by rw [row_low (R U L) 29,hR29,rl29]
  have ub31 := row_bit U L (L - 31) hU (Nat.sub_le L 31)
  have tb31 := row_bit (T U L) L (L - 31) hT (Nat.sub_le L 31)
  have rb31 := row_bit (R U L) L (L - 31) hR (Nat.sub_le L 31)
  have hu30 := row_high U L 30 hU h30L
  have ht30 := row_high (T U L) L 30 hT h30L
  have hr30 := row_high (R U L) L 30 hR h30L
  have et30 : T U L 30 = U 30 % 10 + (U 30 + carry U (L - 31)) % 10 := by
    simpa only [T,ul30,Nat.add_zero] using row_ng U L 30 hU h30L hcU
  have er30 : R U L 30 = T U L 30 % 10 + (T U L 30 + carry (T U L) (L - 31)) % 10 := by
    simpa only [R,tl30,Nat.add_zero] using row_ng (T U L) L 30 hT h30L hcT
  have eq30 : Q U L 30 = R U L 30 % 10 + (R U L 30 + carry (R U L) (L - 31)) % 10 := by
    simpa only [Q,rl30,Nat.add_zero] using row_ng (R U L) L 30 hR h30L hcR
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
  have hNextQ := future_sixteen_four_nine_next (Q U L) L hQ hB
    (Nat.le_trans (by decide : 31 ≤ 32) hL32) hcQ hcB hcC hsmall hQ27 hQ28 hQ29 ql28 bl28 cl28
  have hRows30 := four_scalar _ _ _ _ _ _ _ (hU.2.2.1 30 h30L) ub31 tb31 rb31 hU30lower
    (hu30.symm.trans hUh30) (ht30.symm.trans hTh30) (hr30.symm.trans hRh30) et30 er30 eq30 hNextQ
  have h30W : 30 < W := by rw [hWV]; exact Nat.lt.step h30V
  have ab29 := row_bit A V (V - 29) hA (Nat.sub_le V 29)
  have ab30 := row_bit A V (V - 30) hA (Nat.sub_le V 30)
  have pb31 := row_bit P W (W - 31) hP (Nat.sub_le W 31)
  have p30eq : P 30 = (A 30 + carry A (V - 29)) % 10 + (3 + 9 * carry A (V - 29) + carry A (V - 30)) % 10 := by
    simpa only [hAP 30 (Nat.lt.step h30V),hAl30,hA29] using row_grow A V 29 hA h30V hGrowA
  have p30bound := p_bound13 _ _ _ _ ab29 ab30 p30eq
  have ph30 := row_high P W 30 hP h30W
  have u30eq : U 30 = P 30 % 10 + (4 + (P 30 + carry P (W - 31)) / 10) % 10 := by
    rw [← ph30]
    simpa only [hPU 30 (Nat.lt.step h30W),hPl30,hP29,Nat.add_zero] using row_grow P W 29 hP h30W hGrowP
  have hPorts := p_ports _ _ _ p30bound pb31 u30eq
  refine ⟨h30V,hL32,hP29,hA29,hAl30,hPl30,hPh29,?_⟩
  simp only [FourRows30,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hRows30
  rcases hRows30 with h | h | h | h
  · exact Or.inl ⟨hPorts.1 h.1,h⟩
  · exact Or.inr (Or.inl ⟨hPorts.2.1 h.1,h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hPorts.2.2 h.1,h⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hPorts.2.2 h.1,h⟩))

#print axioms same_u26_one_ten_four_four_rows30
end P196.Research.SeventeenOneU26OneTenFourFour30
