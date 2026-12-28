import SeventeenOneU26OneNine27Bounds29
import SeventeenOneU26OneNine27Scalar2829
import SeventeenOneU26OneNine27FutureFrame28

namespace P196.Research.SeventeenOneU26OneNine27Transitions2829
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.SeventeenOneU26OneForward27
open P196.Research.SeventeenOneU26OneNine27Bounds29
open P196.Research.SeventeenOneU26OneNine27Scalar2829
open P196.Research.SeventeenOneNineNineFuture25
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



private theorem small_bit_div (n c : Nat) (hn : n ≤ 8) (hc : c ≤ 1) :
    (n + c) / 10 = 0 := Nat.div_eq_of_lt (by omega)

private theorem eighteen_bit_div (c : Nat) (hc : c ≤ 1) :
    (18 + c) / 10 = 1 := by omega

private theorem ten_twelve_div (n : Nat) (hlo : 10 ≤ n) (hhi : n ≤ 12) :
    n / 10 = 1 := by omega

private theorem four_div (n : Nat) (hn : n ≤ 4) : n / 10 = 0 :=
  Nat.div_eq_of_lt (by omega)

private theorem offset_three (n : Nat) (hlo : 10 ≤ n) (hhi : n ≤ 12) :
    n - 10 < 3 := by omega

private theorem subtract_ten (p u : Nat) (h : p + 10 = u) :
    p = u - 10 := by omega

private theorem sixteen_mod_bit (c : Nat) (hc : c ≤ 1) :
    (16 + c) % 10 = 6 + c := by omega

theorem same_u26_one_nine27_pairs28_29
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
    30 ≤ V ∧ 32 ≤ L ∧ A 28 = U 28 ∧ P 28 + 10 = U 28 ∧
    carry A 29 = 1 ∧ carry P 29 = 0 ∧
    (U 28 = 10 ∨ U 28 ≤ U 29 + 9) ∧
    ((U 28, T U L 28, R U L 28, Q U L 28,
      carry U (L - 29), carry (T U L) (L - 29), carry (R U L) (L - 29)),
     (U 29, T U L 29, R U L 29, Q U L 29,
      carry U (L - 30), carry (T U L) (L - 30), carry (R U L) (L - 30))) ∈ allowedPairs := by
  obtain ⟨hV30, hL32, hA28U, hP28U, hUlo, hUhi, hThi, hRhi,
      hAh28, hAl29, hPh28, hPl29, hP29hi, hU29hi⟩ :=
    same_u26_one_nine27_descending A P U V W L hA hP hU hT hR hQ hB hV hWV hLW
      hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall
      hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine
  have h29V : 29 < V := Nat.lt_of_lt_of_le (by decide : 29 < 30) hV30
  have h29W : 29 < W := by rw [hWV]; exact Nat.lt.step h29V
  have h30L : 30 ≤ L := Nat.le_trans (by decide : 30 ≤ 32) hL32
  have h29L : 29 < L := Nat.lt_of_lt_of_le (by decide : 29 < 32) hL32
  have h28L : 28 < L := Nat.lt_trans (by decide : 28 < 29) h29L
  have h27L : 27 < L := Nat.lt_trans (by decide : 27 < 29) h29L
  have h26L : 26 < L := Nat.lt_trans (by decide : 26 < 29) h29L
  have h29N : 29 < L + 1 := Nat.lt.step h29L
  have h28N : 28 < L + 1 := Nat.lt.step h28L
  have hOffset : U 28 - 10 < 3 := offset_three (U 28) hUlo hUhi
  have hBound29 : U 29 < 13 := Nat.lt_succ_of_le (Nat.le_trans hU29hi hUhi)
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
    U L hU hT hR hQ hB (Nat.le_trans (by decide : 28 ≤ 32) hL32) hcU hcT hcR hcQ hcB hcC hsmall
    hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26
  have hSel26 : T U L 26 = 4 ∧ Q U L 26 = 9 := by
    rcases hRows26 with h | h | h | h | h | h | h
    · exact ⟨h.2.1,h.2.2.2.1⟩
    all_goals have he := h.1; rw [hU26] at he; contradiction
  obtain ⟨hT26,hQ26⟩ := hSel26
  have hAh29b := row_bit A V (V - 29) hA (Nat.sub_le V 29)
  have hAh30b := row_bit A V (V - 30) hA (Nat.sub_le V 30)
  have hPh29b := row_bit P W (W - 29) hP (Nat.sub_le W 29)
  have hPh30b := row_bit P W (W - 30) hP (Nat.sub_le W 30)
  have hAh29e : carry A (V - 29) = (A 29 + carry A (V - 30)) / 10 :=
    row_high A V 29 hA h29V
  have hPh29e : carry P (W - 29) = (P 29 + carry P (W - 30)) / 10 :=
    row_high P W 29 hP h29W
  have hP29e : P 29 = (A 29 + 1) % 10 + (U 28 + carry A (V - 29)) % 10 := by
    have he := row_grow A V 28 hA h29V hGrowA
    simpa only [hAP 29 (Nat.lt.step h29V), hAl29, hA28U] using he
  have hU29e : U 29 = P 29 % 10 + (U 28 - 10 + carry P (W - 29)) % 10 := by
    have hp : P 28 = U 28 - 10 := subtract_ten (P 28) (U 28) hP28U
    have he := row_grow P W 28 hP h29W hGrowP
    simpa only [hPU 29 (Nat.lt.step h29W), hPl29, hp, Nat.add_zero] using he
  have hU29lo : U 28 = 10 ∨ U 28 ≤ U 29 + 9 :=
    same_ancestor_lower_port (U 28) (A 29) (P 29) (U 29)
      (carry A (V - 29)) (carry P (W - 29)) (carry A (V - 30)) (carry P (W - 30))
      hUlo hUhi (hA.2.2.1 29 h29V) hAh29b hPh29b hAh30b hPh30b hAh29e hPh29e hP29e hU29e
  have ul27 : carry U 27 = 0 := by
    have hb := row_bit U L 26 hU (Nat.le_of_lt h26L)
    rw [row_low U 26,hU26]
    exact small_bit_div 1 (carry U 26) (by decide) hb
  have ul28 : carry U 28 = 0 := by rw [row_low U 27,hU27nine,ul27]
  have tl27 : carry (T U L) 27 = 0 := by
    have hb := row_bit (T U L) L 26 hT (Nat.le_of_lt h26L)
    rw [row_low (T U L) 26,hT26]
    exact small_bit_div 4 (carry (T U L) 26) (by decide) hb
  have tl28 : carry (T U L) 28 = 0 := by rw [row_low (T U L) 27,hT27,tl27]
  have rl28 : carry (R U L) 28 = 1 := by
    have hb := row_bit (R U L) L 27 hR (Nat.le_of_lt h27L)
    rw [row_low (R U L) 27,hR27]
    exact eighteen_bit_div (carry (R U L) 27) hb
  have ul29 : carry U 29 = 1 := by rw [row_low U 28,ul28,Nat.add_zero]; exact ten_twelve_div (U 28) hUlo hUhi
  have tl29 : carry (T U L) 29 = 0 := by rw [row_low (T U L) 28,tl28,Nat.add_zero]; exact four_div (T U L 28) hThi
  have rl29 : carry (R U L) 29 = (R U L 28 + 1) / 10 := by rw [row_low (R U L) 28,rl28]
  have et28 : (T U L 28 + carry (T U L) (L - 29)) / 10 = 0 := by
    have he : carry (T U L) (L - 28) = (T U L 28 + carry (T U L) (L - 29)) / 10 :=
      row_high (T U L) L 28 hT h28L
    rw [hTh28] at he
    exact he.symm
  have er28 : (R U L 28 + carry (R U L) (L - 29)) / 10 = 0 := by
    have he : carry (R U L) (L - 28) = (R U L 28 + carry (R U L) (L - 29)) / 10 :=
      row_high (R U L) L 28 hR h28L
    rw [hRh28] at he
    exact he.symm
  have eu29 : (U 29 + carry U (L - 30)) / 10 = carry U (L - 29) :=
    (row_high U L 29 hU h29L).symm
  have et29 : (T U L 29 + carry (T U L) (L - 30)) / 10 = carry (T U L) (L - 29) :=
    (row_high (T U L) L 29 hT h29L).symm
  have er29 : (R U L 29 + carry (R U L) (L - 30)) / 10 = carry (R U L) (L - 29) :=
    (row_high (R U L) L 29 hR h29L).symm
  have emitT28 : T U L 28 = U 28 % 10 + (U 28 + carry U (L - 29)) % 10 := by
    simpa only [T,ul28,Nat.add_zero] using row_ng U L 28 hU h28L hcU
  have emitR28 : R U L 28 = T U L 28 % 10 + (T U L 28 + carry (T U L) (L - 29)) % 10 := by
    simpa only [R,tl28,Nat.add_zero] using row_ng (T U L) L 28 hT h28L hcT
  have emitQ28 : Q U L 28 = (R U L 28 + 1) % 10 + (R U L 28 + carry (R U L) (L - 29)) % 10 := by
    simpa only [Q,rl28] using row_ng (R U L) L 28 hR h28L hcR
  have emitT29 : T U L 29 = (U 29 + 1) % 10 + (U 29 + carry U (L - 30)) % 10 := by
    simpa only [T,ul29] using row_ng U L 29 hU h29L hcU
  have emitR29 : R U L 29 = T U L 29 % 10 + (T U L 29 + carry (T U L) (L - 30)) % 10 := by
    simpa only [R,tl29,Nat.add_zero] using row_ng (T U L) L 29 hT h29L hcT
  have emitQ29 : Q U L 29 = (R U L 29 + (R U L 28 + 1) / 10) % 10 + (R U L 29 + carry (R U L) (L - 30)) % 10 := by
    simpa only [Q,rl29] using row_ng (R U L) L 29 hR h29L hcR
  let B := nextColumns (Q U L) L
  let C := nextColumns B (L + 1)
  change Admissible (L + 1) B at hB
  change carry B (L + 1) = 0 at hcB
  change carry C (L + 1) = 0 at hcC
  change ∀ j, j < L + 1 → nextColumns C (L + 1) j ≤ 9 at hsmall
  have hC : Admissible (L + 1) C := by
    simpa only [C,nextWidth,hcB,if_true] using NormalizationBridge.admissible_next B (L + 1) hB
  obtain ⟨ql28,bl28,cl28⟩ := future_low28 (Q U L) L hQ hB h30L
    hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hQ26 hQ27
  change carry B 28 = 0 at bl28
  change carry C 28 = 1 at cl28
  have qh28 : carry (Q U L) (L - 28) = (Q U L 28 + carry (Q U L) (L - 29)) / 10 :=
    row_high (Q U L) L 28 hQ h28L
  have qh29 : carry (Q U L) (L - 29) = (Q U L 29 + carry (Q U L) (L - 30)) / 10 :=
    row_high (Q U L) L 29 hQ h29L
  have qh28bit := row_bit (Q U L) L (L - 28) hQ (Nat.sub_le L 28)
  have b28 : B 28 = (Q U L 28 + 1) % 10 + 6 + (Q U L 28 + carry (Q U L) (L - 29)) / 10 := by
    have he : B 28 = (Q U L 28 + carry (Q U L) 28) % 10 +
        (Q U L 27 + carry (Q U L) (L - 28)) % 10 := row_grow (Q U L) L 27 hQ h28L hcQ
    rw [ql28,hQ27] at he
    have hm : (16 + carry (Q U L) (L - 28)) % 10 = 6 + carry (Q U L) (L - 28) := sixteen_mod_bit _ qh28bit
    rw [hm,qh28] at he
    simpa only [Nat.add_assoc] using he
  have ql29 : carry (Q U L) 29 = (Q U L 28 + 1) / 10 := by rw [row_low (Q U L) 28,ql28]
  have b29 : B 29 = (Q U L 29 + (Q U L 28 + 1) / 10) % 10 +
      (Q U L 28 + carry (Q U L) (L - 29)) % 10 := by
    simpa only [ql29] using row_grow (Q U L) L 28 hQ h29L hcQ
  have bl29 : carry B 29 = B 28 / 10 := by rw [row_low B 28,bl28,Nat.add_zero]
  have bh29 : carry B ((L + 1) - 29) = (B 29 + carry B ((L + 1) - 30)) / 10 :=
    row_high B (L + 1) 29 hB h29N
  have c28 : C 28 = B 28 % 10 + (B 28 + (B 29 + carry B ((L + 1) - 30)) / 10) % 10 := by
    simpa only [bl28,Nat.add_zero,bh29] using row_ng B (L + 1) 28 hB h28N hcB
  have c29 : C 29 = (B 29 + B 28 / 10) % 10 + (B 29 + carry B ((L + 1) - 30)) % 10 := by
    simpa only [bl29] using row_ng B (L + 1) 29 hB h29N hcB
  have cl29 : carry C 29 = (C 28 + 1) / 10 := by rw [row_low C 28,cl28]
  have ch29 : carry C ((L + 1) - 29) = (C 29 + carry C ((L + 1) - 30)) / 10 :=
    row_high C (L + 1) 29 hC h29N
  have small28 : (C 28 + 1) % 10 + (C 28 + (C 29 + carry C ((L + 1) - 30)) / 10) % 10 ≤ 9 := by
    have he := row_ng C (L + 1) 28 hC h28N hcC
    simp only [cl28,ch29] at he
    rw [← he]
    exact hsmall 28 h28N
  have small29 : (C 29 + (C 28 + 1) / 10) % 10 + (C 29 + carry C ((L + 1) - 30)) % 10 ≤ 9 := by
    have he := row_ng C (L + 1) 29 hC h29N hcC
    simp only [cl29] at he
    rw [← he]
    exact hsmall 29 h29N
  have hCond : PairConditions (U 28)
      (carry U (L - 29)) (carry (T U L) (L - 29)) (carry (R U L) (L - 29)) (U 29)
      (carry U (L - 30)) (carry (T U L) (L - 30)) (carry (R U L) (L - 30))
      (carry (Q U L) (L - 30)) (carry B ((L + 1) - 30)) (carry C ((L + 1) - 30)) := by
    dsimp only [PairConditions]
    rw [← emitT28,← emitR28,← emitQ28,← emitT29,← emitR29,← emitQ29,
      ← qh29,← b28,← b29,← c28,← c29]
    exact ⟨et28,er28,hU29hi,hU29lo,eu29,et29,er29,small28,small29⟩
  have hs : 10 + (U 28 - 10) = U 28 := Nat.add_sub_of_le hUlo
  have hPair := finite_pair_implication
    ⟨U 28 - 10,hOffset⟩
    ⟨carry U (L - 29),Nat.lt_succ_of_le (row_bit U L (L - 29) hU (Nat.sub_le L 29))⟩
    ⟨carry (T U L) (L - 29),Nat.lt_succ_of_le (row_bit (T U L) L (L - 29) hT (Nat.sub_le L 29))⟩
    ⟨carry (R U L) (L - 29),Nat.lt_succ_of_le (row_bit (R U L) L (L - 29) hR (Nat.sub_le L 29))⟩
    ⟨U 29,hBound29⟩
    ⟨carry U (L - 30),Nat.lt_succ_of_le (row_bit U L (L - 30) hU (Nat.sub_le L 30))⟩
    ⟨carry (T U L) (L - 30),Nat.lt_succ_of_le (row_bit (T U L) L (L - 30) hT (Nat.sub_le L 30))⟩
    ⟨carry (R U L) (L - 30),Nat.lt_succ_of_le (row_bit (R U L) L (L - 30) hR (Nat.sub_le L 30))⟩
    ⟨carry (Q U L) (L - 30),Nat.lt_succ_of_le (row_bit (Q U L) L (L - 30) hQ (Nat.sub_le L 30))⟩
    ⟨carry B ((L + 1) - 30),Nat.lt_succ_of_le (row_bit B (L + 1) ((L + 1) - 30) hB (Nat.sub_le (L + 1) 30))⟩
    ⟨carry C ((L + 1) - 30),Nat.lt_succ_of_le (row_bit C (L + 1) ((L + 1) - 30) hC (Nat.sub_le (L + 1) 30))⟩
  simp only [hs] at hPair
  have hFinal := hPair hCond
  dsimp only [PairValues] at hFinal
  rw [← emitT28,← emitR28,← emitQ28,← emitT29,← emitR29,← emitQ29] at hFinal
  exact ⟨hV30,hL32,hA28U,hP28U,hAl29,hPl29,hU29lo,hFinal⟩

#print axioms same_u26_one_nine27_pairs28_29
end P196.Research.SeventeenOneU26OneNine27Transitions2829
