import SeventeenOneU26OneNine27Bounds29
import SeventeenOneU26OneNine27Scalar2829

namespace P196.Research.SeventeenOneU26OneNine27Transitions2829
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.SeventeenOneU26OneForward27
open P196.Research.SeventeenOneU26OneNine27Bounds29
open P196.Research.SeventeenOneU26OneNine27Scalar2829
open P196.Research.SeventeenOneNineNineFuture25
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



private theorem future_low28
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q)
    (hB : Admissible (L + 1) (nextColumns q L))
    (hL : 30 ≤ L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (h20 : q 20 = 12) (h21 : q 21 = 10) (h22 : q 22 = 17)
    (h23 : q 23 = 1) (h24 : q 24 = 9) (h25 : q 25 = 9)
    (h26 : q 26 = 9) (h27 : q 27 = 16) :
    carry q 28 = 1 ∧ carry (nextColumns q L) 28 = 0 ∧
      carry (nextColumns (nextColumns q L) (L + 1)) 28 = 1 := by
  obtain ⟨qh25, qh26⟩ := one_nine_nine_future25_forced_carries q L hq hB
    (by omega) hg hB0 hC0 hsmall h20 h21 h22 h23 h24 h25
  let B := nextColumns q L
  let C := nextColumns B (L + 1)
  change Admissible (L + 1) B at hB
  change carry B (L + 1) = 0 at hB0
  have hC : Admissible (L + 1) C := by
    simpa only [C, nextWidth, hB0, if_true] using NormalizationBridge.admissible_next B (L + 1) hB
  have ql24 : carry q 24 = 0 := by
    have hb := row_bit q L 23 hq (by omega)
    rw [row_low q 23, h23]
    omega
  have ql25 : carry q 25 = 0 := by rw [row_low q 24, h24, ql24]
  have ql26 : carry q 26 = 0 := by rw [row_low q 25, h25, ql25]
  have ql27 : carry q 27 = 0 := by rw [row_low q 26, h26, ql26]
  have ql28 : carry q 28 = 1 := by rw [row_low q 27, h27, ql27]
  have qh24 : carry q (L - 24) = 1 := by
    have he : carry q (L - 24) = (q 24 + carry q (L - 25)) / 10 :=
      row_high q L 24 hq (by omega)
    rw [h24, qh25] at he
    exact he
  have qh27 : carry q (L - 27) = 1 := by
    have hb := row_bit q L (L - 27) hq (Nat.sub_le L 27)
    have he : carry q (L - 26) = (q 26 + carry q (L - 27)) / 10 :=
      row_high q L 26 hq (by omega)
    rw [h26, qh26] at he
    omega
  have b24 : B 24 = 11 := by
    have he := row_grow q L 23 hq (by omega) hg
    simpa only [ql24, h24, h23, qh24] using he
  have b25 : B 25 = 9 := by
    have he := row_grow q L 24 hq (by omega) hg
    simpa only [ql25, h25, h24, qh25] using he
  have b26 : B 26 = 9 := by
    have he := row_grow q L 25 hq (by omega) hg
    simpa only [ql26, h26, h25, qh26] using he
  have b27 : B 27 = 6 := by
    have he := row_grow q L 26 hq (by omega) hg
    simpa only [ql27, h27, h26, qh27] using he
  have bl24bit := row_bit B (L + 1) 24 hB (by omega)
  have bl25 : carry B 25 = 1 := by rw [row_low B 24, b24]; omega
  have bl26 : carry B 26 = 1 := by rw [row_low B 25, b25, bl25]
  have bl27 : carry B 27 = 1 := by rw [row_low B 26, b26, bl26]
  have bl28 : carry B 28 = 0 := by rw [row_low B 27, b27, bl27]
  have bh28bit := row_bit B (L + 1) ((L + 1) - 28) hB (Nat.sub_le (L + 1) 28)
  have c27 : C 27 = 13 + carry B ((L + 1) - 28) := by
    have he : C 27 = (B 27 + carry B 27) % 10 +
        (B 27 + carry B ((L + 1) - 28)) % 10 := row_ng B (L + 1) 27 hB (by omega) hB0
    rw [b27, bl27] at he
    omega
  have cl27bit := row_bit C (L + 1) 27 hC (by omega)
  have cl28 : carry C 28 = 1 := by
    rw [row_low C 27, c27]
    omega
  exact ⟨ql28, bl28, cl28⟩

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
    U L hU hT hR hQ hB (by omega) hcU hcT hcR hcQ hcB hcC hsmall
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
    row_high A V 29 hA (by omega)
  have hPh29e : carry P (W - 29) = (P 29 + carry P (W - 30)) / 10 :=
    row_high P W 29 hP (by omega)
  have hP29e : P 29 = (A 29 + 1) % 10 + (U 28 + carry A (V - 29)) % 10 := by
    have he := row_grow A V 28 hA (by omega) hGrowA
    simpa only [hAP 29 (by omega), hAl29, hA28U] using he
  have hU29e : U 29 = P 29 % 10 + (U 28 - 10 + carry P (W - 29)) % 10 := by
    have hp : P 28 = U 28 - 10 := by omega
    have he := row_grow P W 28 hP (by omega) hGrowP
    simpa only [hPU 29 (by omega), hPl29, hp, Nat.add_zero] using he
  have hU29lo : U 28 = 10 ∨ U 28 ≤ U 29 + 9 :=
    same_ancestor_lower_port (U 28) (A 29) (P 29) (U 29)
      (carry A (V - 29)) (carry P (W - 29)) (carry A (V - 30)) (carry P (W - 30))
      hUlo hUhi (hA.2.2.1 29 (by omega)) hAh29b hPh29b hAh30b hPh30b hAh29e hPh29e hP29e hU29e
  have ul27 : carry U 27 = 0 := by
    have hb := row_bit U L 26 hU (by omega)
    rw [row_low U 26,hU26]
    omega
  have ul28 : carry U 28 = 0 := by rw [row_low U 27,hU27nine,ul27]
  have tl27 : carry (T U L) 27 = 0 := by
    have hb := row_bit (T U L) L 26 hT (by omega)
    rw [row_low (T U L) 26,hT26]
    omega
  have tl28 : carry (T U L) 28 = 0 := by rw [row_low (T U L) 27,hT27,tl27]
  have rl28 : carry (R U L) 28 = 1 := by
    have hb := row_bit (R U L) L 27 hR (by omega)
    rw [row_low (R U L) 27,hR27]
    omega
  have ul29 : carry U 29 = 1 := by rw [row_low U 28,ul28,Nat.add_zero]; omega
  have tl29 : carry (T U L) 29 = 0 := by rw [row_low (T U L) 28,tl28,Nat.add_zero]; omega
  have rl29 : carry (R U L) 29 = (R U L 28 + 1) / 10 := by rw [row_low (R U L) 28,rl28]
  have et28 : (T U L 28 + carry (T U L) (L - 29)) / 10 = 0 := by
    have he : carry (T U L) (L - 28) = (T U L 28 + carry (T U L) (L - 29)) / 10 :=
      row_high (T U L) L 28 hT (by omega)
    rw [hTh28] at he
    exact he.symm
  have er28 : (R U L 28 + carry (R U L) (L - 29)) / 10 = 0 := by
    have he : carry (R U L) (L - 28) = (R U L 28 + carry (R U L) (L - 29)) / 10 :=
      row_high (R U L) L 28 hR (by omega)
    rw [hRh28] at he
    exact he.symm
  have eu29 : (U 29 + carry U (L - 30)) / 10 = carry U (L - 29) :=
    (row_high U L 29 hU (by omega)).symm
  have et29 : (T U L 29 + carry (T U L) (L - 30)) / 10 = carry (T U L) (L - 29) :=
    (row_high (T U L) L 29 hT (by omega)).symm
  have er29 : (R U L 29 + carry (R U L) (L - 30)) / 10 = carry (R U L) (L - 29) :=
    (row_high (R U L) L 29 hR (by omega)).symm
  have emitT28 : T U L 28 = U 28 % 10 + (U 28 + carry U (L - 29)) % 10 := by
    simpa only [T,ul28,Nat.add_zero] using row_ng U L 28 hU (by omega) hcU
  have emitR28 : R U L 28 = T U L 28 % 10 + (T U L 28 + carry (T U L) (L - 29)) % 10 := by
    simpa only [R,tl28,Nat.add_zero] using row_ng (T U L) L 28 hT (by omega) hcT
  have emitQ28 : Q U L 28 = (R U L 28 + 1) % 10 + (R U L 28 + carry (R U L) (L - 29)) % 10 := by
    simpa only [Q,rl28] using row_ng (R U L) L 28 hR (by omega) hcR
  have emitT29 : T U L 29 = (U 29 + 1) % 10 + (U 29 + carry U (L - 30)) % 10 := by
    simpa only [T,ul29] using row_ng U L 29 hU (by omega) hcU
  have emitR29 : R U L 29 = T U L 29 % 10 + (T U L 29 + carry (T U L) (L - 30)) % 10 := by
    simpa only [R,tl29,Nat.add_zero] using row_ng (T U L) L 29 hT (by omega) hcT
  have emitQ29 : Q U L 29 = (R U L 29 + (R U L 28 + 1) / 10) % 10 + (R U L 29 + carry (R U L) (L - 30)) % 10 := by
    simpa only [Q,rl29] using row_ng (R U L) L 29 hR (by omega) hcR
  let B := nextColumns (Q U L) L
  let C := nextColumns B (L + 1)
  change Admissible (L + 1) B at hB
  change carry B (L + 1) = 0 at hcB
  change carry C (L + 1) = 0 at hcC
  change ∀ j, j < L + 1 → nextColumns C (L + 1) j ≤ 9 at hsmall
  have hC : Admissible (L + 1) C := by
    simpa only [C,nextWidth,hcB,if_true] using NormalizationBridge.admissible_next B (L + 1) hB
  obtain ⟨ql28,bl28,cl28⟩ := future_low28 (Q U L) L hQ hB (by omega)
    hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hQ26 hQ27
  change carry B 28 = 0 at bl28
  change carry C 28 = 1 at cl28
  have qh28 : carry (Q U L) (L - 28) = (Q U L 28 + carry (Q U L) (L - 29)) / 10 :=
    row_high (Q U L) L 28 hQ (by omega)
  have qh29 : carry (Q U L) (L - 29) = (Q U L 29 + carry (Q U L) (L - 30)) / 10 :=
    row_high (Q U L) L 29 hQ (by omega)
  have qh28bit := row_bit (Q U L) L (L - 28) hQ (Nat.sub_le L 28)
  have b28 : B 28 = (Q U L 28 + 1) % 10 + 6 + (Q U L 28 + carry (Q U L) (L - 29)) / 10 := by
    have he : B 28 = (Q U L 28 + carry (Q U L) 28) % 10 +
        (Q U L 27 + carry (Q U L) (L - 28)) % 10 := row_grow (Q U L) L 27 hQ (by omega) hcQ
    rw [ql28,hQ27] at he
    have hm : (16 + carry (Q U L) (L - 28)) % 10 = 6 + carry (Q U L) (L - 28) := by omega
    rw [hm,qh28] at he
    omega
  have ql29 : carry (Q U L) 29 = (Q U L 28 + 1) / 10 := by rw [row_low (Q U L) 28,ql28]
  have b29 : B 29 = (Q U L 29 + (Q U L 28 + 1) / 10) % 10 +
      (Q U L 28 + carry (Q U L) (L - 29)) % 10 := by
    simpa only [ql29] using row_grow (Q U L) L 28 hQ (by omega) hcQ
  have bl29 : carry B 29 = B 28 / 10 := by rw [row_low B 28,bl28,Nat.add_zero]
  have bh29 : carry B ((L + 1) - 29) = (B 29 + carry B ((L + 1) - 30)) / 10 :=
    row_high B (L + 1) 29 hB (by omega)
  have c28 : C 28 = B 28 % 10 + (B 28 + (B 29 + carry B ((L + 1) - 30)) / 10) % 10 := by
    simpa only [bl28,Nat.add_zero,bh29] using row_ng B (L + 1) 28 hB (by omega) hcB
  have c29 : C 29 = (B 29 + B 28 / 10) % 10 + (B 29 + carry B ((L + 1) - 30)) % 10 := by
    simpa only [bl29] using row_ng B (L + 1) 29 hB (by omega) hcB
  have cl29 : carry C 29 = (C 28 + 1) / 10 := by rw [row_low C 28,cl28]
  have ch29 : carry C ((L + 1) - 29) = (C 29 + carry C ((L + 1) - 30)) / 10 :=
    row_high C (L + 1) 29 hC (by omega)
  have small28 : (C 28 + 1) % 10 + (C 28 + (C 29 + carry C ((L + 1) - 30)) / 10) % 10 ≤ 9 := by
    have he := row_ng C (L + 1) 28 hC (by omega) hcC
    simp only [cl28,ch29] at he
    rw [← he]
    exact hsmall 28 (by omega)
  have small29 : (C 29 + (C 28 + 1) / 10) % 10 + (C 29 + carry C ((L + 1) - 30)) % 10 ≤ 9 := by
    have he := row_ng C (L + 1) 29 hC (by omega) hcC
    simp only [cl29] at he
    rw [← he]
    exact hsmall 29 (by omega)
  have hCond : PairConditions (U 28)
      (carry U (L - 29)) (carry (T U L) (L - 29)) (carry (R U L) (L - 29)) (U 29)
      (carry U (L - 30)) (carry (T U L) (L - 30)) (carry (R U L) (L - 30))
      (carry (Q U L) (L - 30)) (carry B ((L + 1) - 30)) (carry C ((L + 1) - 30)) := by
    dsimp only [PairConditions]
    rw [← emitT28,← emitR28,← emitQ28,← emitT29,← emitR29,← emitQ29,
      ← qh29,← b28,← b29,← c28,← c29]
    exact ⟨et28,er28,hU29hi,hU29lo,eu29,et29,er29,small28,small29⟩
  have hs : 10 + (U 28 - 10) = U 28 := by omega
  have hPair := finite_pair_implication
    ⟨U 28 - 10,by omega⟩
    ⟨carry U (L - 29),by have hb := row_bit U L (L - 29) hU (Nat.sub_le L 29); omega⟩
    ⟨carry (T U L) (L - 29),by have hb := row_bit (T U L) L (L - 29) hT (Nat.sub_le L 29); omega⟩
    ⟨carry (R U L) (L - 29),by have hb := row_bit (R U L) L (L - 29) hR (Nat.sub_le L 29); omega⟩
    ⟨U 29,by omega⟩
    ⟨carry U (L - 30),by have hb := row_bit U L (L - 30) hU (Nat.sub_le L 30); omega⟩
    ⟨carry (T U L) (L - 30),by have hb := row_bit (T U L) L (L - 30) hT (Nat.sub_le L 30); omega⟩
    ⟨carry (R U L) (L - 30),by have hb := row_bit (R U L) L (L - 30) hR (Nat.sub_le L 30); omega⟩
    ⟨carry (Q U L) (L - 30),by have hb := row_bit (Q U L) L (L - 30) hQ (Nat.sub_le L 30); omega⟩
    ⟨carry B ((L + 1) - 30),by have hb := row_bit B (L + 1) ((L + 1) - 30) hB (Nat.sub_le (L + 1) 30); omega⟩
    ⟨carry C ((L + 1) - 30),by have hb := row_bit C (L + 1) ((L + 1) - 30) hC (Nat.sub_le (L + 1) 30); omega⟩
  simp only [hs] at hPair
  have hFinal := hPair hCond
  dsimp only [PairValues] at hFinal
  rw [← emitT28,← emitR28,← emitQ28,← emitT29,← emitR29,← emitQ29] at hFinal
  exact ⟨hV30,hL32,hA28U,hP28U,hAl29,hPl29,hU29lo,hFinal⟩

#print axioms same_u26_one_nine27_pairs28_29
end P196.Research.SeventeenOneU26OneNine27Transitions2829
