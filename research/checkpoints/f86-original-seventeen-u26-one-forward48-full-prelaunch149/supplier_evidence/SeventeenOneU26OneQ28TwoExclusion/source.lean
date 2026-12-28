import SeventeenOneU26OneNine27TenNineExclusion
import SeventeenOneU26OneQ28TwoScalar30
import SeventeenOneU26OneQ28TwoFuture30
import SeventeenOneU26OneQ28TwoFutureUpper30

namespace P196.Research.SeventeenOneU26OneQ28TwoExclusion
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.SeventeenOneU26OneForward27
open P196.Research.SeventeenOneU26OneNine27Scalar2829
open P196.Research.SeventeenOneU26OneNine27Transitions2829
open P196.Research.SeventeenOneU26OneNine27TenNineExclusion
open P196.Research.SeventeenOneU26OneNine27FutureFrame28
open P196.Research.SeventeenOneU26OneQ28TwoScalar30
open P196.Research.SeventeenOneU26OneQ28TwoFuture30
open P196.Research.SeventeenOneU26OneQ28TwoFutureUpper30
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

private theorem ten_bit_div (c : Nat) (hc : c ≤ 1) : (10 + c) / 10 = 1 := by omega

private def TwoRows (u t r q a b c : Nat) : Prop :=
  (u = 1 ∧ t = 4 ∧ r = 9 ∧ q = 9 ∧ a = 1 ∧ b = 1 ∧ c = 1) ∨
  (u = 2 ∧ t = 6 ∧ r = 13 ∧ q = 7 ∧ a = 1 ∧ b = 1 ∧ c = 1) ∨
  (u = 3 ∧ t = 7 ∧ r = 14 ∧ q = 8 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
  (u = 3 ∧ t = 7 ∧ r = 14 ∧ q = 9 ∧ a = 0 ∧ b = 0 ∧ c = 1) ∨
  (u = 4 ∧ t = 9 ∧ r = 18 ∧ a = 0 ∧ b = 0)

private theorem two_rows_bounds (u t r q a b c : Nat) (h : TwoRows u t r q a b c) :
    0 < u ∧ u ≤ 4 ∧ t ≤ 9 := by
  rcases h with h | h | h | h | h <;> omega

private theorem table_two_incoming (u t r a b c v tt rr qq d e f : Nat)
    (h : ((u,t,r,2,a,b,c),(v,tt,rr,qq,d,e,f)) ∈ allowedPairs) :
    u = 10 ∧ t = 0 ∧ r = 0 ∧ a = 0 ∧ b = 0 ∧ c = 1 := by
  simp [allowedPairs] at h
  omega

private theorem table_two_rows (v t r q a b c : Nat)
    (h : ((10,0,0,2,0,0,1),(v,t,r,q,a,b,c)) ∈ allowedPairs) (hv : v ≠ 9) :
    TwoRows v t r q a b c := by
  simp [allowedPairs] at h
  rcases h with h | h | h | h | h | h | h | h <;> simp_all [TwoRows]

theorem same_ten_ancestor_port30 (A P U : Nat → Nat) (V W : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hV : 30 ≤ V) (hWV : W = V + 1)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hA0 : A 0 = 9) (hA28 : A 28 = 10) (hAl29 : carry A 29 = 1)
    (hP28 : P 28 = 0) (hPl29 : carry P 29 = 0) (hUpos : 0 < U 29) :
    31 ≤ V ∧ ((U 29 = 1 ∨ U 29 = 2) → U 30 ≤ 12) ∧
      ((U 29 = 3 ∨ U 29 = 4) → 3 ≤ U 30) := by
  have h29V : 29 < V := Nat.lt_of_lt_of_le (by decide : 29 < 30) hV
  have h29W : 29 < W := by rw [hWV]; exact Nat.lt.step h29V
  have ph30b := row_bit P W (W - 30) hP (Nat.sub_le W 30)
  have p29emit : P 29 = (A 29 + 1) % 10 + (10 + carry A (V - 29)) % 10 := by
    simpa only [hAP 29 (Nat.lt.step h29V),hAl29,hA28] using row_grow A V 28 hA h29V hGrowA
  have u29emit : U 29 = P 29 % 10 + carry P (W - 29) % 10 := by
    simpa only [hPU 29 (Nat.lt.step h29W),hPl29,hP28,Nat.add_zero,Nat.zero_add] using row_grow P W 28 hP h29W hGrowP
  have hV31 : 31 ≤ V := by
    by_cases hEq : V = 30
    · have a29 : A 29 = 9 := by
        have he := hA.2.2.2.1 29 h29V
        rw [hEq] at he
        simpa only [hA0] using he
      have al0 : carry A 0 = 0 := rfl
      have al1 : carry A 1 = 0 := by rw [row_low A 0,hA0,al0]
      have ah29 : carry A (V - 29) = 0 := by simpa only [hEq] using al1
      have p29 : P 29 = 0 := by simpa only [a29,ah29] using p29emit
      have ph29 : carry P (W - 29) = 0 := by
        rw [row_high P W 29 hP h29W,p29]
        exact small_bit_div 0 _ (by decide) ph30b
      have u29 : U 29 = 0 := by simpa only [p29,ph29] using u29emit
      rw [u29] at hUpos
      exact False.elim (Nat.lt_irrefl 0 hUpos)
    · omega
  have h30V : 30 < V := Nat.lt_of_lt_of_le (by decide : 30 < 31) hV31
  have h30W : 30 < W := by rw [hWV]; exact Nat.lt.step h30V
  have ah31b := row_bit A V (V - 31) hA (Nat.sub_le V 31)
  have ph31b := row_bit P W (W - 31) hP (Nat.sub_le W 31)
  have ah30 : carry A (V - 30) = (A 30 + carry A (V - 31)) / 10 := row_high A V 30 hA h30V
  have ah29 : carry A (V - 29) = (A 29 + carry A (V - 30)) / 10 := row_high A V 29 hA h29V
  have al30 : carry A 30 = (A 29 + 1) / 10 := by rw [row_low A 29,hAl29]
  have pl30 : carry P 30 = P 29 / 10 := by rw [row_low P 29,hPl29,Nat.add_zero]
  have ph29 : carry P (W - 29) = (P 29 + carry P (W - 30)) / 10 := row_high P W 29 hP h29W
  have ph30 : carry P (W - 30) = (P 30 + carry P (W - 31)) / 10 := row_high P W 30 hP h30W
  have p29 : P 29 = nextP29 (A 29) (A 30) (carry A (V - 31)) := by
    dsimp only [nextP29]
    rw [← ah30,← ah29]
    exact p29emit
  have p30 : P 30 = nextP30 (A 29) (A 30) (carry A (V - 31)) := by
    dsimp only [nextP30]
    rw [← ah30,← al30]
    simpa only [hAP 30 (Nat.lt.step h30V)] using row_grow A V 29 hA h30V hGrowA
  have u29 : U 29 = nextU29 (A 29) (A 30) (carry A (V - 31)) (carry P (W - 30)) := by
    dsimp only [nextU29]
    rw [← p29,← ph29]
    exact u29emit
  have u30 : U 30 = nextU30 (A 29) (A 30) (carry A (V - 31)) (carry P (W - 30)) := by
    dsimp only [nextU30]
    rw [← p29,← p30,← pl30]
    simpa only [hPU 30 (Nat.lt.step h30W)] using row_grow P W 29 hP h30W hGrowP
  have hp := same_ancestor_ten_next_port (A 29) (A 30) (carry A (V - 31))
    (carry P (W - 30)) (carry P (W - 31)) (U 29) (U 30)
    (hA.2.2.1 29 h29V) (hA.2.2.1 30 h30V) ah31b ph30b ph31b
    (by simpa only [← p30] using ph30) u29 u30
  exact ⟨hV31,hp⟩




private theorem finite_AP30_lower : ∀ (x y : Fin 19) (a b c : Fin 2),
    b.val = (nextP30 x.val y.val a.val + c.val) / 10 →
    (nextU29 x.val y.val a.val b.val = 3 ∨ nextU29 x.val y.val a.val b.val = 4) →
      nextU29 x.val y.val a.val b.val + 1 ≤ nextU30 x.val y.val a.val b.val := by
  decide

private theorem same_ancestor_ten_next_lower (x y a b c u v : Nat)
    (hx : x ≤ 18) (hy : y ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (he : b = (nextP30 x y a + c) / 10)
    (hu : u = nextU29 x y a b) (hv : v = nextU30 x y a b) :
    (u = 3 ∨ u = 4) → u + 1 ≤ v := by
  have h := finite_AP30_lower ⟨x,Nat.lt_succ_of_le hx⟩ ⟨y,Nat.lt_succ_of_le hy⟩
    ⟨a,Nat.lt_succ_of_le ha⟩ ⟨b,Nat.lt_succ_of_le hb⟩ ⟨c,Nat.lt_succ_of_le hc⟩ he
  simpa only [← hu,← hv] using h

private theorem two_zero_back_small (u t a b : Nat)
    (hu : (u + a) / 10 = 0) (ht : (t + b) / 10 = 0)
    (et : t = u % 10 + (u + a) % 10) : u ≤ 4 := by
  have h0 : u < 10 := by omega
  have h1 : u + a < 10 := by omega
  rw [Nat.mod_eq_of_lt h0,Nat.mod_eq_of_lt h1] at et
  omega

private theorem four_high_q30 (t r q a b c : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (ht : (t + b) / 10 = 0)
    (et : t = 4 % 10 + (4 + a) % 10)
    (er : r = t % 10 + (t + b) % 10)
    (eq : q = (r + 1) % 10 + (r + c) % 10) : 13 ≤ q := by
  have hA : a = 0 ∨ a = 1 := by omega
  have hB : b = 0 ∨ b = 1 := by omega
  have hC : c = 0 ∨ c = 1 := by omega
  rcases hA with hA | hA <;> rcases hB with hB | hB <;> rcases hC with hC | hC <;>
    subst a b c <;> simp only [Nat.reduceAdd,Nat.reduceMod] at et <;> subst t <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at er <;> subst r <;> omega

private theorem same_ten_ancestor_lower_port30 (A P U : Nat → Nat) (V W : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hV : 30 ≤ V) (hWV : W = V + 1)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hA0 : A 0 = 9) (hA28 : A 28 = 10) (hAl29 : carry A 29 = 1)
    (hP28 : P 28 = 0) (hPl29 : carry P 29 = 0) (hUpos : 0 < U 29) :
    (U 29 = 3 ∨ U 29 = 4) → U 29 + 1 ≤ U 30 := by
  have h29V : 29 < V := Nat.lt_of_lt_of_le (by decide : 29 < 30) hV
  have h29W : 29 < W := by rw [hWV]; exact Nat.lt.step h29V
  have ph30b := row_bit P W (W - 30) hP (Nat.sub_le W 30)
  have p29emit : P 29 = (A 29 + 1) % 10 + (10 + carry A (V - 29)) % 10 := by
    simpa only [hAP 29 (Nat.lt.step h29V),hAl29,hA28] using row_grow A V 28 hA h29V hGrowA
  have u29emit : U 29 = P 29 % 10 + carry P (W - 29) % 10 := by
    simpa only [hPU 29 (Nat.lt.step h29W),hPl29,hP28,Nat.add_zero,Nat.zero_add] using row_grow P W 28 hP h29W hGrowP
  have hV31 : 31 ≤ V := by
    by_cases hEq : V = 30
    · have a29 : A 29 = 9 := by
        have he := hA.2.2.2.1 29 h29V
        rw [hEq] at he
        simpa only [hA0] using he
      have al0 : carry A 0 = 0 := rfl
      have al1 : carry A 1 = 0 := by rw [row_low A 0,hA0,al0]
      have ah29 : carry A (V - 29) = 0 := by simpa only [hEq] using al1
      have p29 : P 29 = 0 := by simpa only [a29,ah29] using p29emit
      have ph29 : carry P (W - 29) = 0 := by
        rw [row_high P W 29 hP h29W,p29]
        exact small_bit_div 0 _ (by decide) ph30b
      have u29 : U 29 = 0 := by simpa only [p29,ph29] using u29emit
      rw [u29] at hUpos
      exact False.elim (Nat.lt_irrefl 0 hUpos)
    · omega
  have h30V : 30 < V := Nat.lt_of_lt_of_le (by decide : 30 < 31) hV31
  have h30W : 30 < W := by rw [hWV]; exact Nat.lt.step h30V
  have ah31b := row_bit A V (V - 31) hA (Nat.sub_le V 31)
  have ph31b := row_bit P W (W - 31) hP (Nat.sub_le W 31)
  have ah30 : carry A (V - 30) = (A 30 + carry A (V - 31)) / 10 := row_high A V 30 hA h30V
  have ah29 : carry A (V - 29) = (A 29 + carry A (V - 30)) / 10 := row_high A V 29 hA h29V
  have al30 : carry A 30 = (A 29 + 1) / 10 := by rw [row_low A 29,hAl29]
  have pl30 : carry P 30 = P 29 / 10 := by rw [row_low P 29,hPl29,Nat.add_zero]
  have ph29 : carry P (W - 29) = (P 29 + carry P (W - 30)) / 10 := row_high P W 29 hP h29W
  have ph30 : carry P (W - 30) = (P 30 + carry P (W - 31)) / 10 := row_high P W 30 hP h30W
  have p29 : P 29 = nextP29 (A 29) (A 30) (carry A (V - 31)) := by
    dsimp only [nextP29]
    rw [← ah30,← ah29]
    exact p29emit
  have p30 : P 30 = nextP30 (A 29) (A 30) (carry A (V - 31)) := by
    dsimp only [nextP30]
    rw [← ah30,← al30]
    simpa only [hAP 30 (Nat.lt.step h30V)] using row_grow A V 29 hA h30V hGrowA
  have u29 : U 29 = nextU29 (A 29) (A 30) (carry A (V - 31)) (carry P (W - 30)) := by
    dsimp only [nextU29]
    rw [← p29,← ph29]
    exact u29emit
  have u30 : U 30 = nextU30 (A 29) (A 30) (carry A (V - 31)) (carry P (W - 30)) := by
    dsimp only [nextU30]
    rw [← p29,← p30,← pl30]
    simpa only [hPU 30 (Nat.lt.step h30W)] using row_grow P W 29 hP h30W hGrowP
  have hp := same_ancestor_ten_next_lower (A 29) (A 30) (carry A (V - 31))
    (carry P (W - 30)) (carry P (W - 31)) (U 29) (U 30)
    (hA.2.2.1 29 h29V) (hA.2.2.1 30 h30V) ah31b ph30b ph31b
    (by simpa only [← p30] using ph30) u29 u30
  exact hp

theorem same_u26_one_nine27_q28_two_excluded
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
    (hRh26 : carry (R U L) (L - 26) = 1) (hU26 : U 26 = 1) (hU27nine : U 27 = 9) : Q U L 28 ≠ 2 := by
  intro hQ28
  obtain ⟨hV30,hL32,hA28U,hP28U,hAl29,hPl29,_,hPairs⟩ :=
    same_u26_one_nine27_pairs28_29 A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine
  rw [hQ28] at hPairs
  obtain ⟨hU28,hT28,hR28,hUh29,hTh29,hRh29⟩ := table_two_incoming _ _ _ _ _ _ _ _ _ _ _ _ _ hPairs
  have hNotNine := same_u26_one_nine27_ten_nine_excluded A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine hU28
  rw [hU28,hT28,hR28,hUh29,hTh29,hRh29] at hPairs
  have hRows := table_two_rows _ _ _ _ _ _ _ hPairs hNotNine
  obtain ⟨hU29pos,hU29four,hT29nine⟩ := two_rows_bounds _ _ _ _ _ _ _ hRows
  have hA28 : A 28 = 10 := hA28U.trans hU28
  have hP28 : P 28 = 0 := Nat.add_right_cancel
    (show P 28 + 10 = 0 + 10 from hP28U.trans hU28)
  obtain ⟨hV31,hPort⟩ := same_ten_ancestor_port30 A P U V W hA hP hV30 hWV
    hGrowA hGrowP hAP hPU hA0 hA28 hAl29 hP28 hPl29 hU29pos
  have hLowerPort := same_ten_ancestor_lower_port30 A P U V W hA hP hV30 hWV
    hGrowA hGrowP hAP hPU hA0 hA28 hAl29 hP28 hPl29 hU29pos
  have hL31 : 31 ≤ L := Nat.le_trans (by decide : 31 ≤ 32) hL32
  have h30L : 30 < L := Nat.lt_of_lt_of_le (by decide : 30 < 32) hL32
  have h28L : 28 ≤ L := Nat.le_trans (by decide : 28 ≤ 32) hL32
  have ub28 := row_bit U L 28 hU h28L
  have tb28 := row_bit (T U L) L 28 hT h28L
  have rb28 := row_bit (R U L) L 28 hR h28L
  have ul29 : carry U 29 = 1 := by rw [row_low U 28,hU28]; exact ten_bit_div _ ub28
  have tl29 : carry (T U L) 29 = 0 := by rw [row_low (T U L) 28,hT28]; exact small_bit_div 0 _ (by decide) tb28
  have rl29 : carry (R U L) 29 = 0 := by rw [row_low (R U L) 28,hR28]; exact small_bit_div 0 _ (by decide) rb28
  have ul30 : carry U 30 = 0 := by
    rw [row_low U 29,ul29]
    exact Nat.div_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_right hU29four 1) (by decide : 4 + 1 < 10))
  have tl30 : carry (T U L) 30 = 0 := by
    rw [row_low (T U L) 29,tl29,Nat.add_zero]
    exact Nat.div_eq_of_lt (Nat.lt_succ_of_le hT29nine)
  have rl30 : carry (R U L) 30 = R U L 29 / 10 := by rw [row_low (R U L) 29,rl29,Nat.add_zero]
  have ub31 := row_bit U L (L - 31) hU (Nat.sub_le L 31)
  have tb31 := row_bit (T U L) L (L - 31) hT (Nat.sub_le L 31)
  have rb31 := row_bit (R U L) L (L - 31) hR (Nat.sub_le L 31)
  have hu30 : carry U (L - 30) = (U 30 + carry U (L - 31)) / 10 := row_high U L 30 hU h30L
  have ht30 : carry (T U L) (L - 30) = (T U L 30 + carry (T U L) (L - 31)) / 10 := row_high (T U L) L 30 hT h30L
  have hr30 : carry (R U L) (L - 30) = (R U L 30 + carry (R U L) (L - 31)) / 10 := row_high (R U L) L 30 hR h30L
  have et30 : T U L 30 = U 30 % 10 + (U 30 + carry U (L - 31)) % 10 := by
    simpa only [T,ul30,Nat.add_zero] using row_ng U L 30 hU h30L hcU
  have er30 : R U L 30 = T U L 30 % 10 + (T U L 30 + carry (T U L) (L - 31)) % 10 := by
    simpa only [R,tl30,Nat.add_zero] using row_ng (T U L) L 30 hT h30L hcT
  have hNines (hu : carry U (L - 30) = 1) (ht : carry (T U L) (L - 30) = 1)
      (hr : carry (R U L) (L - 30) = 1) (hUpper : U 30 ≤ 12) :
      U 30 = 9 ∧ T U L 30 = 9 ∧ R U L 30 = 9 ∧
      carry U (L - 31) = 1 ∧ carry (T U L) (L - 31) = 1 ∧ carry (R U L) (L - 31) = 1 :=
    three_one_back_nines _ _ _ _ _ _ hUpper ub31 tb31 rb31
      (hu30.symm.trans hu) (ht30.symm.trans ht) (hr30.symm.trans hr) et30 er30
  have hSmall (hu : carry U (L - 30) = 0) (ht : carry (T U L) (L - 30) = 0)
      (hr : carry (R U L) (L - 30) = 0) : U 30 ≤ 2 :=
    three_zero_back_small _ _ _ _ _ _ (hu30.symm.trans hu) (ht30.symm.trans ht) (hr30.symm.trans hr) et30 er30
  have hTwoSmall (hu : carry U (L - 30) = 0) (ht : carry (T U L) (L - 30) = 0) : U 30 ≤ 4 :=
    two_zero_back_small _ _ _ _ (hu30.symm.trans hu) (ht30.symm.trans ht) et30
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
  rcases hRows with h | h | h | h | h
  · obtain ⟨u29,t29,r29,q29,uh,th,rh⟩ := h
    obtain ⟨_,_,r30,_,_,rh31⟩ := hNines uh th rh (hPort.1 (Or.inl u29))
    have q30 : Q U L 30 = 9 := by
      simpa only [Q,rl30,r29,r30,rh31] using row_ng (R U L) L 30 hR h30L hcR
    exact future_sixteen_two_nine_nine_impossible (Q U L) L hQ hB hL31 hcQ hcB hcC hsmall
      hQ27 hQ28 q29 q30 ql28 bl28 cl28
  · obtain ⟨u29,t29,r29,q29,uh,th,rh⟩ := h
    obtain ⟨_,_,r30,_,_,rh31⟩ := hNines uh th rh (hPort.1 (Or.inr u29))
    have q30 : Q U L 30 = 0 := by
      simpa only [Q,rl30,r29,r30,rh31] using row_ng (R U L) L 30 hR h30L hcR
    exact future_sixteen_two_seven_zero_impossible (Q U L) L hQ hB hL31 hcQ hcB hcC hsmall
      hQ27 hQ28 q29 q30 ql28 bl28 cl28
  · obtain ⟨u29,_,_,_,uh,th,rh⟩ := h
    exact (Nat.not_succ_le_self 2) (Nat.le_trans (hPort.2 (Or.inl u29)) (hSmall uh th rh))
  · obtain ⟨u29,_,r29,q29,uh,th,_⟩ := h
    have lo : 4 ≤ U 30 := by simpa only [u29] using hLowerPort (Or.inl u29)
    have u30 : U 30 = 4 := Nat.le_antisymm (hTwoSmall uh th) lo
    have eq30 : Q U L 30 = (R U L 30 + 1) % 10 + (R U L 30 + carry (R U L) (L - 31)) % 10 := by
      simpa only [Q,rl30,r29] using row_ng (R U L) L 30 hR h30L hcR
    have qLower : 13 ≤ Q U L 30 := four_high_q30 _ _ _ _ _ _ ub31 tb31 rb31
      (ht30.symm.trans th) (by simpa only [u30] using et30) er30 eq30
    have qUpper := future_sixteen_two_nine_upper30 (Q U L) L hQ hB hL31 hcQ hcB hcC hsmall
      hQ27 hQ28 q29 ql28 bl28 cl28
    exact (Nat.not_succ_le_self 12) (Nat.le_trans qLower qUpper)
  · obtain ⟨u29,_,_,uh,th⟩ := h
    have lo : 5 ≤ U 30 := by simpa only [u29] using hLowerPort (Or.inr u29)
    exact (Nat.not_succ_le_self 4) (Nat.le_trans lo (hTwoSmall uh th))

#print axioms same_ten_ancestor_port30
#print axioms same_u26_one_nine27_q28_two_excluded
end P196.Research.SeventeenOneU26OneQ28TwoExclusion
