import P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineNext

/-! SOURCE_ONLY_UNCOMPILED.
A new necessary consequence for the SAME actual Eight branch
U4 = 9, U5 = 8, U7 = 4, U8 = 9, U9 = 18.
The accepted Eight49 theorem supplies the SAME canonical A -> P -> U edges.
Its existing U18 model observations are retained as data, not reexecuted.
No realizability, new age premise, or global P196 conclusion is asserted.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineEighteen

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.OuterElevenSupport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem bit_cases (b : Nat) (hb : b ≤ 1) : b = 0 ∨ b = 1 := by
  omega

private theorem width_bounds (V W L : Nat) (hV : 15 ≤ V)
    (hWV : W = V + 1) (hLW : L = W + 1) : 16 ≤ W ∧ 17 ≤ L := by
  omega

private theorem at_most_ten_lt (L i : Nat) (hL : 15 ≤ L) (hi : i ≤ 10) :
    i < L := by
  omega

private theorem at_most_ten_le (L i : Nat) (hL : 15 ≤ L) (hi : i ≤ 10) :
    i ≤ L := by
  omega

private theorem weaken_width (L : Nat) (hL : 17 ≤ L) : 15 ≤ L := by
  omega

private theorem next_width_bound (L : Nat) (hL : 17 ≤ L) : 15 ≤ L + 1 := by
  omega

private theorem row_bit (q : Nat → Nat) (L : Nat) (hq : Admissible L q)
    (i : Nat) (hi : i ≤ L) : carry q i ≤ 1 :=
  carry_bounded q L hq.2.2.1 i hi

private theorem low_step (q : Nat → Nat) (i : Nat) :
    carry q (i + 1) = (q i + carry q i) / 10 := by
  rfl

private theorem high_step (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hq : Admissible L q) :
    carry q (L - i) = (q i + carry q (L - (i + 1))) / 10 := by
  simpa only [Nat.sub_sub, Nat.add_comm 1 i] using
    (folded_carry_transition q L i hi hq.2.2.2.1).2

private theorem ng_step (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hq : Admissible L q) (hc : carry q L = 0) :
    nextColumns q L i =
      (q i + carry q i) % 10 + (q i + carry q (L - (i + 1))) % 10 := by
  simpa only [Nat.sub_sub, Nat.add_comm 1 i] using
    folded_emission_no_overflow q L i hi hq.2.2.2.1 hc

private theorem grow_step (q : Nat → Nat) (L i : Nat)
    (hi : i + 1 < L) (hq : Admissible L q) (hc : carry q L = 1) :
    nextColumns q L (i + 1) =
      (q (i + 1) + carry q (i + 1)) % 10 +
      (q i + carry q (L - (i + 1))) % 10 := by
  have hi' : i < L := Nat.lt_trans (Nat.lt_succ_self i) hi
  have he := folded_emission_overflow q L (i + 1) hi hc
  rw [folded_delay_update q L i hi' hq.2.2.2.1] at he
  simpa only [Nat.sub_sub, Nat.add_comm 1 i] using he

private theorem small_sum_div (x b : Nat) (hx : x ≤ 8) (hb : b ≤ 1) :
    (x + b) / 10 = 0 := by
  omega

private theorem a9_cases (x y l h : Nat)
    (hx : x ≤ 18) (hy : y = 6 ∨ y = 15) (hl : l ≤ 1) (hh : h ≤ 1)
    (he : 9 = (x + (y + l) / 10) % 10 + (y + (x + h) / 10) % 10) :
    x = 3 ∨ x = 12 := by
  have hcarry : (x + h) / 10 = 0 ∨ (x + h) / 10 = 1 := by omega
  rcases hy with rfl | rfl
  · have hy0 : (6 + l) / 10 = 0 := by omega
    rw [hy0, Nat.add_zero] at he
    rcases hcarry with hcarry | hcarry
    all_goals rw [hcarry] at he
    all_goals omega
  · have hy1 : (15 + l) / 10 = 1 := by omega
    rw [hy1] at he
    rcases hcarry with hcarry | hcarry
    all_goals rw [hcarry] at he
    all_goals omega

private theorem a9_delay_bound (x b : Nat) (hx : x = 3 ∨ x = 12)
    (hb : b ≤ 1) : (x + b) % 10 ≤ 4 := by
  rcases hx with rfl | rfl <;> omega

private theorem p10_bounds (p digit delayed b : Nat)
    (hd : digit ≤ 9) (hh : delayed ≤ 4) (hb : b ≤ 1)
    (he : p = digit + delayed) (hc : 1 = (p + b) / 10) :
    9 ≤ p ∧ p ≤ 13 := by
  omega

private theorem p10_remainders (p : Nat) (hp : 9 ≤ p) (hp' : p ≤ 13) :
    p % 10 = 0 ∨ p % 10 = 1 ∨ p % 10 = 2 ∨ p % 10 = 3 ∨ p % 10 = 9 := by
  omega

/-- The new incoming restriction uses the exact accepted A -> P -> U edges. -/
private theorem incoming_eighteen
    (A P U : Nat → Nat) (V W : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hV : 15 ≤ V) (hW : 16 ≤ W)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hA8 : A 8 = 6 ∨ A 8 = 15) (hP8 : P 8 = 8) (hP9 : P 9 = 9)
    (hPdeep : carry P (W - 10) = 1) :
    (A 9 = 3 ∨ A 9 = 12) ∧ 9 ≤ P 10 ∧ P 10 ≤ 13 ∧
    U 10 = P 10 % 10 ∧
    (U 10 = 0 ∨ U 10 = 1 ∨ U 10 = 2 ∨ U 10 = 3 ∨ U 10 = 9) := by
  have hW15 : 15 ≤ W := Nat.le_trans (by decide : 15 ≤ 16) hW
  have hi9A : 9 < V := at_most_ten_lt V 9 hV (by decide)
  have hi10A : 10 < V := at_most_ten_lt V 10 hV (by decide)
  have hi10P : 10 < W := at_most_ten_lt W 10 hW15 (by decide)
  have hABit8 := row_bit A V hA 8 (at_most_ten_le V 8 hV (by decide))
  have hABit10 := row_bit A V hA (V - 10) (Nat.sub_le V 10)
  have hAHigh9 := high_step A V 9 hi9A hA
  have hPEmit9 := grow_step A V 8 hi9A hA hGrowA
  rw [hAP 9 (Nat.lt_trans hi9A (Nat.lt_succ_self V)), hP9,
    low_step A 8, hAHigh9] at hPEmit9
  have hA9 : A 9 = 3 ∨ A 9 = 12 :=
    a9_cases (A 9) (A 8) (carry A 8) (carry A (V - 10))
      (hA.2.2.1 9 hi9A) hA8 hABit8 hABit10 hPEmit9
  have hPEmit10 := grow_step A V 9 hi10A hA hGrowA
  rw [hAP 10 (Nat.lt_trans hi10A (Nat.lt_succ_self V))] at hPEmit10
  have hDigit : (A 10 + carry A 10) % 10 ≤ 9 :=
    Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have hDelay := a9_delay_bound (A 9) (carry A (V - 10)) hA9 hABit10
  have hPBit11 := row_bit P W hP (W - 11) (Nat.sub_le W 11)
  have hPHigh10 := high_step P W 10 hi10P hP
  have hPBounds : 9 ≤ P 10 ∧ P 10 ≤ 13 :=
    p10_bounds (P 10) ((A 10 + carry A 10) % 10)
      ((A 9 + carry A (V - 10)) % 10) (carry P (W - 11))
      hDigit hDelay hPBit11 hPEmit10 (hPdeep.symm.trans hPHigh10)
  have hPBit8 := row_bit P W hP 8 (at_most_ten_le W 8 hW15 (by decide))
  have hPLow9 : carry P 9 = 0 := by
    change (P 8 + carry P 8) / 10 = 0
    rw [hP8]
    exact small_sum_div 8 (carry P 8) (by decide) hPBit8
  have hPLow10 : carry P 10 = 0 := by
    change (P 9 + carry P 9) / 10 = 0
    rw [hP9, hPLow9]
  have hUEmit10 := grow_step P W 9 hi10P hP hGrowP
  rw [hPU 10 (Nat.lt_trans hi10P (Nat.lt_succ_self W)),
    hP9, hPLow10, hPdeep] at hUEmit10
  have hU10 : U 10 = P 10 % 10 := by
    simpa only [Nat.add_zero] using hUEmit10
  refine ⟨hA9, hPBounds.1, hPBounds.2, hU10, ?_⟩
  rw [hU10]
  exact p10_remainders (P 10) hPBounds.1 hPBounds.2


private theorem eighteen_div (a : Nat) (ha : a ≤ 1) :
    (18 + a) / 10 = 1 := by omega

private theorem sixteen_div (a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1) :
    (16 + a + b) / 10 = 1 := by omega

private theorem first_eighteen (a : Nat) (ha : a ≤ 1) :
    (18 + 0) % 10 + (18 + a) % 10 = 16 + a := by omega

private theorem second_eighteen (a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1) :
    (16 + a + 0) % 10 + (16 + a + b) % 10 = 12 + 2 * a + b := by omega

private theorem third_eighteen (a b c : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) :
    (12 + 2 * a + b + 1) % 10 + (12 + 2 * a + b + c) % 10 =
      5 + 4 * a + 2 * b + c := by omega

private theorem six_emission (b : Nat) (hb : b ≤ 1) :
    (6 + b) % 10 + (6 + 1) % 10 = 13 + b := by omega

private theorem thirteen_div (a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1) :
    (13 + a + b) / 10 = 1 := by omega

private theorem twelve_div (a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1) :
    (12 + 2 * a + b + 1) / 10 = 1 := by omega

/-- Four scalar equations, transported from the actual U -> T -> R -> Q rows. -/
private theorem actual_tail_equations
    (U : Nat → Nat) (L : Nat) (hL : 17 ≤ L)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L))
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hU5 : U 5 = 8) (hU6 : U 6 = 3) (hU7 : U 7 = 4)
    (hU8 : U 8 = 9) (hU9 : U 9 = 18) :
    Q U L 9 = 5 + 4 * carry U (L - 10) +
      2 * carry (T U L) (L - 10) + carry (R U L) (L - 10) ∧
    T U L 10 = (U 10 + 1) % 10 + (U 10 + carry U (L - 11)) % 10 ∧
    R U L 10 = (T U L 10 + 1) % 10 +
      (T U L 10 + carry (T U L) (L - 11)) % 10 ∧
    Q U L 10 = (R U L 10 + 1) % 10 +
      (R U L 10 + carry (R U L) (L - 11)) % 10 := by
  have hL15 := weaken_width L hL
  have hi6 : 6 < L := at_most_ten_lt L 6 hL15 (by decide)
  have hi7 : 7 < L := at_most_ten_lt L 7 hL15 (by decide)
  have hi8 : 8 < L := at_most_ten_lt L 8 hL15 (by decide)
  have hi9 : 9 < L := at_most_ten_lt L 9 hL15 (by decide)
  have hi10 : 10 < L := at_most_ten_lt L 10 hL15 (by decide)
  let a := carry U (L - 10)
  let b := carry (T U L) (L - 10)
  let c := carry (R U L) (L - 10)
  have ha : a ≤ 1 := row_bit U L hU (L - 10) (Nat.sub_le L 10)
  have hb : b ≤ 1 := row_bit (T U L) L hT (L - 10) (Nat.sub_le L 10)
  have hc : c ≤ 1 := row_bit (R U L) L hR (L - 10) (Nat.sub_le L 10)
  have hU5bit := row_bit U L hU 5 (at_most_ten_le L 5 hL15 (by decide))
  have hULow6 : carry U 6 = 0 := by
    change (U 5 + carry U 5) / 10 = 0
    rw [hU5]
    exact small_sum_div 8 (carry U 5) (by decide) hU5bit
  have hULow7 : carry U 7 = 0 := by
    rw [low_step U 6, hU6, hULow6]
  have hULow8 : carry U 8 = 0 := by
    rw [low_step U 7, hU7, hULow7]
  have hULow9 : carry U 9 = 0 := by
    rw [low_step U 8, hU8, hULow8]
  have hULow10 : carry U 10 = 1 := by
    rw [low_step U 9, hU9, hULow9]
  have hUHigh9 : carry U (L - 9) = 1 := by
    have h := high_step U L 9 hi9 hU
    rw [hU9] at h
    exact h.trans (eighteen_div a ha)
  have hUHigh8 : carry U (L - 8) = 1 := by
    rw [high_step U L 8 hi8 hU, hU8, hUHigh9]
  have hUHigh7 : carry U (L - 7) = 0 := by
    rw [high_step U L 7 hi7 hU, hU7, hUHigh8]
  have hT6 : T U L 6 = 6 := by
    have h := ng_step U L 6 hi6 hU hcU
    rw [hU6, hULow6, hUHigh7] at h
    exact h
  have hT7 : T U L 7 = 9 := by
    have h := ng_step U L 7 hi7 hU hcU
    rw [hU7, hULow7, hUHigh8] at h
    exact h
  have hT8 : T U L 8 = 9 := by
    have h := ng_step U L 8 hi8 hU hcU
    rw [hU8, hULow8, hUHigh9] at h
    exact h
  have hT9 : T U L 9 = 16 + a := by
    have h := ng_step U L 9 hi9 hU hcU
    rw [hU9, hULow9] at h
    exact h.trans (first_eighteen a ha)
  have hT6bit := row_bit (T U L) L hT 6 (Nat.le_of_lt hi6)
  have hTLow7 : carry (T U L) 7 = 0 := by
    rw [low_step (T U L) 6, hT6]
    exact small_sum_div 6 (carry (T U L) 6) (by decide) hT6bit
  have hTLow8 : carry (T U L) 8 = 0 := by
    rw [low_step (T U L) 7, hT7, hTLow7]
  have hTLow9 : carry (T U L) 9 = 0 := by
    rw [low_step (T U L) 8, hT8, hTLow8]
  have hTLow10 : carry (T U L) 10 = 1 := by
    rw [low_step (T U L) 9, hT9, hTLow9]
    exact sixteen_div a 0 ha (by decide)
  have hTHigh9 : carry (T U L) (L - 9) = 1 := by
    have h := high_step (T U L) L 9 hi9 hT
    rw [hT9] at h
    exact h.trans (sixteen_div a b ha hb)
  have hTHigh8 : carry (T U L) (L - 8) = 1 := by
    rw [high_step (T U L) L 8 hi8 hT, hT8, hTHigh9]
  have hTHigh7 : carry (T U L) (L - 7) = 1 := by
    rw [high_step (T U L) L 7 hi7 hT, hT7, hTHigh8]
  have hR6 : R U L 6 = 13 + carry (T U L) 6 := by
    have h := ng_step (T U L) L 6 hi6 hT hcT
    rw [hT6, hTHigh7] at h
    exact h.trans (six_emission (carry (T U L) 6) hT6bit)
  have hR7 : R U L 7 = 9 := by
    have h := ng_step (T U L) L 7 hi7 hT hcT
    rw [hT7, hTLow7, hTHigh8] at h
    exact h
  have hR8 : R U L 8 = 9 := by
    have h := ng_step (T U L) L 8 hi8 hT hcT
    rw [hT8, hTLow8, hTHigh9] at h
    exact h
  have hR9 : R U L 9 = 12 + 2 * a + b := by
    have h := ng_step (T U L) L 9 hi9 hT hcT
    rw [hT9, hTLow9] at h
    exact h.trans (second_eighteen a b ha hb)
  have hR6bit := row_bit (R U L) L hR 6 (Nat.le_of_lt hi6)
  have hRLow7 : carry (R U L) 7 = 1 := by
    rw [low_step (R U L) 6, hR6]
    exact thirteen_div (carry (T U L) 6) (carry (R U L) 6) hT6bit hR6bit
  have hRLow8 : carry (R U L) 8 = 1 := by
    rw [low_step (R U L) 7, hR7, hRLow7]
  have hRLow9 : carry (R U L) 9 = 1 := by
    rw [low_step (R U L) 8, hR8, hRLow8]
  have hRLow10 : carry (R U L) 10 = 1 := by
    rw [low_step (R U L) 9, hR9, hRLow9]
    exact twelve_div a b ha hb
  have hQ9 : Q U L 9 = 5 + 4 * a + 2 * b + c := by
    have h := ng_step (R U L) L 9 hi9 hR hcR
    rw [hR9, hRLow9] at h
    exact h.trans (third_eighteen a b c ha hb hc)
  have hT10 := ng_step U L 10 hi10 hU hcU
  rw [hULow10] at hT10
  have hR10 := ng_step (T U L) L 10 hi10 hT hcT
  rw [hTLow10] at hR10
  have hQ10 := ng_step (R U L) L 10 hi10 hR hcR
  rw [hRLow10] at hQ10
  exact ⟨hQ9, hT10, hR10, hQ10⟩

private abbrev TailCases (w a q : Nat) : Prop :=
  (w = 0 ∧ a = 0 ∧ q = 5) ∨
  (w = 1 ∧ a = 0 ∧ (q = 5 ∨ q = 6)) ∨
  ((w = 2 ∨ w = 3) ∧ a = 0 ∧ q = 6) ∨
  (w = 9 ∧ ((a = 0 ∧ (q = 5 ∨ q = 6)) ∨ (a = 1 ∧ q = 9)))

/-- Forty scalar bit cases, with no prefix census or new model execution. -/
private theorem tail_scalar (w u t r a b c v x q s : Nat)
    (hw : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 9)
    (hu : u ≤ 1) (ht : t ≤ 1) (hr : r ≤ 1)
    (ha : a = (w + u) / 10)
    (hv : v = (w + 1) % 10 + (w + u) % 10)
    (hb : b = (v + t) / 10)
    (hx : x = (v + 1) % 10 + (v + t) % 10)
    (hc : c = (x + r) / 10)
    (hq : q = 5 + 4 * a + 2 * b + c)
    (hs : s = (x + 1) % 10 + (x + r) % 10) :
    TailCases w a q ∨ (q = 7 ∧ 1 ≤ s ∧ s ≤ 2) := by
  subst a
  subst v
  subst b
  subst x
  subst c
  subst q
  subst s
  rcases hw with rfl | rfl | rfl | rfl | rfl
  all_goals rcases bit_cases u hu with rfl | rfl
  all_goals rcases bit_cases t ht with rfl | rfl
  all_goals rcases bit_cases r hr with rfl | rfl
  all_goals simp [TailCases]


private theorem bit_mod (b : Nat) (hb : b ≤ 1) : b % 10 = b := by
  omega

private theorem b10_range (x a : Nat) (hx : 1 ≤ x) (hx' : x ≤ 2) (ha : a ≤ 1) :
    8 ≤ (x + 0) % 10 + (7 + a) % 10 ∧
    (x + 0) % 10 + (7 + a) % 10 ≤ 10 := by
  omega

private theorem c8_bound (x b : Nat) (hx : x ≤ 1) (hb : b ≤ 1) :
    (x + b) % 10 + (x + 0) % 10 ≤ 3 := by
  omega

private theorem seven_emission (b : Nat) (hb : b ≤ 1) :
    (7 + 0) % 10 + (7 + b) % 10 = 14 + b := by
  omega

private theorem future_cut_zero (a c : Nat) (ha : a ≤ 1) (hc : c ≤ 1)
    (hs : (14 + a + 0) % 10 + (14 + a + c) % 10 ≤ 9) : a = 0 := by
  omega

private theorem future_seven_scalar (m a b c e : Nat)
    (hm : 8 ≤ m) (hm' : m ≤ 10)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (he : e ≤ 1)
    (hcarry : a = (m + b) / 10)
    (h9 : (14 + a + 0) % 10 + (14 + a + c) % 10 ≤ 9)
    (h10 :
      (m % 10 + (m + b) % 10 + (14 + a) / 10) % 10 +
      (m % 10 + (m + b) % 10 + e) % 10 ≤ 9) : False := by
  have ha0 := future_cut_zero a c ha hc h9
  subst a
  have hmb : m + b ≤ 9 := by omega
  have hmodm : m % 10 = m := by omega
  have hmodmb : (m + b) % 10 = m + b := by omega
  rw [hmodm, hmodmb] at h10
  omega

/-- Q7=Q8=0, Q9=7 and Q10 in {1,2} are incompatible with the actual future. -/
private theorem future_seven_impossible
    (q : Nat → Nat) (L : Nat) (hL : 17 ≤ L) (hq : Admissible L q)
    (hg : carry q L = 1)
    (h0 : carry (nextColumns q L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ i, i < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) i ≤ 9)
    (hq7 : q 7 = 0) (hq8 : q 8 = 0) (hq9 : q 9 = 7)
    (hq10 : 1 ≤ q 10) (hq10' : q 10 ≤ 2) : False := by
  let B := nextColumns q L
  let C := nextColumns B (L + 1)
  have hB : Admissible (L + 1) B := by
    simpa only [nextWidth, hg, Nat.one_ne_zero, if_false] using
      NormalizationBridge.admissible_next q L hq
  have hC : Admissible (L + 1) C := by
    simpa only [nextWidth, B, h0, if_true] using
      NormalizationBridge.admissible_next B (L + 1) hB
  have hL15 := weaken_width L hL
  have hLg15 := next_width_bound L hL
  have hi8 : 8 < L := at_most_ten_lt L 8 hL15 (by decide)
  have hi9 : 9 < L := at_most_ten_lt L 9 hL15 (by decide)
  have hi10 : 10 < L := at_most_ten_lt L 10 hL15 (by decide)
  have hi8g : 8 < L + 1 := at_most_ten_lt (L + 1) 8 hLg15 (by decide)
  have hi9g : 9 < L + 1 := at_most_ten_lt (L + 1) 9 hLg15 (by decide)
  have hi10g : 10 < L + 1 := at_most_ten_lt (L + 1) 10 hLg15 (by decide)
  have hqBit8 := row_bit q L hq 8 (Nat.le_of_lt hi8)
  have hqCut10 := row_bit q L hq (L - 10) (Nat.sub_le L 10)
  have hqLow9 : carry q 9 = 0 := by
    rw [low_step q 8, hq8]
    exact small_sum_div 0 (carry q 8) (by decide) hqBit8
  have hqLow10 : carry q 10 = 0 := by
    rw [low_step q 9, hq9, hqLow9]
  have hqHigh9 : carry q (L - 9) = 0 := by
    have h := high_step q L 9 hi9 hq
    rw [hq9] at h
    exact h.trans (small_sum_div 7 (carry q (L - 10)) (by decide) hqCut10)
  have hqHigh8 : carry q (L - 8) = 0 := by
    rw [high_step q L 8 hi8 hq, hq8, hqHigh9]
  have hB8eq : B 8 = carry q 8 := by
    have h := grow_step q L 7 hi8 hq hg
    rw [hq8, hq7, hqHigh8] at h
    have h' : B 8 = carry q 8 % 10 := by
      simpa only [Nat.zero_add, Nat.add_zero] using h
    exact h'.trans (bit_mod (carry q 8) hqBit8)
  have hB8 : B 8 ≤ 1 := by
    rw [hB8eq]
    exact hqBit8
  have hB9 : B 9 = 7 := by
    have h := grow_step q L 8 hi9 hq hg
    rw [hq9, hqLow9, hq8, hqHigh9] at h
    exact h
  have hB10eq := grow_step q L 9 hi10 hq hg
  rw [hq9, hqLow10] at hB10eq
  have hB10 : 8 ≤ B 10 ∧ B 10 ≤ 10 := by
    change 8 ≤ nextColumns q L (9 + 1) ∧ nextColumns q L (9 + 1) ≤ 10
    rw [hB10eq]
    exact b10_range (q 10) (carry q (L - 10)) hq10 hq10' hqCut10
  have hBBit8 := row_bit B (L + 1) hB 8 (Nat.le_of_lt hi8g)
  have hBCut10 := row_bit B (L + 1) hB ((L + 1) - 10) (Nat.sub_le (L + 1) 10)
  have hBCut11 := row_bit B (L + 1) hB ((L + 1) - 11) (Nat.sub_le (L + 1) 11)
  have hBLow9 : carry B 9 = 0 := by
    rw [low_step B 8]
    exact small_sum_div (B 8) (carry B 8)
      (Nat.le_trans hB8 (by decide : 1 ≤ 8)) hBBit8
  have hBLow10 : carry B 10 = 0 := by
    rw [low_step B 9, hB9, hBLow9]
  have hBHigh9 : carry B ((L + 1) - 9) = 0 := by
    have h := high_step B (L + 1) 9 hi9g hB
    rw [hB9] at h
    exact h.trans (small_sum_div 7 (carry B ((L + 1) - 10)) (by decide) hBCut10)
  have hC8 : C 8 ≤ 3 := by
    have h := ng_step B (L + 1) 8 hi8g hB h0
    rw [hBHigh9] at h
    change nextColumns B (L + 1) 8 ≤ 3
    rw [h]
    exact c8_bound (B 8) (carry B 8) hB8 hBBit8
  have hCBit8 := row_bit C (L + 1) hC 8 (Nat.le_of_lt hi8g)
  have hCCut10 := row_bit C (L + 1) hC ((L + 1) - 10) (Nat.sub_le (L + 1) 10)
  have hCCut11 := row_bit C (L + 1) hC ((L + 1) - 11) (Nat.sub_le (L + 1) 11)
  have hCLow9 : carry C 9 = 0 := by
    rw [low_step C 8]
    exact small_sum_div (C 8) (carry C 8)
      (Nat.le_trans hC8 (by decide : 3 ≤ 8)) hCBit8
  have hC9 : C 9 = 14 + carry B ((L + 1) - 10) := by
    have h := ng_step B (L + 1) 9 hi9g hB h0
    rw [hB9, hBLow9] at h
    exact h.trans (seven_emission (carry B ((L + 1) - 10)) hBCut10)
  have hC10 : C 10 = B 10 % 10 + (B 10 + carry B ((L + 1) - 11)) % 10 := by
    have h := ng_step B (L + 1) 10 hi10g hB h0
    rw [hBLow10] at h
    simpa only [Nat.add_zero] using h
  have hCLow10 : carry C 10 = (14 + carry B ((L + 1) - 10)) / 10 := by
    rw [low_step C 9, hC9, hCLow9, Nat.add_zero]
  have hD9 := ng_step C (L + 1) 9 hi9g hC h1
  rw [hC9, hCLow9] at hD9
  have hD10 := ng_step C (L + 1) 10 hi10g hC h1
  rw [hC10, hCLow10] at hD10
  have hs9 := hsmall 9 hi9g
  have hs10 := hsmall 10 hi10g
  rw [hD9] at hs9
  rw [hD10] at hs10
  exact future_seven_scalar (B 10) (carry B ((L + 1) - 10))
    (carry B ((L + 1) - 11)) (carry C ((L + 1) - 10))
    (carry C ((L + 1) - 11)) hB10.1 hB10.2
    hBCut10 hBCut11 hCCut10 hCCut11
    (high_step B (L + 1) 10 hi10g hB) hs9 hs10


private theorem canonical_growth_three_small
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L)
    (hg : carry (columnSum d L) L = 1)
    (h0 : carry (nextColumns (columnSum d L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d L) L) (L + 1)) (L + 1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d L) L)
      (L + 1)) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (step (step (step (step n))))) :
    ∀ i, i < L + 1 →
      nextColumns (nextColumns (nextColumns (columnSum d L) L)
        (L + 1)) (L + 1) i ≤ 9 := by
  have hc : Canonical (step n) (extended (columnSum d L) L) (L + 1) :=
    canonical_next_overflow n d L hcan hg
  have hpost : nextColumns (columnSum d L) L =
      columnSum (extended (columnSum d L) L) (L + 1) := by
    funext i
    simp only [nextColumns, hg, Nat.one_ne_zero, if_false]
  have hsmall := canonical_three_nongrowth_small (step n)
    (extended (columnSum d L) L) (L + 1) hc
    (by simpa only [hpost] using h0)
    (by simpa only [hpost] using h1)
    (by simpa only [hpost] using h2) hpal
  simpa only [hpost] using hsmall

private theorem seven_index (t : Nat) :
    t + 7 = ((((((t + 1) + 1) + 1) + 1) + 1) + 1) + 1 := by
  omega



/-- A necessary U10/reflected-carry/Q9 restriction on the SAME accepted U9=18 branch.
The original actual196 history hypotheses are retained without additional age,
ancestor, growth, or realizability assumptions. -/
theorem actual196_0001000_ten_eight_four_nine_eighteen

    (t : Nat) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hL : 3 ≤ L)
    (hcU : carry (columnSum d L) L = 0)
    (hcT : carry (T (columnSum d L) L) L = 0)
    (hcR : carry (R (columnSum d L) L) L = 0)
    (hQ : Q (columnSum d L) L 0 = 11)
    (hg : carry (Q (columnSum d L) L) L = 1)
    (h0 : carry (nextColumns (Q (columnSum d L) L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (orbit 196 (t + 7)))
    (hQone : Q (columnSum d L) L 1 = 2)
    (hUthree : columnSum d L 3 = 10) :

    columnSum d L 4 = 9 → columnSum d L 5 = 8 →
    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 18 →
    17 ≤ L ∧ Q (columnSum d L) L 6 = 10 ∧
    Q (columnSum d L) L 7 = 0 ∧ Q (columnSum d L) L 8 = 0 ∧
    ((columnSum d L 10 = 0 ∧ carry (columnSum d L) (L - 10) = 0 ∧
        Q (columnSum d L) L 9 = 5) ∨
     (columnSum d L 10 = 1 ∧ carry (columnSum d L) (L - 10) = 0 ∧
        (Q (columnSum d L) L 9 = 5 ∨ Q (columnSum d L) L 9 = 6)) ∨
     ((columnSum d L 10 = 2 ∨ columnSum d L 10 = 3) ∧
        carry (columnSum d L) (L - 10) = 0 ∧ Q (columnSum d L) L 9 = 6) ∨
     (columnSum d L 10 = 9 ∧
        ((carry (columnSum d L) (L - 10) = 0 ∧
            (Q (columnSum d L) L 9 = 5 ∨ Q (columnSum d L) L 9 = 6)) ∨
         (carry (columnSum d L) (L - 10) = 1 ∧ Q (columnSum d L) L 9 = 9)))) ∧
    (∃ (a p : Nat → Nat) (V W : Nat),
      Canonical (orbit 196 (t - 2)) a V ∧ Canonical (orbit 196 (t - 1)) p W ∧
      15 ≤ V ∧ W = V + 1 ∧ L = W + 1 ∧
      carry (columnSum a V) V = 1 ∧ carry (columnSum p W) W = 1 ∧
      (∀ i, i < V + 1 → nextColumns (columnSum a V) V i = columnSum p W i) ∧
      (∀ i, i < W + 1 → nextColumns (columnSum p W) W i = columnSum d L i) ∧
      (columnSum a V 8 = 6 ∨ columnSum a V 8 = 15) ∧
      (columnSum a V 9 = 3 ∨ columnSum a V 9 = 12) ∧
      columnSum p W 8 = 8 ∧ columnSum p W 9 = 9 ∧
      9 ≤ columnSum p W 10 ∧ columnSum p W 10 ≤ 13 ∧
      columnSum d L 10 = columnSum p W 10 % 10 ∧
      carry (columnSum p W) (W - 10) = 1) := by
  intro hUfour hUfive hUseven hUeight hUnine
  obtain ⟨hFuture, a, p, V, W, ha, hp, hV, hWV, hLW, hGrowA, hGrowP,
    hAP, hPU, hA8, hP8, _hP9low, _hP9upper, _hNine, _hFourteen,
    _hSixteen, _hSeventeen, hEighteen⟩ :=
    OuterElevenTenEightFourNineNext.actual196_0001000_ten_eight_four_nine_next
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
      hUfour hUfive hUseven hUeight
  obtain ⟨hP9, hPdeep⟩ := hEighteen hUnine
  obtain ⟨hW, hLseventeen⟩ := width_bounds V W L hV hWV hLW
  have hA : Admissible V (columnSum a V) :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 2)) a V ha
  have hP : Admissible W (columnSum p W) :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 1)) p W hp
  have hIncoming := incoming_eighteen (columnSum a V) (columnSum p W)
    (columnSum d L) V W hA hP hV hW hGrowA hGrowP hAP hPU hA8 hP8 hP9 hPdeep
  have hUsix : columnSum d L 6 = 3 := by
    have hContinuation :=
      OuterElevenTenNinthEightContinuation.actual196_0001000_ten_ninth_eight_continuation
        t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
    rcases hContinuation with hsmall | ⟨_hUfour, _hLeight, _hUsixBound, hCases⟩
    · exact False.elim ((by decide : ¬ (9 : Nat) ≤ 8)
        (by simpa only [hUfour] using hsmall))
    · rcases hCases with hEight | hNine
      · exact hEight.2.1
      · exact False.elim ((by decide : (8 : Nat) ≠ 9) (hUfive.symm.trans hNine.1))
  have hFutureZeros : Q (columnSum d L) L 6 = 10 ∧
      Q (columnSum d L) L 7 = 0 ∧ Q (columnSum d L) L 8 = 0 := by
    rcases hFuture with hLow | hHigh
    · rcases hLow.2.2.2 with hCases | hSixteen
      · rcases hCases.1 with hNine | hFourteen | hSeventeen
        · exact False.elim ((by decide : (18 : Nat) ≠ 9) (hUnine.symm.trans hNine))
        · exact False.elim ((by decide : (18 : Nat) ≠ 14) (hUnine.symm.trans hFourteen))
        · exact False.elim ((by decide : (18 : Nat) ≠ 17) (hUnine.symm.trans hSeventeen))
      · exact False.elim ((by decide : (18 : Nat) ≠ 16) (hUnine.symm.trans hSixteen.1))
    · exact ⟨hHigh.1, hHigh.2.1, hHigh.2.2.1⟩
  have hU : Admissible L (columnSum d L) :=
    NormalizationBridge.canonical_admissible (orbit 196 t) d L hcan
  have hT : Admissible L (T (columnSum d L) L) := by
    simpa only [nextWidth, hcU, if_true] using
      NormalizationBridge.admissible_next (columnSum d L) L hU
  have hR : Admissible L (R (columnSum d L) L) := by
    simpa only [nextWidth, hcT, if_true] using
      NormalizationBridge.admissible_next (T (columnSum d L) L) L hT
  have hQad : Admissible L (Q (columnSum d L) L) := by
    simpa only [nextWidth, hcR, if_true] using
      NormalizationBridge.admissible_next (R (columnSum d L) L) L hR
  have hTail := actual_tail_equations (columnSum d L) L hLseventeen hU hT hR
    hcU hcT hcR hUfive hUsix hUseven hUeight hUnine
  have hL15 := weaken_width L hLseventeen
  have hi10 : 10 < L := at_most_ten_lt L 10 hL15 (by decide)
  have hUBit11 := row_bit (columnSum d L) L hU (L - 11) (Nat.sub_le L 11)
  have hTBit11 := row_bit (T (columnSum d L) L) L hT (L - 11) (Nat.sub_le L 11)
  have hRBit11 := row_bit (R (columnSum d L) L) L hR (L - 11) (Nat.sub_le L 11)
  have hScalar := tail_scalar (columnSum d L 10)
    (carry (columnSum d L) (L - 11))
    (carry (T (columnSum d L) L) (L - 11))
    (carry (R (columnSum d L) L) (L - 11))
    (carry (columnSum d L) (L - 10))
    (carry (T (columnSum d L) L) (L - 10))
    (carry (R (columnSum d L) L) (L - 10))
    (T (columnSum d L) L 10) (R (columnSum d L) L 10)
    (Q (columnSum d L) L 9) (Q (columnSum d L) L 10)
    hIncoming.2.2.2.2 hUBit11 hTBit11 hRBit11
    (high_step (columnSum d L) L 10 hi10 hU) hTail.2.1
    (high_step (T (columnSum d L) L) L 10 hi10 hT) hTail.2.2.1
    (high_step (R (columnSum d L) L) L 10 hi10 hR) hTail.1 hTail.2.2.2
  have hpal7 :
      Palindrome (step (step (step (step (step (step (step (orbit 196 t)))))))) := by
    simpa only [seven_index t, orbit] using hpal
  let n := orbit 196 t
  have hTrow : T (columnSum d L) L = columnSum (DecimalDigits.output (columnSum d L)) L := by
    funext i
    simp only [T, nextColumns, hcU, if_true]
  have hRrow : R (columnSum d L) L = columnSum (DecimalDigits.output (T (columnSum d L) L)) L := by
    funext i
    simp only [R, nextColumns, hcT, if_true]
  have hQrow : Q (columnSum d L) L = columnSum (DecimalDigits.output (R (columnSum d L) L)) L := by
    funext i
    simp only [Q, nextColumns, hcR, if_true]
  have hcanT : Canonical (step n) (DecimalDigits.output (columnSum d L)) L :=
    canonical_next_no_overflow n d L hcan hcU
  have hcanR : Canonical (step (step n)) (DecimalDigits.output (T (columnSum d L) L)) L := by
    have h := canonical_next_no_overflow (step n) (DecimalDigits.output (columnSum d L)) L hcanT
      (by rw [← hTrow]; exact hcT)
    simpa only [← hTrow] using h
  have hcanQ : Canonical (step (step (step n)))
      (DecimalDigits.output (R (columnSum d L) L)) L := by
    have h := canonical_next_no_overflow (step (step n))
      (DecimalDigits.output (T (columnSum d L) L)) L hcanR
      (by rw [← hRrow]; exact hcR)
    simpa only [← hRrow] using h
  have hsmall :
      ∀ i, i < L + 1 →
        nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)
          (L + 1)) (L + 1) i ≤ 9 := by
    have h := canonical_growth_three_small
      (step (step (step n))) (DecimalDigits.output (R (columnSum d L) L)) L
      hcanQ
      (by rw [← hQrow]; exact hg)
      (by rw [← hQrow]; exact h0)
      (by rw [← hQrow]; exact h1)
      (by rw [← hQrow]; exact h2)
      hpal7
    simpa only [← hQrow] using h
  have hSupport : TailCases (columnSum d L 10)
      (carry (columnSum d L) (L - 10)) (Q (columnSum d L) L 9) := by
    rcases hScalar with hGood | hBad
    · exact hGood
    · exact False.elim (future_seven_impossible (Q (columnSum d L) L) L
        hLseventeen hQad hg h0 h1 hsmall hFutureZeros.2.1 hFutureZeros.2.2
        hBad.1 hBad.2.1 hBad.2.2)
  refine ⟨hLseventeen, hFutureZeros.1, hFutureZeros.2.1, hFutureZeros.2.2, ?_, ?_⟩
  · exact hSupport
  · exact ⟨a, p, V, W, ha, hp, hV, hWV, hLW, hGrowA, hGrowP, hAP, hPU,
      hA8, hIncoming.1, hP8, hP9, hIncoming.2.1, hIncoming.2.2.1,
      hIncoming.2.2.2.1, hPdeep⟩

#print axioms actual196_0001000_ten_eight_four_nine_eighteen

end P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineEighteen
