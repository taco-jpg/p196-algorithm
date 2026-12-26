import P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineEighteen

/-!
SOURCE_ONLY_UNCOMPILED.
Correlated tenth-index support on the SAME actual196 Eight18 history.
The original seventeen binders and fourteen premises are unchanged; the
five branch conditions remain implications. Eight18 has three successful
original native stages, with full ZIP custody and input admission pending
at this source freeze.
The new 80-assignment guard projection retains 34 quadruples. Its sole
extra triple (9,9,3), relative to the retained exploratory 29 triples, is
removed below by a separate actual B -> C -> D carry contradiction.
No historical model is rerun. No finite prefix is asserted to be a word.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenTenthSupport

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.OuterElevenSupport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 8000000

/-- Coordinates are U10, Q9, Q10, and the actual carry Q (L-10). -/
def tenthRows : List (Nat × Nat × Nat × Nat) :=
  [
    (0, 5, 7, 0),
    (0, 5, 9, 0),
    (0, 5, 9, 1),
    (0, 5, 10, 1),
    (0, 5, 11, 1),
    (0, 5, 13, 1),
    (0, 5, 14, 1),
    (1, 5, 9, 0),
    (1, 5, 9, 1),
    (1, 5, 15, 1),
    (1, 5, 16, 1),
    (1, 5, 18, 1),
    (1, 6, 0, 0),
    (1, 6, 1, 0),
    (2, 6, 3, 0),
    (2, 6, 4, 0),
    (2, 6, 5, 0),
    (2, 6, 6, 0),
    (2, 6, 8, 0),
    (2, 6, 9, 0),
    (2, 6, 9, 1),
    (2, 6, 10, 1),
    (3, 6, 12, 1),
    (3, 6, 13, 1),
    (3, 6, 14, 1),
    (3, 6, 15, 1),
    (3, 6, 17, 1),
    (3, 6, 18, 1),
    (9, 5, 9, 0),
    (9, 5, 9, 1),
    (9, 6, 0, 0),
    (9, 9, 5, 0),
    (9, 9, 6, 0)
  ]

def EighteenTenthSupport (w q9 q10 k : Nat) : Prop :=
  (w, q9, q10, k) ∈ tenthRows ∧
    (w = 9 → q9 = 9 → (q10 = 5 ∨ q10 = 6) ∧ k = 0)

instance (w q9 q10 k : Nat) : Decidable (EighteenTenthSupport w q9 q10 k) := by
  unfold EighteenTenthSupport
  infer_instance

private def PriorTail (w a q9 : Nat) : Prop :=
  (w = 0 ∧ a = 0 ∧ q9 = 5) ∨
  (w = 1 ∧ a = 0 ∧ (q9 = 5 ∨ q9 = 6)) ∨
  ((w = 2 ∨ w = 3) ∧ a = 0 ∧ q9 = 6) ∨
  (w = 9 ∧ ((a = 0 ∧ (q9 = 5 ∨ q9 = 6)) ∨ (a = 1 ∧ q9 = 9)))

private theorem prior_values (w a q9 : Nat) (h : PriorTail w a q9) :
    w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 9 := by
  unfold PriorTail at h
  omega

private theorem prior_q9_bound (w a q9 : Nat) (h : PriorTail w a q9) :
    q9 ≤ 9 := by
  unfold PriorTail at h
  omega

private structure TenthModel where
  ua : Nat
  t10 : Nat
  tb : Nat
  r10 : Nat
  rc : Nat
  q9 : Nat
  q10 : Nat
  qe : Nat
  b9 : Nat
  b10 : Nat

private def model (w u t r e : Nat) : TenthModel :=
  let ua := (w + u) / 10
  let t10 := (w + 1) % 10 + (w + u) % 10
  let tb := (t10 + t) / 10
  let r10 := (t10 + 1) % 10 + (t10 + t) % 10
  let rc := (r10 + r) / 10
  let q9 := 5 + 4 * ua + 2 * tb + rc
  let q10 := (r10 + 1) % 10 + (r10 + r) % 10
  let qe := (q10 + e) / 10
  let b9 := q9 + (q9 + qe) / 10
  let b10 := q10 % 10 + (q9 + qe) % 10
  ⟨ua, t10, tb, r10, rc, q9, q10, qe, b9, b10⟩

private def PortGuard (w u t r e : Nat) : Prop :=
  let m := model w u t r e
  PriorTail w m.ua m.q9 ∧ Compatible 0 m.b9 ∧ Compatible m.b9 m.b10

private instance (w u t r e : Nat) : Decidable (PortGuard w u t r e) := by
  unfold PortGuard PriorTail Compatible labelClass
  infer_instance

private def check (w u t r e : Nat) : Bool :=
  decide (PortGuard w u t r e →
    EighteenTenthSupport w (model w u t r e).q9
      (model w u t r e).q10 (model w u t r e).qe ∨
    (w = 9 ∧ (model w u t r e).q9 = 9 ∧ (model w u t r e).q10 = 3))

private theorem check_sound (w u t r e : Nat) (h : check w u t r e = true) :
    PortGuard w u t r e →
    EighteenTenthSupport w (model w u t r e).q9
      (model w u t r e).q10 (model w u t r e).qe ∨
    (w = 9 ∧ (model w u t r e).q9 = 9 ∧ (model w u t r e).q10 = 3) := by
  exact of_decide_eq_true h

private def rowCheck (w : Nat) : Bool :=
  check w 0 0 0 0 && (check w 0 0 0 1 && (check w 0 0 1 0 && (check w 0 0 1 1 && (check w 0 1 0 0 && (check w 0 1 0 1 && (check w 0 1 1 0 && (check w 0 1 1 1 && (check w 1 0 0 0 && (check w 1 0 0 1 && (check w 1 0 1 0 && (check w 1 0 1 1 && (check w 1 1 0 0 && (check w 1 1 0 1 && (check w 1 1 1 0 && (check w 1 1 1 1)))))))))))))))

private theorem row_0 : rowCheck 0 = true := by
  rfl

private theorem row_1 : rowCheck 1 = true := by
  rfl

private theorem row_2 : rowCheck 2 = true := by
  rfl

private theorem row_3 : rowCheck 3 = true := by
  rfl

private theorem row_9 : rowCheck 9 = true := by
  rfl

private theorem row_certificate (w : Nat)
    (hw : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 9) :
    rowCheck w = true := by
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact row_0
  · exact row_1
  · exact row_2
  · exact row_3
  · exact row_9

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

private theorem seven_index (t : Nat) :
    t + 7 = ((((((t + 1) + 1) + 1) + 1) + 1) + 1) + 1 := by
  omega

private theorem bit_mod (b : Nat) (hb : b ≤ 1) : b % 10 = b := by
  omega

private theorem nine_zero_div (q : Nat) (hq : q ≤ 9) : (q + 0) / 10 = 0 := by
  omega

private theorem twelve_bit_div (b : Nat) (hb : b ≤ 1) :
    (12 + b) / 10 = 1 := by
  omega

private theorem twelve_bit_emission (b : Nat) (hb : b ≤ 1) :
    (12 + 0) % 10 + (12 + b) % 10 = 4 + b := by
  omega

private theorem zero_one_emission (b : Nat) (hb : b ≤ 1) :
    (0 + b) % 10 + (0 + 1) % 10 = b + 1 := by
  omega

private theorem add_one_bound (b : Nat) (hb : b ≤ 1) : b + 1 ≤ 2 := by
  omega

private theorem four_add_bound (b : Nat) (hb : b ≤ 1) : 4 + b ≤ 5 := by
  omega

private theorem check_of_row (w u t r e : Nat)
    (hu : u ≤ 1) (ht : t ≤ 1) (hr : r ≤ 1) (he : e ≤ 1)
    (h : rowCheck w = true) : check w u t r e = true := by
  simp only [rowCheck, Bool.and_eq_true] at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  rcases bit_cases u hu with rfl | rfl
  all_goals rcases bit_cases t ht with rfl | rfl
  all_goals rcases bit_cases r hr with rfl | rfl
  all_goals rcases bit_cases e he with rfl | rfl
  all_goals assumption

private theorem scalar_correlated_support
    (w u t r e a v b x c q9 q10 k b9 b10 : Nat)
    (hw : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 9)
    (hu : u ≤ 1) (ht : t ≤ 1) (hr : r ≤ 1) (he : e ≤ 1)
    (ha : a = (w + u) / 10)
    (hv : v = (w + 1) % 10 + (w + u) % 10)
    (hb : b = (v + t) / 10)
    (hx : x = (v + 1) % 10 + (v + t) % 10)
    (hc : c = (x + r) / 10)
    (hq9 : q9 = 5 + 4 * a + 2 * b + c)
    (hq10 : q10 = (x + 1) % 10 + (x + r) % 10)
    (hk : k = (q10 + e) / 10)
    (hb9 : b9 = q9 + (q9 + k) / 10)
    (hb10 : b10 = q10 % 10 + (q9 + k) % 10)
    (hTail : PriorTail w a q9)
    (hCompatible8 : Compatible 0 b9)
    (hCompatible9 : Compatible b9 b10) :
    EighteenTenthSupport w q9 q10 k ∨ (w = 9 ∧ q9 = 9 ∧ q10 = 3) := by
  subst a
  subst v
  subst b
  subst x
  subst c
  subst q9
  subst q10
  subst k
  subst b9
  subst b10
  have hcert := check_of_row w u t r e hu ht hr he (row_certificate w hw)
  apply check_sound w u t r e hcert
  exact ⟨hTail, hCompatible8, hCompatible9⟩

/-- The extra local-guard triple is impossible on the SAME growing history.
This proof uses the actual next two nongrowth rows, not an old model record. -/
private theorem future_nine_three_impossible
    (q : Nat → Nat) (L : Nat) (hL : 17 ≤ L) (hq : Admissible L q)
    (hg : carry q L = 1)
    (h0 : carry (nextColumns q L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ i, i < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) i ≤ 9)
    (hq7 : q 7 = 0) (hq8 : q 8 = 0) (hq9 : q 9 = 9) (hq10 : q 10 = 3) :
    False := by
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
  have hi7 : 7 < L := at_most_ten_lt L 7 hL15 (by decide)
  have hi8 : 8 < L := at_most_ten_lt L 8 hL15 (by decide)
  have hi9 : 9 < L := at_most_ten_lt L 9 hL15 (by decide)
  have hi10 : 10 < L := at_most_ten_lt L 10 hL15 (by decide)
  have hi8g : 8 < L + 1 := at_most_ten_lt (L + 1) 8 hLg15 (by decide)
  have hi9g : 9 < L + 1 := at_most_ten_lt (L + 1) 9 hLg15 (by decide)
  have hi10g : 10 < L + 1 := at_most_ten_lt (L + 1) 10 hLg15 (by decide)
  have hqBit7 := row_bit q L hq 7 (Nat.le_of_lt hi7)
  have hqCut11 := row_bit q L hq (L - 11) (Nat.sub_le L 11)
  have hqLow8 : carry q 8 = 0 := by
    rw [low_step q 7, hq7]
    exact small_sum_div 0 (carry q 7) (by decide) hqBit7
  have hqLow9 : carry q 9 = 0 := by
    rw [low_step q 8, hq8, hqLow8]
  have hqLow10 : carry q 10 = 0 := by
    rw [low_step q 9, hq9, hqLow9]
  have hqHigh10 : carry q (L - 10) = 0 := by
    have h := high_step q L 10 hi10 hq
    rw [hq10] at h
    exact h.trans (small_sum_div 3 (carry q (L - 11)) (by decide) hqCut11)
  have hqHigh9 : carry q (L - 9) = 0 := by
    rw [high_step q L 9 hi9 hq, hq9, hqHigh10]
  have hqHigh8 : carry q (L - 8) = 0 := by
    rw [high_step q L 8 hi8 hq, hq8, hqHigh9]
  have hB8 : B 8 = 0 := by
    have h := grow_step q L 7 hi8 hq hg
    rw [hq8, hqLow8, hq7, hqHigh8] at h
    exact h
  have hB9 : B 9 = 9 := by
    have h := grow_step q L 8 hi9 hq hg
    rw [hq9, hqLow9, hq8, hqHigh9] at h
    exact h
  have hB10 : B 10 = 12 := by
    have h := grow_step q L 9 hi10 hq hg
    rw [hq10, hqLow10, hq9, hqHigh10] at h
    exact h
  have hBBit8 := row_bit B (L + 1) hB 8 (Nat.le_of_lt hi8g)
  have hBCut11 := row_bit B (L + 1) hB ((L + 1) - 11) (Nat.sub_le (L + 1) 11)
  have hBLow9 : carry B 9 = 0 := by
    rw [low_step B 8, hB8]
    exact small_sum_div 0 (carry B 8) (by decide) hBBit8
  have hBLow10 : carry B 10 = 0 := by
    rw [low_step B 9, hB9, hBLow9]
  have hBHigh10 : carry B ((L + 1) - 10) = 1 := by
    have h := high_step B (L + 1) 10 hi10g hB
    rw [hB10] at h
    exact h.trans (twelve_bit_div (carry B ((L + 1) - 11)) hBCut11)
  have hBHigh9 : carry B ((L + 1) - 9) = 1 := by
    rw [high_step B (L + 1) 9 hi9g hB, hB9, hBHigh10]
  have hC8eq : C 8 = carry B 8 + 1 := by
    have h := ng_step B (L + 1) 8 hi8g hB h0
    rw [hB8, hBHigh9] at h
    exact h.trans (zero_one_emission (carry B 8) hBBit8)
  have hC8 : C 8 ≤ 2 := by
    rw [hC8eq]
    exact add_one_bound (carry B 8) hBBit8
  have hC9 : C 9 = 9 := by
    have h := ng_step B (L + 1) 9 hi9g hB h0
    rw [hB9, hBLow9, hBHigh10] at h
    exact h
  have hC10eq : C 10 = 4 + carry B ((L + 1) - 11) := by
    have h := ng_step B (L + 1) 10 hi10g hB h0
    rw [hB10, hBLow10] at h
    exact h.trans (twelve_bit_emission (carry B ((L + 1) - 11)) hBCut11)
  have hC10 : C 10 ≤ 5 := by
    rw [hC10eq]
    exact four_add_bound (carry B ((L + 1) - 11)) hBCut11
  have hCBit8 := row_bit C (L + 1) hC 8 (Nat.le_of_lt hi8g)
  have hCCut11 := row_bit C (L + 1) hC ((L + 1) - 11) (Nat.sub_le (L + 1) 11)
  have hCLow9 : carry C 9 = 0 := by
    rw [low_step C 8]
    exact small_sum_div (C 8) (carry C 8)
      (Nat.le_trans hC8 (by decide : 2 ≤ 8)) hCBit8
  have hCHigh10 : carry C ((L + 1) - 10) = 0 := by
    have h := high_step C (L + 1) 10 hi10g hC
    exact h.trans (small_sum_div (C 10) (carry C ((L + 1) - 11))
      (Nat.le_trans hC10 (by decide : 5 ≤ 8)) hCCut11)
  have hD9 : nextColumns C (L + 1) 9 = 18 := by
    have h := ng_step C (L + 1) 9 hi9g hC h1
    rw [hC9, hCLow9, hCHigh10] at h
    exact h
  have hs := hsmall 9 hi9g
  change nextColumns C (L + 1) 9 ≤ 9 at hs
  rw [hD9] at hs
  exact (by decide : ¬ (18 : Nat) ≤ 9) hs

/-- All four boundary bits and both B adjacencies are tied to these SAME rows. -/
private theorem physical_tenth
    (U : Nat → Nat) (L : Nat) (hL : 17 ≤ L) (hU : Admissible L U)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0) (hg : carry (Q U L) L = 1)
    (h0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hU5 : U 5 = 8) (hU6 : U 6 = 3) (hU7 : U 7 = 4)
    (hU8 : U 8 = 9) (hU9 : U 9 = 18)
    (hQ7 : Q U L 7 = 0) (hQ8 : Q U L 8 = 0)
    (hTail : PriorTail (U 10) (carry U (L - 10)) (Q U L 9))
    (hAdjacent8 : Compatible (nextColumns (Q U L) L 8)
      (nextColumns (Q U L) L 9))
    (hAdjacent9 : Compatible (nextColumns (Q U L) L 9)
      (nextColumns (Q U L) L 10))
    (hsmall : ∀ i, i < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) i ≤ 9) :
    EighteenTenthSupport (U 10) (Q U L 9) (Q U L 10)
      (carry (Q U L) (L - 10)) := by
  have hT : Admissible L (T U L) := by
    simpa only [nextWidth, hcU, if_true] using
      NormalizationBridge.admissible_next U L hU
  have hR : Admissible L (R U L) := by
    simpa only [nextWidth, hcT, if_true] using
      NormalizationBridge.admissible_next (T U L) L hT
  have hQ : Admissible L (Q U L) := by
    simpa only [nextWidth, hcR, if_true] using
      NormalizationBridge.admissible_next (R U L) L hR
  have hL15 := weaken_width L hL
  have hi7 : 7 < L := at_most_ten_lt L 7 hL15 (by decide)
  have hi8 : 8 < L := at_most_ten_lt L 8 hL15 (by decide)
  have hi9 : 9 < L := at_most_ten_lt L 9 hL15 (by decide)
  have hi10 : 10 < L := at_most_ten_lt L 10 hL15 (by decide)
  have hEq := actual_tail_equations U L hL hU hT hR hcU hcT hcR
    hU5 hU6 hU7 hU8 hU9
  have hu := row_bit U L hU (L - 11) (Nat.sub_le L 11)
  have ht := row_bit (T U L) L hT (L - 11) (Nat.sub_le L 11)
  have hr := row_bit (R U L) L hR (L - 11) (Nat.sub_le L 11)
  have he := row_bit (Q U L) L hQ (L - 11) (Nat.sub_le L 11)
  have hqBit7 := row_bit (Q U L) L hQ 7 (Nat.le_of_lt hi7)
  have hqHigh9Bound := row_bit (Q U L) L hQ (L - 9) (Nat.sub_le L 9)
  have hqBound : Q U L 9 ≤ 9 := prior_q9_bound _ _ _ hTail
  have hQLow8 : carry (Q U L) 8 = 0 := by
    rw [low_step (Q U L) 7, hQ7]
    exact small_sum_div 0 (carry (Q U L) 7) (by decide) hqBit7
  have hQLow9 : carry (Q U L) 9 = 0 := by
    rw [low_step (Q U L) 8, hQ8, hQLow8]
  have hQLow10 : carry (Q U L) 10 = 0 := by
    rw [low_step (Q U L) 9, hQLow9]
    exact nine_zero_div _ hqBound
  have hQHigh9 : carry (Q U L) (L - 9) =
      (Q U L 9 + carry (Q U L) (L - 10)) / 10 :=
    high_step (Q U L) L 9 hi9 hQ
  have hQHigh8 : carry (Q U L) (L - 8) = 0 := by
    have h := high_step (Q U L) L 8 hi8 hQ
    rw [hQ8] at h
    exact h.trans (small_sum_div 0 (carry (Q U L) (L - 9))
      (by decide) hqHigh9Bound)
  have hB8 : nextColumns (Q U L) L 8 = 0 := by
    have h := grow_step (Q U L) L 7 hi8 hQ hg
    rw [hQ8, hQLow8, hQ7, hQHigh8] at h
    exact h
  have hB9 : nextColumns (Q U L) L 9 =
      Q U L 9 + (Q U L 9 + carry (Q U L) (L - 10)) / 10 := by
    have h : nextColumns (Q U L) L 9 =
        (Q U L 9 + carry (Q U L) 9) % 10 +
        (Q U L 8 + carry (Q U L) (L - 9)) % 10 :=
      grow_step (Q U L) L 8 hi9 hQ hg
    simp only [hQLow9, hQ8, Nat.add_zero, Nat.zero_add] at h
    rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hqBound (by decide : 9 < 10)),
      bit_mod (carry (Q U L) (L - 9)) hqHigh9Bound, hQHigh9] at h
    exact h
  have hB10 : nextColumns (Q U L) L 10 =
      Q U L 10 % 10 + (Q U L 9 + carry (Q U L) (L - 10)) % 10 := by
    have h := grow_step (Q U L) L 9 hi10 hQ hg
    rw [hQLow10, Nat.add_zero] at h
    exact h
  have hCompatible8 : Compatible 0 (nextColumns (Q U L) L 9) := by
    rw [hB8] at hAdjacent8
    exact hAdjacent8
  have hScalar := scalar_correlated_support
    (U 10) (carry U (L - 11)) (carry (T U L) (L - 11))
    (carry (R U L) (L - 11)) (carry (Q U L) (L - 11))
    (carry U (L - 10)) (T U L 10) (carry (T U L) (L - 10))
    (R U L 10) (carry (R U L) (L - 10)) (Q U L 9) (Q U L 10)
    (carry (Q U L) (L - 10)) (nextColumns (Q U L) L 9)
    (nextColumns (Q U L) L 10)
    (prior_values _ _ _ hTail) hu ht hr he
    (high_step U L 10 hi10 hU) hEq.2.1
    (high_step (T U L) L 10 hi10 hT) hEq.2.2.1
    (high_step (R U L) L 10 hi10 hR) hEq.1 hEq.2.2.2
    (high_step (Q U L) L 10 hi10 hQ) hB9 hB10 hTail hCompatible8 hAdjacent9
  rcases hScalar with hSupport | hBad
  · exact hSupport
  · exact False.elim (future_nine_three_impossible (Q U L) L hL hQ hg h0 h1
      hsmall hQ7 hQ8 hBad.2.1 hBad.2.2)

private theorem actual_future_constraints
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hcU : carry (columnSum d L) L = 0)
    (hcT : carry (T (columnSum d L) L) L = 0)
    (hcR : carry (R (columnSum d L) L) L = 0)
    (hg : carry (Q (columnSum d L) L) L = 1)
    (h0 : carry (nextColumns (Q (columnSum d L) L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (orbit 196 (t + 7)))
    :
    (∀ i, i + 1 < L + 1 →
      Compatible (nextColumns (Q (columnSum d L) L) L i)
        (nextColumns (Q (columnSum d L) L) L (i + 1))) ∧
    (∀ i, i < L + 1 →
      nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)
        (L + 1)) (L + 1) i ≤ 9) := by
  have hpal7 :
      Palindrome (step (step (step (step (step (step (step (orbit 196 t)))))))) := by
    simpa only [seven_index t, orbit] using hpal
  have hTrow : T (columnSum d L) L = columnSum (DecimalDigits.output (columnSum d L)) L := by
    funext i
    simp only [T, nextColumns, hcU, if_true]
  have hRrow : R (columnSum d L) L = columnSum (DecimalDigits.output (T (columnSum d L) L)) L := by
    funext i
    simp only [R, nextColumns, hcT, if_true]
  have hQrow : Q (columnSum d L) L = columnSum (DecimalDigits.output (R (columnSum d L) L)) L := by
    funext i
    simp only [Q, nextColumns, hcR, if_true]
  have hcanT : Canonical (step (orbit 196 t)) (DecimalDigits.output (columnSum d L)) L :=
    canonical_next_no_overflow (orbit 196 t) d L hcan hcU
  have hcanR : Canonical (step (step (orbit 196 t)))
      (DecimalDigits.output (T (columnSum d L) L)) L := by
    have h := canonical_next_no_overflow (step (orbit 196 t))
      (DecimalDigits.output (columnSum d L)) L hcanT
      (by rw [← hTrow]; exact hcT)
    simpa only [← hTrow] using h
  have hcanQ : Canonical (step (step (step (orbit 196 t))))
      (DecimalDigits.output (R (columnSum d L) L)) L := by
    have h := canonical_next_no_overflow (step (step (orbit 196 t)))
      (DecimalDigits.output (T (columnSum d L) L)) L hcanR
      (by rw [← hRrow]; exact hcR)
    simpa only [← hRrow] using h
  have hBcan : Canonical (step (step (step (step (orbit 196 t)))))
      (extended (Q (columnSum d L) L) L) (L + 1) := by
    have h := canonical_next_overflow (step (step (step (orbit 196 t))))
      (DecimalDigits.output (R (columnSum d L) L)) L hcanQ
      (by rw [← hQrow]; exact hg)
    simpa only [← hQrow] using h
  have hBrow : nextColumns (Q (columnSum d L) L) L =
      columnSum (extended (Q (columnSum d L) L) L) (L + 1) := by
    funext i
    simp only [nextColumns, hg, Nat.one_ne_zero, if_false]
  constructor
  · intro i hi
    have hcompat := canonical_three_nongrowth_adjacent
      (step (step (step (step (orbit 196 t)))))
      (extended (Q (columnSum d L) L) L) (L + 1) hBcan
      (by rw [← hBrow]; exact h0)
      (by rw [← hBrow]; exact h1)
      (by rw [← hBrow]; exact h2) hpal7 i hi
    simpa only [← hBrow] using hcompat
  · have hsmall := canonical_three_nongrowth_small
      (step (step (step (step (orbit 196 t)))))
      (extended (Q (columnSum d L) L) L) (L + 1) hBcan
      (by rw [← hBrow]; exact h0)
      (by rw [← hBrow]; exact h1)
      (by rw [← hBrow]; exact h2) hpal7
    simpa only [← hBrow] using hsmall

theorem actual196_0001000_ten_eight_eighteen_tenth_support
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
    EighteenTenthSupport (columnSum d L 10)
      (Q (columnSum d L) L 9) (Q (columnSum d L) L 10)
      (carry (Q (columnSum d L) L) (L - 10)) := by
  intro hUfour hUfive hUseven hUeight hUnine
  have hPrior :=
    OuterElevenTenEightFourNineEighteen.actual196_0001000_ten_eight_four_nine_eighteen
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
      hUfour hUfive hUseven hUeight hUnine
  obtain ⟨hLseventeen, _hQsix, hQseven, hQeight, hPaired, _history⟩ := hPrior
  have hTail : PriorTail (columnSum d L 10)
      (carry (columnSum d L) (L - 10)) (Q (columnSum d L) L 9) := hPaired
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
  have hU : Admissible L (columnSum d L) :=
    NormalizationBridge.canonical_admissible (orbit 196 t) d L hcan
  have hFuture := actual_future_constraints t d L hcan hcU hcT hcR hg h0 h1 h2 hpal
  have hAdjacent8 := hFuture.1 8
    (Nat.lt_trans (Nat.lt_of_lt_of_le (by decide : 9 < 17) hLseventeen)
      (Nat.lt_succ_self L))
  have hAdjacent9 := hFuture.1 9
    (Nat.lt_trans (Nat.lt_of_lt_of_le (by decide : 10 < 17) hLseventeen)
      (Nat.lt_succ_self L))
  exact physical_tenth (columnSum d L) L hLseventeen hU hcU hcT hcR hg h0 h1
    hUfive hUsix hUseven hUeight hUnine hQseven hQeight hTail
    hAdjacent8 hAdjacent9 hFuture.2

#print axioms actual196_0001000_ten_eight_eighteen_tenth_support

end P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenTenthSupport
