import P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineSeventeen

/-!
SOURCE_ONLY_UNCOMPILED.
Necessary correlated eleventh-column support on the SAME actual196 Eight17
history. The original seventeen binders and fourteen premises are unchanged;
the five branch conditions remain implications in the conclusion.
The exact prior Eight17 source had three successful original native stages
at source freeze, with complete ZIP custody and input admission still pending.
The four reflected bits at L-11 belong to the SAME U,T,R,Q rows. Both
adjacent Compatible conditions refer to the SAME canonical growing row B.
No finite prefix is asserted to be a word or an actual reachable state.
Q9!=3 is already known from accepted Eight49 and is not a novelty claim.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenEleventhSupport

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightContinuation

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 8000000

/-- Tuple coordinates: U10, Q9, Q10, and the actual reflected cut carry Q (L-10). -/
def eleventhRows : List (Nat × Nat × Nat × Nat) :=
  [
    (11, 1, 9, 0),
    (11, 1, 9, 1),
    (11, 1, 15, 1),
    (11, 1, 17, 1),
    (11, 1, 18, 1),
    (11, 2, 0, 0),
    (11, 2, 2, 0),
    (12, 2, 3, 0),
    (12, 2, 4, 0),
    (12, 2, 5, 0),
    (13, 2, 11, 1),
    (13, 2, 12, 1),
    (13, 2, 13, 1),
    (13, 2, 14, 1),
    (14, 1, 9, 0),
    (14, 1, 9, 1),
    (14, 2, 0, 0),
    (16, 4, 0, 0),
    (16, 4, 1, 0),
    (16, 4, 2, 0),
    (17, 4, 3, 0),
    (17, 4, 5, 0),
    (17, 4, 6, 0),
    (17, 4, 7, 0),
    (17, 4, 8, 0),
    (17, 4, 9, 1),
    (17, 4, 10, 1),
    (18, 4, 11, 1),
    (18, 4, 12, 1),
    (18, 4, 14, 1),
    (18, 4, 15, 1),
    (18, 4, 16, 1),
    (18, 4, 17, 1)
  ]

def SeventeenEleventhSupport (u q9 q10 k : Nat) : Prop :=
  (u, q9, q10, k) ∈ eleventhRows ∧ u ≠ 15 ∧
    (u = 17 → q9 = 4 → q10 = 9 → k = 1)

instance (u q9 q10 k : Nat) : Decidable (SeventeenEleventhSupport u q9 q10 k) := by
  unfold SeventeenEleventhSupport
  infer_instance

private structure EleventhModel where
  ua : Nat
  t10 : Nat
  tb : Nat
  r10 : Nat
  rc : Nat
  q9 : Nat
  q10 : Nat
  qe : Nat
  b10 : Nat

private def model (u a b c e : Nat) : EleventhModel :=
  let ua := (u + a) / 10
  let t10 := (u + 1) % 10 + (u + a) % 10
  let tb := (t10 + b) / 10
  let r10 := (t10 + 1) % 10 + (t10 + b) % 10
  let rc := (r10 + c) / 10
  let q9 := 1 + 2 * tb + rc
  let q10 := (r10 + 1) % 10 + (r10 + c) % 10
  let qe := (q10 + e) / 10
  let b10 := q10 % 10 + (q9 + qe) % 10
  ⟨ua, t10, tb, r10, rc, q9, q10, qe, b10⟩

private def PortGuard (u a b c e : Nat) : Prop :=
  let m := model u a b c e
  m.ua = 1 ∧ 1 ≤ m.q9 ∧ m.q9 ≤ 4 ∧
    Compatible 0 m.q9 ∧ Compatible m.q9 m.b10

private instance (u a b c e : Nat) : Decidable (PortGuard u a b c e) := by
  unfold PortGuard Compatible labelClass
  infer_instance

private def check (u a b c e : Nat) : Bool :=
  decide (PortGuard u a b c e →
    SeventeenEleventhSupport u (model u a b c e).q9
      (model u a b c e).q10 (model u a b c e).qe)

private theorem check_sound (u a b c e : Nat) (h : check u a b c e = true) :
    PortGuard u a b c e →
    SeventeenEleventhSupport u (model u a b c e).q9
      (model u a b c e).q10 (model u a b c e).qe := by
  exact of_decide_eq_true h

private theorem bit_cases (b : Nat) (hb : b ≤ 1) : b = 0 ∨ b = 1 := by
  omega

private theorem u_cases (u : Nat) (hlo : 11 ≤ u) (hhi : u ≤ 18) :
    u = 11 ∨ u = 12 ∨ u = 13 ∨ u = 14 ∨
    u = 15 ∨ u = 16 ∨ u = 17 ∨ u = 18 := by
  omega

private theorem ten_width_cases (L : Nat) (hL : 10 ≤ L) : L = 10 ∨ 11 ≤ L := by
  omega

private theorem small_bit_zero (q k : Nat) (hq : q ≤ 4) (hk : k ≤ 1) :
    (q + k) / 10 = 0 := by
  omega

private theorem ten_bit_one (b : Nat) (hb : b ≤ 1) :
    (10 + b + 1) / 10 = 1 := by
  omega

private theorem seven_index (t : Nat) :
    t + 7 = ((((((t + 1) + 1) + 1) + 1) + 1) + 1) + 1 := by
  omega

private def rowCheck (u : Nat) : Bool :=
  check u 0 0 0 0 && (check u 0 0 0 1 && (check u 0 0 1 0 && (check u 0 0 1 1 && (check u 0 1 0 0 && (check u 0 1 0 1 && (check u 0 1 1 0 && (check u 0 1 1 1 && (check u 1 0 0 0 && (check u 1 0 0 1 && (check u 1 0 1 0 && (check u 1 0 1 1 && (check u 1 1 0 0 && (check u 1 1 0 1 && (check u 1 1 1 0 && (check u 1 1 1 1)))))))))))))))

private theorem row_11 : rowCheck 11 = true := by
  rfl

private theorem row_12 : rowCheck 12 = true := by
  rfl

private theorem row_13 : rowCheck 13 = true := by
  rfl

private theorem row_14 : rowCheck 14 = true := by
  rfl

private theorem row_15 : rowCheck 15 = true := by
  rfl

private theorem row_16 : rowCheck 16 = true := by
  rfl

private theorem row_17 : rowCheck 17 = true := by
  rfl

private theorem row_18 : rowCheck 18 = true := by
  rfl

private theorem row_certificate (u : Nat) (hlo : 11 ≤ u) (hhi : u ≤ 18) :
    rowCheck u = true := by
  rcases u_cases u hlo hhi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_11
  · exact row_12
  · exact row_13
  · exact row_14
  · exact row_15
  · exact row_16
  · exact row_17
  · exact row_18

private theorem check_of_row (u a b c e : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (he : e ≤ 1)
    (h : rowCheck u = true) : check u a b c e = true := by
  simp only [rowCheck, Bool.and_eq_true] at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  rcases bit_cases a ha with rfl | rfl
  all_goals rcases bit_cases b hb with rfl | rfl
  all_goals rcases bit_cases c hc with rfl | rfl
  all_goals rcases bit_cases e he with rfl | rfl
  all_goals assumption

private theorem scalar_correlated_support
    (u a b c e t10 tb r10 rc q9 q10 qe b10 : Nat)
    (hlo : 11 ≤ u) (hhi : u ≤ 18)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (he : e ≤ 1)
    (hT10 : t10 = (u + 1) % 10 + (u + a) % 10)
    (hTb : tb = (t10 + b) / 10)
    (hR10 : r10 = (t10 + 1) % 10 + (t10 + b) % 10)
    (hRc : rc = (r10 + c) / 10)
    (hQ9 : q9 = 1 + 2 * tb + rc)
    (hQ10 : q10 = (r10 + 1) % 10 + (r10 + c) % 10)
    (hQe : qe = (q10 + e) / 10)
    (hB10 : b10 = q10 % 10 + (q9 + qe) % 10)
    (hUa : (u + a) / 10 = 1)
    (hQlo : 1 ≤ q9) (hQhi : q9 ≤ 4)
    (hCompatible8 : Compatible 0 q9)
    (hCompatible9 : Compatible q9 b10) :
    SeventeenEleventhSupport u q9 q10 qe := by
  subst t10
  subst tb
  subst r10
  subst rc
  subst q9
  subst q10
  subst qe
  subst b10
  have hcert := check_of_row u a b c e ha hb hc he (row_certificate u hlo hhi)
  apply check_sound u a b c e hcert
  exact ⟨hUa, hQlo, hQhi, hCompatible8, hCompatible9⟩

private structure Ten where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  c4 : Nat
  c5 : Nat
  c6 : Nat
  c7 : Nat
  c8 : Nat
  c9 : Nat

private theorem ten_ext (p q : Ten)
    (h0 : p.c0 = q.c0)
    (h1 : p.c1 = q.c1)
    (h2 : p.c2 = q.c2)
    (h3 : p.c3 = q.c3)
    (h4 : p.c4 = q.c4)
    (h5 : p.c5 = q.c5)
    (h6 : p.c6 = q.c6)
    (h7 : p.c7 = q.c7)
    (h8 : p.c8 = q.c8)
    (h9 : p.c9 = q.c9) : p = q := by
  cases p
  cases q
  cases h0
  cases h1
  cases h2
  cases h3
  cases h4
  cases h5
  cases h6
  cases h7
  cases h8
  cases h9
  rfl

private def readTen (q : Nat → Nat) : Ten :=
  ⟨q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7, q 8, q 9⟩

private def seedTen (x y z : Nat) : Ten := ⟨1, 7, 15, 10, 9, 8, 3, x, y, z⟩

private def lowTen (p : Ten) : Ten :=
  let l0 := 0
  let l1 := (p.c0 + l0) / 10
  let l2 := (p.c1 + l1) / 10
  let l3 := (p.c2 + l2) / 10
  let l4 := (p.c3 + l3) / 10
  let l5 := (p.c4 + l4) / 10
  let l6 := (p.c5 + l5) / 10
  let l7 := (p.c6 + l6) / 10
  let l8 := (p.c7 + l7) / 10
  let l9 := (p.c8 + l8) / 10
  ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9⟩

private def highTen (p : Ten) (a : Nat) : Ten :=
  let h9 := (p.c9 + a) / 10
  let h8 := (p.c8 + h9) / 10
  let h7 := (p.c7 + h8) / 10
  let h6 := (p.c6 + h7) / 10
  let h5 := (p.c5 + h6) / 10
  let h4 := (p.c4 + h5) / 10
  let h3 := (p.c3 + h4) / 10
  let h2 := (p.c2 + h3) / 10
  let h1 := (p.c1 + h2) / 10
  let h0 := (p.c0 + h1) / 10
  ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

private def ngTen (p : Ten) (a : Nat) : Ten :=
  let l := lowTen p
  let h := highTen p a
  ⟨(p.c0 + l.c0) % 10 + (p.c0 + h.c1) % 10,
    (p.c1 + l.c1) % 10 + (p.c1 + h.c2) % 10,
    (p.c2 + l.c2) % 10 + (p.c2 + h.c3) % 10,
    (p.c3 + l.c3) % 10 + (p.c3 + h.c4) % 10,
    (p.c4 + l.c4) % 10 + (p.c4 + h.c5) % 10,
    (p.c5 + l.c5) % 10 + (p.c5 + h.c6) % 10,
    (p.c6 + l.c6) % 10 + (p.c6 + h.c7) % 10,
    (p.c7 + l.c7) % 10 + (p.c7 + h.c8) % 10,
    (p.c8 + l.c8) % 10 + (p.c8 + h.c9) % 10,
    (p.c9 + l.c9) % 10 + (p.c9 + a) % 10⟩

private theorem lowTen_actual (q : Nat → Nat) :
    lowTen (readTen q) =
      ⟨carry q 0, carry q 1, carry q 2, carry q 3, carry q 4, carry q 5, carry q 6, carry q 7, carry q 8, carry q 9⟩ := by
  rfl

private theorem highTen_actual (q : Nat → Nat) (L : Nat)
    (hL : 10 ≤ L) (hs : ∀ i, i < L → q i = q (L - 1 - i)) :
    highTen (readTen q) (carry q (L - 10)) =
      ⟨carry q L, carry q (L - 1), carry q (L - 2), carry q (L - 3), carry q (L - 4), carry q (L - 5), carry q (L - 6), carry q (L - 7), carry q (L - 8), carry q (L - 9)⟩ := by
  have h0 : carry q L =
      (q 0 + carry q (L - 1)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 0
        (Nat.lt_of_lt_of_le (by decide : 0 < 10) hL) hs).2
  have h1 : carry q (L - 1) =
      (q 1 + carry q (L - 2)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 1
        (Nat.lt_of_lt_of_le (by decide : 1 < 10) hL) hs).2
  have h2 : carry q (L - 2) =
      (q 2 + carry q (L - 3)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 2
        (Nat.lt_of_lt_of_le (by decide : 2 < 10) hL) hs).2
  have h3 : carry q (L - 3) =
      (q 3 + carry q (L - 4)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 3
        (Nat.lt_of_lt_of_le (by decide : 3 < 10) hL) hs).2
  have h4 : carry q (L - 4) =
      (q 4 + carry q (L - 5)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 4
        (Nat.lt_of_lt_of_le (by decide : 4 < 10) hL) hs).2
  have h5 : carry q (L - 5) =
      (q 5 + carry q (L - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 5
        (Nat.lt_of_lt_of_le (by decide : 5 < 10) hL) hs).2
  have h6 : carry q (L - 6) =
      (q 6 + carry q (L - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 6
        (Nat.lt_of_lt_of_le (by decide : 6 < 10) hL) hs).2
  have h7 : carry q (L - 7) =
      (q 7 + carry q (L - 8)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 7
        (Nat.lt_of_lt_of_le (by decide : 7 < 10) hL) hs).2
  have h8 : carry q (L - 8) =
      (q 8 + carry q (L - 9)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 8
        (Nat.lt_of_lt_of_le (by decide : 8 < 10) hL) hs).2
  have h9 : carry q (L - 9) =
      (q 9 + carry q (L - 10)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 9
        (Nat.lt_of_lt_of_le (by decide : 9 < 10) hL) hs).2
  apply ten_ext <;> simp only [highTen, readTen, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

private theorem ngTen_actual (q : Nat → Nat) (L : Nat)
    (hL : 10 ≤ L) (hs : ∀ i, i < L → q i = q (L - 1 - i))
    (hc : carry q L = 0) :
    readTen (nextColumns q L) = ngTen (readTen q) (carry q (L - 10)) := by
  have hl := lowTen_actual q
  have hh := highTen_actual q L hL hs
  apply ten_ext
  · change nextColumns q L 0 =
      (q 0 + (lowTen (readTen q)).c0) % 10 +
      (q 0 + (highTen (readTen q) (carry q (L - 10))).c1) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 0
        (Nat.lt_of_lt_of_le (by decide : 0 < 10) hL) hs hc
  · change nextColumns q L 1 =
      (q 1 + (lowTen (readTen q)).c1) % 10 +
      (q 1 + (highTen (readTen q) (carry q (L - 10))).c2) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 1
        (Nat.lt_of_lt_of_le (by decide : 1 < 10) hL) hs hc
  · change nextColumns q L 2 =
      (q 2 + (lowTen (readTen q)).c2) % 10 +
      (q 2 + (highTen (readTen q) (carry q (L - 10))).c3) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 2
        (Nat.lt_of_lt_of_le (by decide : 2 < 10) hL) hs hc
  · change nextColumns q L 3 =
      (q 3 + (lowTen (readTen q)).c3) % 10 +
      (q 3 + (highTen (readTen q) (carry q (L - 10))).c4) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 3
        (Nat.lt_of_lt_of_le (by decide : 3 < 10) hL) hs hc
  · change nextColumns q L 4 =
      (q 4 + (lowTen (readTen q)).c4) % 10 +
      (q 4 + (highTen (readTen q) (carry q (L - 10))).c5) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 4
        (Nat.lt_of_lt_of_le (by decide : 4 < 10) hL) hs hc
  · change nextColumns q L 5 =
      (q 5 + (lowTen (readTen q)).c5) % 10 +
      (q 5 + (highTen (readTen q) (carry q (L - 10))).c6) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 5
        (Nat.lt_of_lt_of_le (by decide : 5 < 10) hL) hs hc
  · change nextColumns q L 6 =
      (q 6 + (lowTen (readTen q)).c6) % 10 +
      (q 6 + (highTen (readTen q) (carry q (L - 10))).c7) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 6
        (Nat.lt_of_lt_of_le (by decide : 6 < 10) hL) hs hc
  · change nextColumns q L 7 =
      (q 7 + (lowTen (readTen q)).c7) % 10 +
      (q 7 + (highTen (readTen q) (carry q (L - 10))).c8) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 7
        (Nat.lt_of_lt_of_le (by decide : 7 < 10) hL) hs hc
  · change nextColumns q L 8 =
      (q 8 + (lowTen (readTen q)).c8) % 10 +
      (q 8 + (highTen (readTen q) (carry q (L - 10))).c9) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 8
        (Nat.lt_of_lt_of_le (by decide : 8 < 10) hL) hs hc
  · change nextColumns q L 9 =
      (q 9 + (lowTen (readTen q)).c9) % 10 +
      (q 9 + carry q (L - 10)) % 10
    rw [hl]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 9
        (Nat.lt_of_lt_of_le (by decide : 9 < 10) hL) hs hc

private def tRow : Ten := ⟨2, 15, 11, 1, 9, 17, 6, 9, 9, 15⟩
private def rRow (b : Nat) : Ten := ⟨5, 11, 3, 4, 9, 14, 14, 9, 9, 10 + b⟩
private def qRow (b c : Nat) : Ten := ⟨11, 2, 7, 9, 9, 9, 10, 0, 0, 1 + 2 * b + c⟩

private theorem t_step : ngTen (seedTen 4 9 17) 1 = tRow := by
  rfl

private theorem r_step (b : Nat) (hb : b ≤ 1) : ngTen tRow b = rRow b := by
  rcases bit_cases b hb with rfl | rfl <;> rfl

private theorem q_step (b c : Nat) (hb : b ≤ 1) (hc : c ≤ 1) :
    ngTen (rRow b) c = qRow b c := by
  rcases bit_cases b hb with rfl | rfl
  all_goals rcases bit_cases c hc with rfl | rfl
  all_goals rfl

private theorem lowTen_successor (q : Nat → Nat) :
    carry q 10 = ((readTen q).c9 + (lowTen (readTen q)).c9) / 10 := by
  rfl

/-- Exact staged row equalities from the supplied U,T,R,Q, sharing both cuts. -/
private theorem physical_prefix_rows
    (U : Nat → Nat) (L : Nat)
    (hU : Admissible L U) (hL : 11 ≤ L)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hSeed : readTen U = seedTen 4 9 17)
    (hCut : carry U (L - 10) = 1) :
    readTen (T U L) = tRow ∧
    readTen (R U L) = rRow (carry (T U L) (L - 10)) ∧
    readTen (Q U L) = qRow (carry (T U L) (L - 10))
      (carry (R U L) (L - 10)) := by
  have hT : Admissible L (T U L) := by
    simpa only [T, nextWidth, hcU, if_true] using
      NormalizationBridge.admissible_next U L hU
  have hR : Admissible L (R U L) := by
    simpa only [R, nextWidth, hcT, if_true] using
      NormalizationBridge.admissible_next (T U L) L hT
  have hLten : 10 ≤ L := Nat.le_trans (by decide : 10 ≤ 11) hL
  have hTb : carry (T U L) (L - 10) ≤ 1 :=
    carry_bounded (T U L) L hT.2.2.1 (L - 10) (Nat.sub_le L 10)
  have hRc : carry (R U L) (L - 10) ≤ 1 :=
    carry_bounded (R U L) L hR.2.2.1 (L - 10) (Nat.sub_le L 10)
  have hTmodel := ngTen_actual U L hLten hU.2.2.2.1 hcU
  change readTen (T U L) = ngTen (readTen U) (carry U (L - 10)) at hTmodel
  rw [hSeed, hCut] at hTmodel
  have hTrow : readTen (T U L) = tRow := hTmodel.trans t_step
  have hRmodel := ngTen_actual (T U L) L hLten hT.2.2.2.1 hcT
  change readTen (R U L) = ngTen (readTen (T U L))
    (carry (T U L) (L - 10)) at hRmodel
  rw [hTrow] at hRmodel
  have hRrow : readTen (R U L) = rRow (carry (T U L) (L - 10)) :=
    hRmodel.trans (r_step _ hTb)
  have hQmodel := ngTen_actual (R U L) L hLten hR.2.2.2.1 hcR
  change readTen (Q U L) = ngTen (readTen (R U L))
    (carry (R U L) (L - 10)) at hQmodel
  rw [hRrow] at hQmodel
  have hQrow : readTen (Q U L) =
      qRow (carry (T U L) (L - 10)) (carry (R U L) (L - 10)) :=
    hQmodel.trans (q_step _ _ hTb hRc)
  exact ⟨hTrow, hRrow, hQrow⟩

/-- A physical two-column bridge; every bit is a carry of the SAME row. -/
private theorem physical_eleventh
    (U : Nat → Nat) (L : Nat) (hU : Admissible L U) (hL : 11 ≤ L)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0) (hg : carry (Q U L) L = 1)
    (hSeed : readTen U = seedTen 4 9 17)
    (hU10 : 11 ≤ U 10) (hCut : carry U (L - 10) = 1)
    (hQlo : 1 ≤ Q U L 9) (hQhi : Q U L 9 ≤ 4)
    (hAdjacent8 : Compatible (nextColumns (Q U L) L 8)
      (nextColumns (Q U L) L 9))
    (hAdjacent9 : Compatible (nextColumns (Q U L) L 9)
      (nextColumns (Q U L) L 10)) :
    SeventeenEleventhSupport (U 10) (Q U L 9) (Q U L 10)
      (carry (Q U L) (L - 10)) := by
  have hi7 : 7 < L := Nat.lt_of_lt_of_le (by decide : 7 < 11) hL
  have hi8 : 8 < L := Nat.lt_of_lt_of_le (by decide : 8 < 11) hL
  have hi9 : 9 < L := Nat.lt_of_lt_of_le (by decide : 9 < 11) hL
  have hi10 : 10 < L := Nat.lt_of_lt_of_le (by decide : 10 < 11) hL
  have hT : Admissible L (T U L) := by
    simpa only [T, nextWidth, hcU, if_true] using
      NormalizationBridge.admissible_next U L hU
  have hR : Admissible L (R U L) := by
    simpa only [R, nextWidth, hcT, if_true] using
      NormalizationBridge.admissible_next (T U L) L hT
  have hQ : Admissible L (Q U L) := by
    simpa only [Q, nextWidth, hcR, if_true] using
      NormalizationBridge.admissible_next (R U L) L hR
  obtain ⟨hTrow, hRrow, hQrow⟩ :=
    physical_prefix_rows U L hU hL hcU hcT hcR hSeed hCut
  have hUa : carry U (L - 11) ≤ 1 :=
    carry_bounded U L hU.2.2.1 (L - 11) (Nat.sub_le L 11)
  have hTb : carry (T U L) (L - 11) ≤ 1 :=
    carry_bounded (T U L) L hT.2.2.1 (L - 11) (Nat.sub_le L 11)
  have hRc : carry (R U L) (L - 11) ≤ 1 :=
    carry_bounded (R U L) L hR.2.2.1 (L - 11) (Nat.sub_le L 11)
  have hQe : carry (Q U L) (L - 11) ≤ 1 :=
    carry_bounded (Q U L) L hQ.2.2.1 (L - 11) (Nat.sub_le L 11)
  have hTcutBound : carry (T U L) (L - 10) ≤ 1 :=
    carry_bounded (T U L) L hT.2.2.1 (L - 10) (Nat.sub_le L 10)
  have hQcutBound : carry (Q U L) (L - 10) ≤ 1 :=
    carry_bounded (Q U L) L hQ.2.2.1 (L - 10) (Nat.sub_le L 10)
  have hULow10 : carry U 10 = 1 := by
    have h := lowTen_successor U
    rw [hSeed] at h
    exact h
  have hTLow10 : carry (T U L) 10 = 1 := by
    have h := lowTen_successor (T U L)
    rw [hTrow] at h
    exact h
  have hRLow10 : carry (R U L) 10 = 1 := by
    have h := lowTen_successor (R U L)
    rw [hRrow] at h
    change carry (R U L) 10 =
      (10 + carry (T U L) (L - 10) + 1) / 10 at h
    exact h.trans (ten_bit_one _ hTcutBound)
  have hQLow8 : carry (Q U L) 8 = 0 := by
    have h := congrArg Ten.c8 (lowTen_actual (Q U L))
    rw [hQrow] at h
    change (0 : Nat) = carry (Q U L) 8 at h
    exact h.symm
  have hQLow9 : carry (Q U L) 9 = 0 := by
    have h := congrArg Ten.c9 (lowTen_actual (Q U L))
    rw [hQrow] at h
    change (0 : Nat) = carry (Q U L) 9 at h
    exact h.symm
  have hQLow10 : carry (Q U L) 10 = 0 := by
    change (Q U L 9 + carry (Q U L) 9) / 10 = 0
    rw [hQLow9]
    exact small_bit_zero _ 0 hQhi (by decide)
  have hQ7 : Q U L 7 = 0 := congrArg Ten.c7 hQrow
  have hQ8 : Q U L 8 = 0 := congrArg Ten.c8 hQrow
  have hQ9 : Q U L 9 =
      1 + 2 * carry (T U L) (L - 10) + carry (R U L) (L - 10) :=
    congrArg Ten.c9 hQrow
  have hUHigh10 : carry U (L - 10) =
      (U 10 + carry U (L - 11)) / 10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition U L 10 hi10 hU.2.2.2.1).2
  have hUhigh : (U 10 + carry U (L - 11)) / 10 = 1 :=
    hUHigh10.symm.trans hCut
  have hT10 : T U L 10 =
      (U 10 + 1) % 10 + (U 10 + carry U (L - 11)) % 10 := by
    simpa only [Nat.sub_sub, hULow10] using
      folded_emission_no_overflow U L 10 hi10 hU.2.2.2.1 hcU
  have hTHigh10 : carry (T U L) (L - 10) =
      (T U L 10 + carry (T U L) (L - 11)) / 10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition (T U L) L 10 hi10 hT.2.2.2.1).2
  have hR10 : R U L 10 =
      (T U L 10 + 1) % 10 + (T U L 10 + carry (T U L) (L - 11)) % 10 := by
    simpa only [Nat.sub_sub, hTLow10] using
      folded_emission_no_overflow (T U L) L 10 hi10 hT.2.2.2.1 hcT
  have hRHigh10 : carry (R U L) (L - 10) =
      (R U L 10 + carry (R U L) (L - 11)) / 10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition (R U L) L 10 hi10 hR.2.2.2.1).2
  have hQ10 : Q U L 10 =
      (R U L 10 + 1) % 10 + (R U L 10 + carry (R U L) (L - 11)) % 10 := by
    simpa only [Nat.sub_sub, hRLow10] using
      folded_emission_no_overflow (R U L) L 10 hi10 hR.2.2.2.1 hcR
  have hQHigh10 : carry (Q U L) (L - 10) =
      (Q U L 10 + carry (Q U L) (L - 11)) / 10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition (Q U L) L 10 hi10 hQ.2.2.2.1).2
  have hQHigh9 : carry (Q U L) (L - 9) = 0 := by
    have h : carry (Q U L) (L - 9) =
        (Q U L 9 + carry (Q U L) (L - 10)) / 10 := by
      simpa only [Nat.sub_sub] using
        (folded_carry_transition (Q U L) L 9 hi9 hQ.2.2.2.1).2
    exact h.trans (small_bit_zero _ _ hQhi hQcutBound)
  have hQHigh8 : carry (Q U L) (L - 8) = 0 := by
    have h : carry (Q U L) (L - 8) =
        (Q U L 8 + carry (Q U L) (L - 9)) / 10 := by
      simpa only [Nat.sub_sub] using
        (folded_carry_transition (Q U L) L 8 hi8 hQ.2.2.2.1).2
    rw [hQ8, hQHigh9] at h
    exact h
  have hQDelay7 : extended (Q U L) L (L - 8) = 0 := by
    have h := folded_delay_update (Q U L) L 7 hi7 hQ.2.2.2.1
    simpa only [Nat.sub_sub, hQ7, hQHigh8] using h
  have hQDelay8 : extended (Q U L) L (L - 9) = 0 := by
    have h := folded_delay_update (Q U L) L 8 hi8 hQ.2.2.2.1
    simpa only [Nat.sub_sub, hQ8, hQHigh9] using h
  have hQDelay9 : extended (Q U L) L (L - 10) =
      (Q U L 9 + carry (Q U L) (L - 10)) % 10 := by
    simpa only [Nat.sub_sub] using
      folded_delay_update (Q U L) L 9 hi9 hQ.2.2.2.1
  have hB8 : nextColumns (Q U L) L 8 = 0 := by
    have h := folded_emission_overflow (Q U L) L 8 hi8 hg
    simpa only [hQ8, hQLow8, hQDelay7] using h
  have hB9 : nextColumns (Q U L) L 9 = Q U L 9 := by
    have h := folded_emission_overflow (Q U L) L 9 hi9 hg
    rw [hQLow9, hQDelay8, Nat.add_zero, Nat.add_zero,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hQhi (by decide : 4 < 10))] at h
    exact h
  have hB10 : nextColumns (Q U L) L 10 =
      Q U L 10 % 10 + (Q U L 9 + carry (Q U L) (L - 10)) % 10 := by
    have h := folded_emission_overflow (Q U L) L 10 hi10 hg
    simpa only [hQLow10, Nat.add_zero, hQDelay9] using h
  have hCompatible8 : Compatible 0 (Q U L 9) := by
    rw [hB8, hB9] at hAdjacent8
    exact hAdjacent8
  have hCompatible9 : Compatible (Q U L 9) (nextColumns (Q U L) L 10) := by
    rw [hB9] at hAdjacent9
    exact hAdjacent9
  exact scalar_correlated_support
    (U 10) (carry U (L - 11)) (carry (T U L) (L - 11))
    (carry (R U L) (L - 11)) (carry (Q U L) (L - 11))
    (T U L 10) (carry (T U L) (L - 10))
    (R U L 10) (carry (R U L) (L - 10)) (Q U L 9) (Q U L 10)
    (carry (Q U L) (L - 10)) (nextColumns (Q U L) L 10)
    hU10 (hU.2.2.1 10 hi10) hUa hTb hRc hQe
    hT10 hTHigh10 hR10 hRHigh10 hQ9 hQ10 hQHigh10 hB10
    hUhigh hQlo hQhi hCompatible8 hCompatible9

private theorem actual_growing_adjacent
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
    (i : Nat) (hi : i + 1 < L + 1) :
    Compatible (nextColumns (Q (columnSum d L) L) L i)
      (nextColumns (Q (columnSum d L) L) L (i + 1)) := by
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
  have hcompat := canonical_three_nongrowth_adjacent
    (step (step (step (step (orbit 196 t)))))
    (extended (Q (columnSum d L) L) L) (L + 1) hBcan
    (by rw [← hBrow]; exact h0)
    (by rw [← hBrow]; exact h1)
    (by rw [← hBrow]; exact h2) hpal7 i hi
  simpa only [← hBrow] using hcompat

theorem actual196_0001000_ten_eight_seventeen_eleventh_support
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
    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 17 →
    SeventeenEleventhSupport (columnSum d L 10)
      (Q (columnSum d L) L 9) (Q (columnSum d L) L 10)
      (carry (Q (columnSum d L) L) (L - 10)) := by
  intro hUfour hUfive hUseven hUeight hUnine
  have hSeventeen :=
    OuterElevenTenEightFourNineSeventeen.actual196_0001000_ten_eight_four_nine_seventeen
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
      hUfour hUfive hUseven hUeight hUnine
  obtain ⟨hU10, hCut, _hQsix, hQlo, hQhi⟩ := hSeventeen
  have hContinuation :=
    OuterElevenTenNinthEightContinuation.actual196_0001000_ten_ninth_eight_continuation
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
  rcases hContinuation with hsmall | ⟨_hUfour, _hLeight, _hUsixBound, hCases⟩
  · exact False.elim ((by decide : ¬ (9 : Nat) ≤ 8)
      (by simpa only [hUfour] using hsmall))
  · rcases hCases with hEight | hNine
    · obtain ⟨_hUfive, hUsix, _hAzero, _hBzero, _hCone, _hDone,
        _hQthree, _hQfour, _hQfive, _hQlarge, hLten, _hNextCases,
        _a, _p, _V, _W, _ha, _hp, _hVeight, _hWV, _hLW, _hGrowA, _hGrowP,
        _hAP, _hPU, _hGrand, _hPred, _hPcut⟩ := hEight
      have hres := OuterElevenActual196Residual.actual196_0001000_residual
        t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal
      have hprefix : 4 ≤ L ∧ columnSum d L 0 = 1 ∧
          columnSum d L 1 = 7 ∧ columnSum d L 2 = 15 := by
        rcases hres with hzero | htwo | hnine
        · exact False.elim ((by decide : (0 : Nat) ≠ 2) (hzero.1.symm.trans hQone))
        · obtain ⟨_, hLfour, hUzero, hUone, hUtwo, _⟩ := htwo
          exact ⟨hLfour, hUzero, hUone, hUtwo⟩
        · exact False.elim ((by decide : (9 : Nat) ≠ 2) (hnine.symm.trans hQone))
      obtain ⟨_hLfour, hUzero, hUone, hUtwo⟩ := hprefix
      have hU : Admissible L (columnSum d L) :=
        NormalizationBridge.canonical_admissible (orbit 196 t) d L hcan
      have hLeleven : 11 ≤ L := by
        rcases ten_width_cases L hLten with hLeq | hLeq
        · have hIndex : L - 1 - 0 = 9 := by rw [hLeq]
          have hs := hU.2.2.2.1 0
            (Nat.lt_of_lt_of_le (by decide : 0 < 10) hLten)
          rw [hIndex, hUzero, hUnine] at hs
          exact False.elim ((by decide : (1 : Nat) ≠ 17) hs)
        · exact hLeq
      have hSeed : readTen (columnSum d L) = seedTen 4 9 17 := by
        apply ten_ext <;> simp only [readTen, seedTen,
          hUzero, hUone, hUtwo, hUthree, hUfour, hUfive,
          hUsix, hUseven, hUeight, hUnine]
      have hAdjacent8 := actual_growing_adjacent t d L hcan hcU hcT hcR hg h0 h1 h2 hpal
        8 (Nat.lt_trans (Nat.lt_of_lt_of_le (by decide : 9 < 11) hLeleven)
          (Nat.lt_succ_self L))
      have hAdjacent9 := actual_growing_adjacent t d L hcan hcU hcT hcR hg h0 h1 h2 hpal
        9 (Nat.lt_trans (Nat.lt_of_lt_of_le (by decide : 10 < 11) hLeleven)
          (Nat.lt_succ_self L))
      exact physical_eleventh (columnSum d L) L hU hLeleven hcU hcT hcR hg
        hSeed hU10 hCut hQlo hQhi hAdjacent8 hAdjacent9
    · have hcontr : (8 : Nat) = 9 := hUfive.symm.trans hNine.1
      exact False.elim ((by decide : (8 : Nat) ≠ 9) hcontr)

#print axioms actual196_0001000_ten_eight_seventeen_eleventh_support

end P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenEleventhSupport
