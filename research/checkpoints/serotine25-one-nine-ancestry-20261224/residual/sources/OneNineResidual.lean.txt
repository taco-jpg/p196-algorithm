import P196.Actual196NongrowthAdjacency.NongrowthPrefix

/-!
Root10's stronger arbitrary-third-label residual, formalized by researcher25.
Across three SAME nongrowth rows, target outer10 and next8/17 plus the
actual-predecessor bound on the earliest row force target prefix10,8,18.
No bound or prescribed value for the third target label is assumed.
The predecessor bound is explicit; its numeric realization is a separate API.
Pending native compilation, SAME-object replay, and imported endpoint audit.
-/
namespace P196.Actual196NongrowthAdjacency.OneNineResidual
open DecimalDigits FoldedDecimal Lychrel196
open P196.Agent9.InverseFibers
open NongrowthPrefix (thirdColumns)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/- Reuse researcher18's existing private scalar adapter verbatim. The old
nonnine uniqueness and next-state uniqueness retain their original credit. -/
private theorem local_force {s x y : Symbol} {p q r : State}
    (hn : s.val ≠ 9) (hx : Local s p q x.val) (hy : Local s p r y.val) :
    x = y ∧ q = r := by
  have hl := low_bound p
  have hq := high_bound q
  have hr := high_bound r
  have hu := N152CarrySeparation.NeutralRunInverse.nonnine_cell_unique
    x.val y.val (low p) (high q) (high r) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (hx.2.2.1.trans hy.2.2.1.symm) (hx.2.2.2.trans hy.2.2.2.symm)
    (by rw [hx.2.2.2]; exact hn)
  have hy' : Local s p r x.val := by rw [hu.1]; exact hy
  exact ⟨Fin.ext hu.1, local_next_unique s p q r x.val hx hy'⟩

/-- The two actual high-carry guards at the third column force this bound. -/
private theorem third_small {r t u : Symbol} {v w : State}
    (ht : Local r 2 v t.val) (hu : Local t 0 w u.val) : u.val ≤ 4 := by
  have hv := high_bound v
  have hw := high_bound w
  have hcT := ht.2.2.1
  have hcU := hu.2.2.1
  have heU := hu.2.2.2
  change (t.val + high v) / 10 = 0 at hcT
  change (u.val + high w) / 10 = 0 at hcU
  change u.val % 10 + (u.val + high w) % 10 = t.val at heU
  omega

/-- Equality in the predecessor bound leaves the same third column9,9,4. -/
private theorem third_residual {b r t u : Symbol} {p v w : State}
    (hr : Local b 0 p r.val) (ht : Local r 2 v t.val)
    (hu : Local t 0 w u.val) (hprev : 6 ≤ u.val + 2) :
    b.val = 18 ∧ r.val = 9 ∧ t.val = 9 ∧ u.val = 4 := by
  have hsmall := third_small ht hu
  have hp := high_bound p
  have hv := high_bound v
  have hw := high_bound w
  have hcR := hr.2.2.1
  have hcT := ht.2.2.1
  have hcU := hu.2.2.1
  have heR := hr.2.2.2
  have heT := ht.2.2.2
  have heU := hu.2.2.2
  change (r.val + high p) / 10 = 0 at hcR
  change (t.val + high v) / 10 = 0 at hcT
  change (u.val + high w) / 10 = 0 at hcU
  change r.val % 10 + (r.val + high p) % 10 = b.val at heR
  change (t.val + 1) % 10 + (t.val + high v) % 10 = r.val at heT
  change u.val % 10 + (u.val + high w) % 10 = t.val at heU
  have hu4 : u.val = 4 := by omega
  have hrsmall : r.val ≤ 9 := by
    have hrem := Nat.mod_lt (r.val + high p) (by decide : 0 < 10)
    have hdiv := Nat.mod_add_div (r.val + high p) 10
    omega
  have htrange : t.val = 8 ∨ t.val = 9 := by omega
  have ht9 : t.val = 9 := by
    rcases htrange with ht8 | ht9
    · have ht1 : t.val + 1 < 10 := by omega
      have htv : t.val + high v < 10 := by omega
      rw [Nat.mod_eq_of_lt ht1, Nat.mod_eq_of_lt htv] at heT
      omega
    · exact ht9
  have hr9 : r.val = 9 := by omega
  have hb18 : b.val = 18 := by omega
  exact ⟨hb18, hr9, ht9, hu4⟩

/-- The third target symbol is arbitrary. All original interfaces are shared.
The inequality is needed only after the SAME earliest outer symbol is one. -/
theorem triple_prefix_residual
    {a b r0 r1 r2 t0 t1 t2 u0 u1 u2 : Symbol}
    {p1 p2 p3 v1 v2 v3 w1 w2 w3 : State}
    (ha : a.val = 8 ∨ a.val = 17)
    (hprev : u0.val = 1 → u1.val ≤ u2.val + 2)
    (hr0 : Local 10 0 p1 r0.val)
    (hr1 : Local a p1 p2 r1.val) (hr2 : Local b p2 p3 r2.val)
    (ht0 : Local r0 0 v1 t0.val)
    (ht1 : Local r1 v1 v2 t1.val) (ht2 : Local r2 v2 v3 t2.val)
    (hu0 : Local t0 0 w1 u0.val)
    (hu1 : Local t1 w1 w2 u1.val) (hu2 : Local t2 w2 w3 u2.val) :
    u0.val = 1 ∧ a.val = 8 ∧ b.val = 18 ∧ u1.val = 6 ∧ u2.val = 4 := by
  obtain ⟨hr0', hp1⟩ := local_force (y := 5) (r := 0) (by decide) hr0 (by decide)
  subst r0
  subst p1
  obtain ⟨ht0', hv1⟩ := local_force (y := 2) (r := 1) (by decide) ht0 (by decide)
  subst t0
  subst v1
  obtain ⟨hu0', hw1⟩ := local_force (y := 1) (r := 0) (by decide) hu0 (by decide)
  subst u0
  subst w1
  refine ⟨rfl, ?_⟩
  rcases ha with ha | ha
  · have ha' : a = 8 := Fin.ext ha
    subst a
    obtain ⟨hr1', hp2⟩ := local_force (y := 4) (r := 0) (by decide) hr1 (by decide)
    subst r1
    subst p2
    obtain ⟨ht1', hv2⟩ := local_force (y := 12) (r := 2) (by decide) ht1 (by decide)
    subst t1
    subst v2
    obtain ⟨hu1', hw2⟩ := local_force (y := 6) (r := 0) (by decide) hu1 (by decide)
    subst u1
    subst w2
    have hbound : 6 ≤ u2.val + 2 := hprev rfl
    obtain ⟨hb18, _, _, hu4⟩ := third_residual hr2 ht2 hu2 hbound
    exact ⟨rfl, hb18, rfl, hu4⟩
  · have ha' : a = 17 := Fin.ext ha
    subst a
    obtain ⟨hr1', hp2⟩ := local_force (y := 8) (r := 1) (by decide) hr1 (by decide)
    subst r1
    subst p2
    obtain ⟨ht1', hv2⟩ := local_force (y := 14) (r := 2) (by decide) ht1 (by decide)
    subst t1
    subst v2
    obtain ⟨hu1', hw2⟩ := local_force (y := 7) (r := 0) (by decide) hu1 (by decide)
    subst u1
    subst w2
    have hbound : 7 ≤ u2.val + 2 := hprev rfl
    have hsmall := third_small ht2 hu2
    exact False.elim (by omega)

private theorem state_at_zero (u : Nat → Nat) (L : Nat)
    (hb : ∀ i, i < L → u i ≤ 18) (hc : carry u L = 0) :
    carryState u L hb 0 (Nat.zero_le L) = 0 := by
  apply Fin.ext
  change 2 * carry u 0 + carry u (L - 0) = 0
  simp only [carry, Nat.mul_zero, Nat.zero_add, Nat.sub_zero, hc]

/- Reuse the accepted nine actual-column witnesses from NongrowthPrefix;
only the third-target condition is removed and hprev/result are changed. -/
theorem three_nongrowth_prefix_residual (u : Nat → Nat) (L : Nat)
    (hu : Admissible L u) (hL : 3 ≤ L)
    (hc0 : carry u L = 0)
    (hc1 : carry (nextColumns u L) L = 0)
    (hc2 : carry (nextColumns (nextColumns u L) L) L = 0)
    (hq0 : thirdColumns u L 0 = 10)
    (hq1 : thirdColumns u L 1 = 8 ∨ thirdColumns u L 1 = 17)
    (hprev : u 0 = 1 → u 1 ≤ u 2 + 2) :
    u 0 = 1 ∧ thirdColumns u L 1 = 8 ∧ thirdColumns u L 2 = 18 ∧
      u 1 = 6 ∧ u 2 = 4 := by
  let t := nextColumns u L
  let r := nextColumns t L
  let q := nextColumns r L
  have ct : carry t L = 0 := hc1
  have cr : carry r L = 0 := hc2
  have ht : Admissible L t := by
    simpa only [nextWidth, hc0, if_true] using
      NormalizationBridge.admissible_next u L hu
  have hr : Admissible L r := by
    simpa only [nextWidth, ct, if_true] using
      NormalizationBridge.admissible_next t L ht
  have hq : Admissible L q := by
    simpa only [nextWidth, cr, if_true] using
      NormalizationBridge.admissible_next r L hr
  let sym (w : Nat → Nat) (hw : Admissible L w) (i : Nat) (hi : i < L) :
      Symbol := ⟨w i, by have hb := hw.2.2.1 i hi; omega⟩
  have hu0 := actual_column_local u L hu.2.2.1 hu.2.2.2.1 hc0 0 (by omega)
  have hu1 := actual_column_local u L hu.2.2.1 hu.2.2.2.1 hc0 1 (by omega)
  have hu2 := actual_column_local u L hu.2.2.1 hu.2.2.2.1 hc0 2 (by omega)
  have ht0 := actual_column_local t L ht.2.2.1 ht.2.2.2.1 ct 0 (by omega)
  have ht1 := actual_column_local t L ht.2.2.1 ht.2.2.2.1 ct 1 (by omega)
  have ht2 := actual_column_local t L ht.2.2.1 ht.2.2.2.1 ct 2 (by omega)
  have hr0 := actual_column_local r L hr.2.2.1 hr.2.2.2.1 cr 0 (by omega)
  have hr1 := actual_column_local r L hr.2.2.1 hr.2.2.2.1 cr 1 (by omega)
  have hr2 := actual_column_local r L hr.2.2.1 hr.2.2.2.1 cr 2 (by omega)
  have hq0' : nextColumns r L 0 = 10 := hq0
  simp only [state_at_zero u L hu.2.2.1 hc0] at hu0
  simp only [state_at_zero t L ht.2.2.1 ct] at ht0
  simp only [state_at_zero r L hr.2.2.1 cr, hq0'] at hr0
  exact triple_prefix_residual
    (a := sym q hq 1 (by omega)) (b := sym q hq 2 (by omega))
    (r0 := sym r hr 0 (by omega)) (r1 := sym r hr 1 (by omega))
    (r2 := sym r hr 2 (by omega))
    (t0 := sym t ht 0 (by omega)) (t1 := sym t ht 1 (by omega))
    (t2 := sym t ht 2 (by omega))
    (u0 := sym u hu 0 (by omega)) (u1 := sym u hu 1 (by omega))
    (u2 := sym u hu 2 (by omega))
    hq1 hprev hr0 hr1 hr2 ht0 ht1 ht2 hu0 hu1 hu2

/-- Canonical binding with the predecessor inequality kept explicit.
The existing generic numeric predecessor API supplies hprev when applicable. -/
theorem canonical_three_nongrowth_prefix_residual
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L) (hL : 3 ≤ L)
    (hc0 : carry (columnSum d L) L = 0)
    (hc1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hc2 : carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0)
    (hq0 : thirdColumns (columnSum d L) L 0 = 10)
    (hq1 : thirdColumns (columnSum d L) L 1 = 8 ∨
      thirdColumns (columnSum d L) L 1 = 17)
    (hprev : columnSum d L 0 = 1 → columnSum d L 1 ≤ columnSum d L 2 + 2) :
    columnSum d L 0 = 1 ∧ thirdColumns (columnSum d L) L 1 = 8 ∧
      thirdColumns (columnSum d L) L 2 = 18 ∧
      columnSum d L 1 = 6 ∧ columnSum d L 2 = 4 := by
  exact three_nongrowth_prefix_residual (columnSum d L) L
    (NormalizationBridge.canonical_admissible n d L hcan) hL hc0 hc1 hc2
    hq0 hq1 hprev

#print axioms triple_prefix_residual
#print axioms three_nongrowth_prefix_residual
#print axioms canonical_three_nongrowth_prefix_residual
end P196.Actual196NongrowthAdjacency.OneNineResidual
