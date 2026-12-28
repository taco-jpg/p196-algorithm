import P196.Actual196NongrowthAdjacency.OneNineResidual

/-!
The same-history next-column contradiction after the arbitrary-third residual.
The two predecessor inequalities are explicit interfaces. No occurrence in the
196 orbit or future palindrome is inferred from these local hypotheses.
Source-only until strict compilation, SAME-object replay, and imported audit.
-/
namespace P196.Actual196NongrowthAdjacency.OneNineNextColumn
open DecimalDigits FoldedDecimal Lychrel196
open P196.Agent9.InverseFibers
open NongrowthPrefix (thirdColumns)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/- Reuse the accepted a7 private adapter verbatim. General non-nine and
next-state uniqueness retain their original mathematical credit. -/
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

/- The residual's public coefficient theorem does not expose these states.
Reconstruct them from the SAME nine Local witnesses, with known U2=4.
The two neutral cells at column2 remain coupled through their shared symbol. -/
private theorem residual_interfaces
    {r0 r1 r2 t0 t1 t2 u0 u1 : Symbol}
    {p1 p2 p3 v1 v2 v3 w1 w2 w3 : State}
    (hr0 : Local 10 0 p1 r0.val)
    (hr1 : Local 8 p1 p2 r1.val) (hr2 : Local 18 p2 p3 r2.val)
    (ht0 : Local r0 0 v1 t0.val)
    (ht1 : Local r1 v1 v2 t1.val) (ht2 : Local r2 v2 v3 t2.val)
    (hu0 : Local t0 0 w1 u0.val)
    (hu1 : Local t1 w1 w2 u1.val) (hu2 : Local t2 w2 w3 4) :
    p3 = 0 ∧ v3 = 2 ∧ w3 = 1 := by
  obtain ⟨hr0', hp1⟩ := local_force (y := 5) (r := 0) (by decide) hr0 (by decide)
  subst r0
  subst p1
  obtain ⟨ht0', hv1⟩ := local_force (y := 2) (r := 1) (by decide) ht0 (by decide)
  subst t0
  subst v1
  obtain ⟨hu0', hw1⟩ := local_force (y := 1) (r := 0) (by decide) hu0 (by decide)
  subst u0
  subst w1
  obtain ⟨hr1', hp2⟩ := local_force (y := 4) (r := 0) (by decide) hr1 (by decide)
  subst r1
  subst p2
  obtain ⟨ht1', hv2⟩ := local_force (y := 12) (r := 2) (by decide) ht1 (by decide)
  subst t1
  subst v2
  obtain ⟨hu1', hw2⟩ := local_force (y := 6) (r := 0) (by decide) hu1 (by decide)
  subst u1
  subst w2
  obtain ⟨hr2', hp3⟩ := local_force (y := 9) (r := 0) (by decide) hr2 (by decide)
  subst r2
  subst p3
  have hv := high_bound v3
  have hw := high_bound w3
  have heT := ht2.2.2.2
  have heU := hu2.2.2.2
  change (t2.val + 1) % 10 + (t2.val + high v3) % 10 = 9 at heT
  change 4 + (4 + high w3) % 10 = t2.val at heU
  have ht9 : t2 = 9 := Fin.ext (by omega)
  subst t2
  exact ⟨rfl, local_next_unique 9 2 v3 2 9 ht2 (by decide),
    local_next_unique 9 0 w3 1 4 hu2 (by decide)⟩

/-- At the next actual cut, zero is impossible; nine fixes the same U3=10
and the two subsequent states needed for the fifth-column contradiction. -/
theorem residual_fourth_column {b r t u : Symbol} {p v w : State}
    (hb : b.val = 0 ∨ b.val = 9)
    (hr : Local b 0 p r.val) (ht : Local r 2 v t.val)
    (hu : Local t 1 w u.val) :
    b.val = 9 ∧ r.val = 4 ∧ t.val = 1 ∧ u.val = 10 ∧ v = 1 ∧ w = 3 := by
  rcases hb with hb | hb
  · have hb' : b = 0 := Fin.ext hb
    subst b
    obtain ⟨hr', hp⟩ := local_force (y := 0) (r := 0) (by decide) hr (by decide)
    subst r
    have hv := high_bound v
    have hc := ht.2.2.1
    have he := ht.2.2.2
    change (t.val + high v) / 10 = 0 at hc
    change (t.val + 1) % 10 + (t.val + high v) % 10 = 0 at he
    exact False.elim (by omega)
  · have hb' : b = 9 := Fin.ext hb
    subst b
    have hp := high_bound p
    have hc := hr.2.2.1
    have he := hr.2.2.2
    change (r.val + high p) / 10 = 0 at hc
    change r.val % 10 + (r.val + high p) % 10 = 9 at he
    have hr4 : r = 4 := Fin.ext (by omega)
    subst r
    obtain ⟨ht', hv⟩ := local_force (y := 1) (r := 1) (by decide) ht (by decide)
    subst t
    obtain ⟨hu', hw⟩ := local_force (y := 10) (r := 3) (by decide) hu (by decide)
    subst u
    exact ⟨rfl, rfl, rfl, rfl, hv, hw⟩

/-- The original two high guards conflict when U4<=10. -/
theorem residual_fifth_column_impossible {r t u : Symbol} {v w : State}
    (ht : Local r 1 v t.val) (hu : Local t 3 w u.val)
    (hb : u.val ≤ 10) : False := by
  have hv := high_bound v
  have hw := high_bound w
  have hcT := ht.2.2.1
  have hcU := hu.2.2.1
  have heU := hu.2.2.2
  change (t.val + high v) / 10 = 1 at hcT
  change (u.val + high w) / 10 = 1 at hcU
  change (u.val + 1) % 10 + (u.val + high w) % 10 = t.val at heU
  omega

private theorem state_at_zero (u : Nat → Nat) (L : Nat)
    (hb : ∀ i, i < L → u i ≤ 18) (hc : carry u L = 0) :
    carryState u L hb 0 (Nat.zero_le L) = 0 := by
  apply Fin.ext
  change 2 * carry u 0 + carry u (L - 0) = 0
  simp only [carry, Nat.mul_zero, Nat.zero_add, Nat.sub_zero, hc]

/-- Full-width same-history obstruction. The two actual-predecessor bounds
remain explicit; no earlier source or palindrome is silently assumed. -/
theorem three_nongrowth_residual_next_impossible (u : Nat → Nat) (L : Nat)
    (hu : Admissible L u) (hL : 3 ≤ L)
    (hc0 : carry u L = 0)
    (hc1 : carry (nextColumns u L) L = 0)
    (hc2 : carry (nextColumns (nextColumns u L) L) L = 0)
    (hq0 : thirdColumns u L 0 = 10)
    (hq1 : thirdColumns u L 1 = 8 ∨ thirdColumns u L 1 = 17)
    (hq3 : thirdColumns u L 3 = 0 ∨ thirdColumns u L 3 = 9)
    (hprev : u 0 = 1 → u 1 ≤ u 2 + 2)
    (hnext : 5 ≤ L → u 0 = 1 → u 1 = 6 → u 2 = 4 → u 3 = 10 → u 4 ≤ 10) :
    False := by
  have hp := OneNineResidual.three_nongrowth_prefix_residual u L hu hL
    hc0 hc1 hc2 hq0 hq1 hprev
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
  have hq0' : nextColumns r L 0 = 10 := hq0
  have hq1' : nextColumns r L 1 = 8 := hp.2.1
  have hq2' : nextColumns r L 2 = 18 := hp.2.2.1
  have hu2' : u 2 = 4 := hp.2.2.2.2
  have hwidth : 5 ≤ L := by
    have hs := hq.2.2.2.1 0 (by omega)
    have h0 : q 0 = 10 := hq0
    have h2 : q 2 = 18 := hp.2.2.1
    have h3 : q 3 = 0 ∨ q 3 = 9 := hq3
    by_cases he3 : L = 3
    · have hi : L - 1 - 0 = 2 := by omega
      rw [hi] at hs
      omega
    · by_cases he4 : L = 4
      · have hi : L - 1 - 0 = 3 := by omega
        rw [hi] at hs
        rcases h3 with h3 | h3 <;> omega
      · omega
  let sym (a : Nat → Nat) (ha : Admissible L a) (i : Nat) (hi : i < L) :
      Symbol := ⟨a i, by have hb := ha.2.2.1 i hi; omega⟩
  have hu0 := actual_column_local u L hu.2.2.1 hu.2.2.2.1 hc0 0 (by omega)
  have hu1 := actual_column_local u L hu.2.2.1 hu.2.2.2.1 hc0 1 (by omega)
  have hu2 := actual_column_local u L hu.2.2.1 hu.2.2.2.1 hc0 2 (by omega)
  have hu3 := actual_column_local u L hu.2.2.1 hu.2.2.2.1 hc0 3 (by omega)
  have hu4 := actual_column_local u L hu.2.2.1 hu.2.2.2.1 hc0 4 (by omega)
  have ht0 := actual_column_local t L ht.2.2.1 ht.2.2.2.1 ct 0 (by omega)
  have ht1 := actual_column_local t L ht.2.2.1 ht.2.2.2.1 ct 1 (by omega)
  have ht2 := actual_column_local t L ht.2.2.1 ht.2.2.2.1 ct 2 (by omega)
  have ht3 := actual_column_local t L ht.2.2.1 ht.2.2.2.1 ct 3 (by omega)
  have ht4 := actual_column_local t L ht.2.2.1 ht.2.2.2.1 ct 4 (by omega)
  have hr0 := actual_column_local r L hr.2.2.1 hr.2.2.2.1 cr 0 (by omega)
  have hr1 := actual_column_local r L hr.2.2.1 hr.2.2.2.1 cr 1 (by omega)
  have hr2 := actual_column_local r L hr.2.2.1 hr.2.2.2.1 cr 2 (by omega)
  have hr3 := actual_column_local r L hr.2.2.1 hr.2.2.2.1 cr 3 (by omega)
  simp only [state_at_zero u L hu.2.2.1 hc0] at hu0
  simp only [state_at_zero t L ht.2.2.1 ct] at ht0
  simp only [state_at_zero r L hr.2.2.1 cr, hq0'] at hr0
  simp only [hq1'] at hr1
  simp only [hq2'] at hr2
  rw [hu2'] at hu2
  have hcuts := residual_interfaces
    (r0 := sym r hr 0 (by omega)) (r1 := sym r hr 1 (by omega))
    (r2 := sym r hr 2 (by omega))
    (t0 := sym t ht 0 (by omega)) (t1 := sym t ht 1 (by omega))
    (t2 := sym t ht 2 (by omega))
    (u0 := sym u hu 0 (by omega)) (u1 := sym u hu 1 (by omega))
    hr0 hr1 hr2 ht0 ht1 ht2 hu0 hu1 hu2
  simp only [hcuts.1] at hr3
  simp only [hcuts.2.1] at ht3
  simp only [hcuts.2.2] at hu3
  have hfour := residual_fourth_column
    (b := sym q hq 3 (by omega)) (r := sym r hr 3 (by omega))
    (t := sym t ht 3 (by omega)) (u := sym u hu 3 (by omega))
    hq3 hr3 ht3 hu3
  have hu3' : u 3 = 10 := hfour.2.2.2.1
  have htv4 : carryState t L ht.2.2.1 4 (by omega) = 1 := hfour.2.2.2.2.1
  have huw4 : carryState u L hu.2.2.1 4 (by omega) = 3 := hfour.2.2.2.2.2
  simp only [htv4] at ht4
  simp only [huw4] at hu4
  have hb : u 4 ≤ 10 := hnext hwidth hp.1 hp.2.2.2.1 hu2' hu3'
  exact residual_fifth_column_impossible
    (r := sym r hr 4 (by omega)) (t := sym t ht 4 (by omega))
    (u := sym u hu 4 (by omega)) ht4 hu4 hb

/-- Canonical binding, retaining both actual-predecessor interfaces. -/
theorem canonical_three_nongrowth_residual_next_impossible
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L) (hL : 3 ≤ L)
    (hc0 : carry (columnSum d L) L = 0)
    (hc1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hc2 : carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0)
    (hq0 : thirdColumns (columnSum d L) L 0 = 10)
    (hq1 : thirdColumns (columnSum d L) L 1 = 8 ∨
      thirdColumns (columnSum d L) L 1 = 17)
    (hq3 : thirdColumns (columnSum d L) L 3 = 0 ∨
      thirdColumns (columnSum d L) L 3 = 9)
    (hprev : columnSum d L 0 = 1 → columnSum d L 1 ≤ columnSum d L 2 + 2)
    (hnext : 5 ≤ L → columnSum d L 0 = 1 → columnSum d L 1 = 6 →
      columnSum d L 2 = 4 → columnSum d L 3 = 10 → columnSum d L 4 ≤ 10) :
    False := by
  exact three_nongrowth_residual_next_impossible (columnSum d L) L
    (NormalizationBridge.canonical_admissible n d L hcan) hL
    hc0 hc1 hc2 hq0 hq1 hq3 hprev hnext

#print axioms residual_fourth_column
#print axioms residual_fifth_column_impossible
#print axioms three_nongrowth_residual_next_impossible
#print axioms canonical_three_nongrowth_residual_next_impossible
end P196.Actual196NongrowthAdjacency.OneNineNextColumn

