import P196.Actual196NongrowthAdjacency.NongrowthPrefix

/-! Source-only two-row strengthening. Reuses the existing scalar uniqueness;
the frozen five-endpoint parent does not export its private scalar adapter. -/
namespace P196.Actual196NongrowthAdjacency.TwoNongrowthPrefix
open DecimalDigits FoldedDecimal Lychrel196
open P196.Agent9.InverseFibers
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def Prefix (t : Nat → Nat) : Prop :=
  t 0 = 2 ∧ ((t 1 = 12 ∧ t 2 = 2) ∨
    (t 1 = 14 ∧ t 2 = 4) ∨ (t 1 = 14 ∧ t 2 = 7))

def secondColumns (t : Nat → Nat) (L : Nat) : Nat → Nat :=
  nextColumns (nextColumns t L) L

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

theorem double_prefix {a b r0 r1 r2 t0 t1 t2 : Symbol}
    {p1 p2 p3 v1 v2 v3 : State}
    (ha : a.val = 8 ∨ a.val = 17) (hb : b.val = 1 ∨ b.val = 10)
    (hr0 : Local 10 0 p1 r0.val)
    (hr1 : Local a p1 p2 r1.val) (hr2 : Local b p2 p3 r2.val)
    (ht0 : Local r0 0 v1 t0.val)
    (ht1 : Local r1 v1 v2 t1.val) (ht2 : Local r2 v2 v3 t2.val) :
    t0.val = 2 ∧ ((t1.val = 12 ∧ t2.val = 2) ∨
      (t1.val = 14 ∧ t2.val = 4) ∨ (t1.val = 14 ∧ t2.val = 7)) := by
  obtain ⟨hr0', hp1⟩ := local_force (y := 5) (r := 0) (by decide) hr0 (by decide)
  subst r0
  subst p1
  obtain ⟨ht0', hv1⟩ := local_force (y := 2) (r := 1) (by decide) ht0 (by decide)
  subst t0
  subst v1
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
    rcases hb with hb | hb
    · have hb' : b = 1 := Fin.ext hb
      subst b
      obtain ⟨hr2', hp3⟩ := local_force (y := 0) (r := 1) (by decide) hr2 (by decide)
      subst r2
      have hf : ∀ (p : State) (x : Symbol), ¬ Local 0 2 p x.val := by decide
      exact False.elim (hf v3 t2 ht2)
    · have hb' : b = 10 := Fin.ext hb
      subst b
      obtain ⟨hr2', hp3⟩ := local_force (y := 5) (r := 0) (by decide) hr2 (by decide)
      subst r2
      obtain ⟨ht2', hv3⟩ := local_force (y := 2) (r := 0) (by decide) ht2 (by decide)
      subst t2
      exact Or.inl ⟨rfl, rfl⟩
  · have ha' : a = 17 := Fin.ext ha
    subst a
    obtain ⟨hr1', hp2⟩ := local_force (y := 8) (r := 1) (by decide) hr1 (by decide)
    subst r1
    subst p2
    obtain ⟨ht1', hv2⟩ := local_force (y := 14) (r := 2) (by decide) ht1 (by decide)
    subst t1
    subst v2
    rcases hb with hb | hb
    · have hb' : b = 1 := Fin.ext hb
      subst b
      obtain ⟨hr2', hp3⟩ := local_force (y := 10) (r := 3) (by decide) hr2 (by decide)
      subst r2
      obtain ⟨ht2', hv3⟩ := local_force (y := 4) (r := 1) (by decide) ht2 (by decide)
      subst t2
      exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · have hb' : b = 10 := Fin.ext hb
      subst b
      obtain ⟨hr2', hp3⟩ := local_force (y := 15) (r := 2) (by decide) hr2 (by decide)
      subst r2
      obtain ⟨ht2', hv3⟩ := local_force (y := 7) (r := 0) (by decide) ht2 (by decide)
      subst t2
      exact Or.inr (Or.inr ⟨rfl, rfl⟩)

theorem prefix_bounds (t : Nat → Nat) (h : Prefix t) :
    t 0 = 2 ∧ (t 1 = 12 ∨ t 1 = 14) ∧ t 2 ≤ 7 := by
  rcases h with ⟨h0, h | h | h⟩ <;> omega

private theorem state_at_zero (u : Nat → Nat) (L : Nat)
    (hb : ∀ i, i < L → u i ≤ 18) (hc : carry u L = 0) :
    carryState u L hb 0 (Nat.zero_le L) = 0 := by
  apply Fin.ext
  change 2 * carry u 0 + carry u (L - 0) = 0
  simp only [carry, Nat.mul_zero, Nat.zero_add, Nat.sub_zero, hc]

theorem two_nongrowth_prefix (t : Nat → Nat) (L : Nat)
    (ht : Admissible L t) (hL : 3 ≤ L)
    (hc0 : carry t L = 0) (hc1 : carry (nextColumns t L) L = 0)
    (hq0 : secondColumns t L 0 = 10)
    (hq1 : secondColumns t L 1 = 8 ∨ secondColumns t L 1 = 17)
    (hq2 : secondColumns t L 2 = 1 ∨ secondColumns t L 2 = 10) :
    Prefix t := by
  let r := nextColumns t L
  let q := nextColumns r L
  have cr : carry r L = 0 := hc1
  have hr : Admissible L r := by
    simpa only [nextWidth, hc0, if_true] using
      NormalizationBridge.admissible_next t L ht
  have hq : Admissible L q := by
    simpa only [nextWidth, cr, if_true] using
      NormalizationBridge.admissible_next r L hr
  let sym (w : Nat → Nat) (hw : Admissible L w) (i : Nat) (hi : i < L) :
      Symbol := ⟨w i, by have hb := hw.2.2.1 i hi; omega⟩
  have ht0 := actual_column_local t L ht.2.2.1 ht.2.2.2.1 hc0 0 (by omega)
  have ht1 := actual_column_local t L ht.2.2.1 ht.2.2.2.1 hc0 1 (by omega)
  have ht2 := actual_column_local t L ht.2.2.1 ht.2.2.2.1 hc0 2 (by omega)
  have hr0 := actual_column_local r L hr.2.2.1 hr.2.2.2.1 cr 0 (by omega)
  have hr1 := actual_column_local r L hr.2.2.1 hr.2.2.2.1 cr 1 (by omega)
  have hr2 := actual_column_local r L hr.2.2.1 hr.2.2.2.1 cr 2 (by omega)
  have hq0' : nextColumns r L 0 = 10 := hq0
  simp only [state_at_zero t L ht.2.2.1 hc0] at ht0
  simp only [state_at_zero r L hr.2.2.1 cr, hq0'] at hr0
  exact double_prefix
    (a := sym q hq 1 (by omega)) (b := sym q hq 2 (by omega))
    (r0 := sym r hr 0 (by omega)) (r1 := sym r hr 1 (by omega))
    (r2 := sym r hr 2 (by omega))
    (t0 := sym t ht 0 (by omega)) (t1 := sym t ht 1 (by omega))
    (t2 := sym t ht 2 (by omega)) hq1 hq2 hr0 hr1 hr2 ht0 ht1 ht2

#print axioms double_prefix
#print axioms prefix_bounds
#print axioms two_nongrowth_prefix
end P196.Actual196NongrowthAdjacency.TwoNongrowthPrefix
