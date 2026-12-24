import P196.Actual196NongrowthAdjacency.NongrowthPrefix
import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-!
Two nongrowth rows with only the first two final coefficients prescribed.
No third-label condition or nine-core geometry is assumed. The forced
initial head excludes a growing positive predecessor by an existing bound.
Source-only continuation; native acceptance is a separate requirement.
-/
namespace P196.Actual196NongrowthAdjacency.TwoNongrowthHead
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open P196.Agent9.InverseFibers
open DecimalPrefixObstruction
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def Head (t : Nat → Nat) : Prop := t 0 = 2 ∧ (t 1 = 12 ∨ t 1 = 14)

/- Reuse the accepted a7be9212 private adapter verbatim because the
existing module does not export that helper. Original uniqueness credit
remains with nonnine_cell_unique and local_next_unique. -/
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

/-- The arbitrary third coefficient is not part of this statement. -/
theorem double_head {a r0 r1 t0 t1 : Symbol} {p1 p2 v1 v2 : State}
    (ha : a.val = 8 ∨ a.val = 17)
    (hr0 : Local 10 0 p1 r0.val) (hr1 : Local a p1 p2 r1.val)
    (ht0 : Local r0 0 v1 t0.val) (ht1 : Local r1 v1 v2 t1.val) :
    t0.val = 2 ∧ (t1.val = 12 ∨ t1.val = 14) := by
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
    obtain ⟨ht1', hv2⟩ := local_force (y := 12) (r := 2) (by decide) ht1 (by decide)
    subst t1
    exact Or.inl rfl
  · have ha' : a = 17 := Fin.ext ha
    subst a
    obtain ⟨hr1', hp2⟩ := local_force (y := 8) (r := 1) (by decide) hr1 (by decide)
    subst r1
    obtain ⟨ht1', hv2⟩ := local_force (y := 14) (r := 2) (by decide) ht1 (by decide)
    subst t1
    exact Or.inr rfl

private theorem state_at_zero (u : Nat → Nat) (L : Nat)
    (hb : ∀ i, i < L → u i ≤ 18) (hc : carry u L = 0) :
    carryState u L hb 0 (Nat.zero_le L) = 0 := by
  apply Fin.ext
  change 2 * carry u 0 + carry u (L - 0) = 0
  simp only [carry, Nat.mul_zero, Nat.zero_add, Nat.sub_zero, hc]

/-- Four witnesses are the SAME complete rows at their actual cuts0,1,2. -/
theorem two_nongrowth_head (t : Nat → Nat) (L : Nat)
    (ht : Admissible L t) (hL : 2 ≤ L)
    (hc0 : carry t L = 0) (hc1 : carry (nextColumns t L) L = 0)
    (hq0 : nextColumns (nextColumns t L) L 0 = 10)
    (hq1 : nextColumns (nextColumns t L) L 1 = 8 ∨
      nextColumns (nextColumns t L) L 1 = 17) : Head t := by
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
  have hr0 := actual_column_local r L hr.2.2.1 hr.2.2.2.1 cr 0 (by omega)
  have hr1 := actual_column_local r L hr.2.2.1 hr.2.2.2.1 cr 1 (by omega)
  have hq0' : nextColumns r L 0 = 10 := hq0
  simp only [state_at_zero t L ht.2.2.1 hc0] at ht0
  simp only [state_at_zero r L hr.2.2.1 cr, hq0'] at hr0
  exact double_head
    (a := sym q hq 1 (by omega))
    (r0 := sym r hr 0 (by omega)) (r1 := sym r hr 1 (by omega))
    (t0 := sym t ht 0 (by omega)) (t1 := sym t ht 1 (by omega))
    hq1 hr0 hr1 ht0 ht1

theorem canonical_two_nongrowth_head (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L) (hL : 2 ≤ L)
    (hc0 : carry (columnSum d L) L = 0)
    (hc1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hq0 : nextColumns (nextColumns (columnSum d L) L) L 0 = 10)
    (hq1 : nextColumns (nextColumns (columnSum d L) L) L 1 = 8 ∨
      nextColumns (nextColumns (columnSum d L) L) L 1 = 17) :
    Head (columnSum d L) := by
  exact two_nongrowth_head (columnSum d L) L
    (NormalizationBridge.canonical_admissible n d L hcan) hL hc0 hc1 hq0 hq1

/-- Every predecessor of this head is nongrowth, independently of column2. -/
theorem head_predecessor_zero (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hN : 3 ≤ nextWidth q L)
    (hp : Head (nextColumns q L)) : carry q L = 0 := by
  have hL : 2 ≤ L := by
    unfold nextWidth at hN
    split at hN <;> omega
  have hb := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  by_cases hc : carry q L = 0
  · exact hc
  · have hg : carry q L = 1 := by omega
    have hs := overflow_outer_two_second_le_eleven q L ha hL hg hp.1
    rcases hp.2 with h | h <;> omega

/-- The first transition keeps its actual width until nongrowth is proved. -/
theorem two_nongrowth_preceding_zero (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hN : 3 ≤ nextWidth q L)
    (hc0 : carry (nextColumns q L) (nextWidth q L) = 0)
    (hc1 : carry (nextColumns (nextColumns q L) (nextWidth q L))
      (nextWidth q L) = 0)
    (hq0 : nextColumns (nextColumns (nextColumns q L) (nextWidth q L))
      (nextWidth q L) 0 = 10)
    (hq1 : nextColumns (nextColumns (nextColumns q L) (nextWidth q L))
        (nextWidth q L) 1 = 8 ∨
      nextColumns (nextColumns (nextColumns q L) (nextWidth q L))
        (nextWidth q L) 1 = 17) : carry q L = 0 := by
  have ht := NormalizationBridge.admissible_next q L ha
  have hp := two_nongrowth_head (nextColumns q L) (nextWidth q L) ht
    (by omega) hc0 hc1 hq0 hq1
  exact head_predecessor_zero q L ha hN hp

/-- Arbitrarily chosen canonical digits agree only on the physical columns.
The predecessor width is not equated to the output width until carry0. -/
theorem canonical_head_predecessor_zero (n : Nat) (d e : Nat → Nat) (W L : Nat)
    (hsource : Canonical n d W) (htarget : Canonical (step n) e L)
    (hL : 3 ≤ L) (hp : Head (columnSum e L)) :
    carry (columnSum d W) W = 0 ∧ W = L := by
  let q := columnSum d W
  have ha : Admissible W q := NormalizationBridge.canonical_admissible n d W hsource
  obtain ⟨f, hf, hrep⟩ := representation_next n d q W hsource (fun _ _ => rfl)
  obtain ⟨hw, hcols⟩ := canonical_columns_agree (step n) f e
    (nextWidth q W) L hf htarget
  have hagree (i : Nat) (hi : i < nextWidth q W) :
      nextColumns q W i = columnSum e L i :=
    (hrep i hi).symm.trans (hcols i hi)
  have hN : 3 ≤ nextWidth q W := by omega
  have hhead : Head (nextColumns q W) := by
    constructor
    · rw [hagree 0 (by omega)]
      exact hp.1
    · rw [hagree 1 (by omega)]
      exact hp.2
  have hc := head_predecessor_zero q W ha hN hhead
  refine ⟨hc, ?_⟩
  have heq : nextWidth q W = W := by simp [nextWidth, hc]
  omega

/-- A literal preceding actual196 step is forced nongrowth. Only the two
specified final coefficients are used, with no condition on the third. -/
theorem actual196_two_nongrowth_preceding_zero
    (t : Nat) (e d : Nat → Nat) (W L : Nat)
    (hprev : Canonical (orbit 196 t) e W)
    (hcan : Canonical (orbit 196 (t+1)) d L) (hL : 3 ≤ L)
    (hc0 : carry (columnSum d L) L = 0)
    (hc1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hq0 : nextColumns (nextColumns (columnSum d L) L) L 0 = 10)
    (hq1 : nextColumns (nextColumns (columnSum d L) L) L 1 = 8 ∨
      nextColumns (nextColumns (columnSum d L) L) L 1 = 17) :
    carry (columnSum e W) W = 0 ∧ W = L := by
  have hp := canonical_two_nongrowth_head (orbit 196 (t+1)) d L hcan
    (by omega) hc0 hc1 hq0 hq1
  apply canonical_head_predecessor_zero (orbit 196 t) e d W L hprev ?_ hL hp
  simpa only [orbit] using hcan

#print axioms double_head
#print axioms two_nongrowth_head
#print axioms canonical_two_nongrowth_head
#print axioms head_predecessor_zero
#print axioms two_nongrowth_preceding_zero
#print axioms canonical_head_predecessor_zero
#print axioms actual196_two_nongrowth_preceding_zero
end P196.Actual196NongrowthAdjacency.TwoNongrowthHead
