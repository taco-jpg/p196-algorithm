import P196.Direct196Nongrowth.ElevenFifthSamePredecessors

/-! A nongrowing physical output beginning [9,8,6] has fourth coefficient at most17.
This excludes the specific fourth18 leaf needed by the fourth14 incoming history.
SAME raw/canonical rows are preserved; no inverse census or orbit query. -/
namespace P196.Direct196Nongrowth.Prefix986FourthUpperBounds
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private def NGCell (out l b x u v : Nat) : Prop :=
  x ≤ 18 ∧ u ≤ 1 ∧ v ≤ 1 ∧
  u = (x+l)/10 ∧ b = (x+v)/10 ∧
  out + 10*(u+b) = 2*x+l+v

private theorem actual_ng_cell (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hz : carry q L = 0) :
    NGCell (nextColumns q L i) (carry q i) (carry q (L-i))
      (q i) (carry q (i+1)) (carry q (L-1-i)) := by
  exact ⟨ha.2.2.1 i hi,
    carry_bounded q L ha.2.2.1 (i+1) (Nat.succ_le_of_lt hi),
    carry_bounded q L ha.2.2.1 (L-1-i)
      (Nat.le_trans (Nat.sub_le (L-1) i) (Nat.sub_le L 1)),
    rfl, (folded_carry_transition q L i hi ha.2.2.2.1).2,
    next_column_no_overflow q L i hi ha.2.2.2.1 hz⟩

private theorem next_agrees
    (n : Nat) (e d : Nat → Nat) (W L : Nat)
    (he : Canonical n e W) (hd : Canonical (step n) d L) :
    nextWidth (columnSum e W) W = L ∧
      ∀ i, i < L → nextColumns (columnSum e W) W i = columnSum d L i := by
  let q := columnSum e W
  obtain ⟨f,hf,hrep⟩ := representation_next n e q W he (fun _ _ => rfl)
  obtain ⟨hw,hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step n) f d (nextWidth q W) L hf hd
  refine ⟨hw,?_⟩
  intro i hi
  exact (hrep i (by omega)).symm.trans (hcols i (by omega))

private theorem ng_9_0_0 (x u v : Nat)
    (h : NGCell 9 0 0 x u v) : x = 4 ∧ u = 0 ∧ v = 1 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

private theorem ng_eight_zero_one (x u v : Nat)
    (h : NGCell 8 0 1 x u v) : x = 14 ∧ u = 1 ∧ v = 0 := by
  obtain ⟨_hx,_hu,_hv,_hl,_hb,_he⟩ := h
  omega

private theorem ng_six_one_zero (x u v : Nat)
    (h : NGCell 6 1 0 x u v) : x = 2 ∧ u = 0 ∧ v = 1 := by
  obtain ⟨_hx,_hu,_hv,_hl,_hb,_he⟩ := h
  omega

private theorem ng_reflected_high_upper (out x u v : Nat)
    (h : NGCell out 0 1 x u v) : out ≤ 17 := by
  obtain ⟨_hx,_hu,_hv,_hl,_hb,_he⟩ := h
  have huCases : u = 0 ∨ u = 1 := by omega
  rcases huCases with hu0 | hu1 <;> omega

theorem output_fourth_upper
    (q : Nat → Nat) (W : Nat) (ha : Admissible W q) (hW : 4 ≤ W)
    (hz : carry q W = 0)
    (h0 : nextColumns q W 0 = 9) (h1 : nextColumns q W 1 = 8)
    (h2 : nextColumns q W 2 = 6) :
    nextColumns q W 3 ≤ 17 := by
  have hc0 : carry q 0 = 0 := rfl
  have hi1 : W-1-1 = W-2 := by omega
  have hi2 : W-1-2 = W-3 := by omega
  have hi3 : W-1-3 = W-4 := by omega
  have cell0 : NGCell 9 0 0 (q 0) (carry q 1) (carry q (W-1)) := by
    simpa only [Nat.sub_zero,h0,hc0,hz]
      using actual_ng_cell q W 0 ha (by omega) hz
  obtain ⟨_hq0,hc1,hb1⟩ := ng_9_0_0 (q 0) (carry q 1)
    (carry q (W-1)) cell0
  have cell1 : NGCell 8 0 1 (q 1) (carry q 2) (carry q (W-2)) := by
    simpa only [hi1,h1,hc1,hb1]
      using actual_ng_cell q W 1 ha (by omega) hz
  obtain ⟨_hq1,hc2,hb2⟩ := ng_eight_zero_one (q 1) (carry q 2)
    (carry q (W-2)) cell1
  have cell2 : NGCell 6 1 0 (q 2) (carry q 3) (carry q (W-3)) := by
    simpa only [hi2,h2,hc2,hb2]
      using actual_ng_cell q W 2 ha (by omega) hz
  obtain ⟨_hq2,hc3,hb3⟩ := ng_six_one_zero (q 2) (carry q 3)
    (carry q (W-3)) cell2
  have cell3 : NGCell (nextColumns q W 3) 0 1
      (q 3) (carry q 4) (carry q (W-4)) := by
    simpa only [hi3,hc3,hb3]
      using actual_ng_cell q W 3 ha (by omega) hz
  exact ng_reflected_high_upper (nextColumns q W 3) (q 3)
    (carry q 4) (carry q (W-4)) cell3

theorem canonical_fourth_upper
    (n : Nat) (c b : Nat → Nat) (Y X : Nat)
    (hc : Canonical n c Y) (hb : Canonical (step n) b X)
    (hX : 4 ≤ X) (hz : carry (columnSum c Y) Y = 0)
    (h0 : columnSum b X 0 = 9) (h1 : columnSum b X 1 = 8)
    (h2 : columnSum b X 2 = 6) :
    columnSum b X 3 ≤ 17 := by
  let q : Nat → Nat := columnSum c Y
  have hzq : carry q Y = 0 := hz
  have had : Admissible Y q := NormalizationBridge.canonical_admissible n c Y hc
  obtain ⟨hw,hcols⟩ := next_agrees n c b Y X hc hb
  have hwq : nextWidth q Y = X := hw
  have hnext : nextWidth q Y = Y := by simp [nextWidth,hzq]
  have hY : 4 ≤ Y := by omega
  have hn0 : nextColumns q Y 0 = 9 := (hcols 0 (by omega)).trans h0
  have hn1 : nextColumns q Y 1 = 8 := (hcols 1 (by omega)).trans h1
  have hn2 : nextColumns q Y 2 = 6 := (hcols 2 (by omega)).trans h2
  have hbound := output_fourth_upper q Y had hY hzq hn0 hn1 hn2
  have hn3 : nextColumns q Y 3 = columnSum b X 3 := hcols 3 (by omega)
  simpa only [hn3] using hbound

#print axioms output_fourth_upper
#print axioms canonical_fourth_upper

end P196.Direct196Nongrowth.Prefix986FourthUpperBounds
