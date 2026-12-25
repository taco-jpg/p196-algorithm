import P196.Direct196Nongrowth.ElevenFifthSamePredecessors

/-!
Symbolic physical-output obstruction for [2,5,18].
The related [4,11,17,16/18] ancestry statement retains the actual carry cells.
No inverse enumeration, rank-table evaluation or orbit computation is used.
-/
namespace P196.Direct196Nongrowth.Prefix2518Exclusion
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

private def OuterCell (out x u b : Nat) : Prop :=
  x ≤ 18 ∧ u ≤ 1 ∧ b ≤ 1 ∧
  u = x/10 ∧ 1 = (x+b)/10 ∧ out + 10*u = x+1

private def GCell (out prev l back x u b v : Nat) : Prop :=
  x ≤ 18 ∧ u ≤ 1 ∧ b ≤ 1 ∧ v ≤ 1 ∧
  u = (x+l)/10 ∧ b = (x+v)/10 ∧
  out + 10*(u+back) = x+prev+l+b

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

private theorem actual_outer_cell (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hg : carry q L = 1) :
    OuterCell (nextColumns q L 0) (q 0) (carry q 1) (carry q (L-1)) := by
  have hh := (folded_carry_transition q L 0 ha.1 ha.2.2.2.1).2
  simp only [Nat.sub_zero] at hh
  exact ⟨ha.2.2.1 0 ha.1,
    carry_bounded q L ha.2.2.1 1 (Nat.succ_le_of_lt ha.1),
    carry_bounded q L ha.2.2.1 (L-1) (Nat.sub_le L 1),
    rfl, hg.symm.trans hh, next_column_overflow_outer q L ha.1 hg⟩

private theorem actual_g_cell (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hg : carry q L = 1) :
    GCell (nextColumns q L i) (q (i-1)) (carry q i)
      (carry q (L-i+1)) (q i) (carry q (i+1))
      (carry q (L-i)) (carry q (L-1-i)) := by
  exact ⟨ha.2.2.1 i hi,
    carry_bounded q L ha.2.2.1 (i+1) (Nat.succ_le_of_lt hi),
    carry_bounded q L ha.2.2.1 (L-i) (Nat.sub_le L i),
    carry_bounded q L ha.2.2.1 (L-1-i)
      (Nat.le_trans (Nat.sub_le (L-1) i) (Nat.sub_le L 1)),
    rfl, (folded_carry_transition q L i hi ha.2.2.2.1).2,
    next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hg⟩

private theorem next_width_le_succ (q : Nat → Nat) (L : Nat) :
    nextWidth q L ≤ L+1 := by
  unfold nextWidth
  split <;> omega

private theorem ng_2_0_0 (x u v : Nat)
    (h : NGCell 2 0 0 x u v) : x = 1 ∧ u = 0 ∧ v = 0 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

private theorem ng_5_0_0 (x u v : Nat)
    (h : NGCell 5 0 0 x u v) : x = 2 ∧ u = 0 ∧ v = 1 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

private theorem ng_11_0_0 (x u v : Nat)
    (h : NGCell 11 0 0 x u v) : x = 5 ∧ u = 0 ∧ v = 1 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

private theorem grow_outer_2 (x u b : Nat) (h : OuterCell 2 x u b) :
    x = 11 ∧ u = 1 := by
  obtain ⟨hx,hu,hb,hl,hh,he⟩ := h
  omega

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

private theorem ng_4_0_0 (x u v : Nat)
    (h : NGCell 4 0 0 x u v) : x = 2 ∧ u = 0 ∧ v = 0 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

private theorem growing_second_five (x u b v : Nat)
    (h : GCell 5 11 1 1 x u b v) :
    (x = 3 ∧ u = 0 ∧ b = 0) ∨ (x = 12 ∧ u = 1 ∧ b = 1) := by
  obtain ⟨hx,hu,hb,hv,hl,hh,he⟩ := h
  have huCases : u = 0 ∨ u = 1 := by omega
  have hbCases : b = 0 ∨ b = 1 := by omega
  rcases huCases with hu0 | hu1 <;>
    rcases hbCases with hb0 | hb1 <;> omega

private theorem no_growing_third_eighteen_small (x u b v : Nat)
    (h : GCell 18 3 0 0 x u b v) : False := by
  obtain ⟨hx,hu,hb,hv,hl,hh,he⟩ := h
  omega

private theorem no_growing_third_eighteen_large (x u b v : Nat)
    (h : GCell 18 12 1 1 x u b v) : False := by
  obtain ⟨hx,hu,hb,hv,hl,hh,he⟩ := h
  omega

private theorem no_nongrowing_eighteen_zero_one (x u v : Nat)
    (h : NGCell 18 0 1 x u v) : False := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  have huCases : u = 0 ∨ u = 1 := by omega
  rcases huCases with hu0 | hu1 <;> omega

private theorem growing_outer_four (x u b : Nat)
    (h : OuterCell 4 x u b) : x = 13 ∧ u = 1 := by
  obtain ⟨hx,hu,hb,hl,hh,he⟩ := h
  omega

private theorem growing_second_eleven_after_thirteen (x u b v : Nat)
    (h : GCell 11 13 1 1 x u b v) :
    (x = 7 ∧ u = 0 ∧ b = 0) ∨ (x = 16 ∧ u = 1 ∧ b = 1) := by
  obtain ⟨hx,hu,hb,hv,hl,hh,he⟩ := h
  have huCases : u = 0 ∨ u = 1 := by omega
  have hbCases : b = 0 ∨ b = 1 := by omega
  rcases huCases with hu0 | hu1 <;>
    rcases hbCases with hb0 | hb1 <;> omega

private theorem growing_third_seventeen_small (x u b v : Nat)
    (h : GCell 17 7 0 0 x u b v) :
    x = 9 ∧ u = 0 ∧ b = 1 ∧ v = 1 := by
  obtain ⟨hx,hu,hb,hv,hl,hh,he⟩ := h
  omega

private theorem no_growing_third_seventeen_large (x u b v : Nat)
    (h : GCell 17 16 1 1 x u b v) : False := by
  obtain ⟨hx,hu,hb,hv,hl,hh,he⟩ := h
  omega

private theorem growing_fourth_after_nine_upper (out x u b v : Nat)
    (h : GCell out 9 0 1 x u b v) : out ≤ 9 := by
  obtain ⟨hx,hu,hb,hv,hl,hh,he⟩ := h
  have huCases : u = 0 ∨ u = 1 := by omega
  rcases huCases with hu0 | hu1 <;> omega

private theorem nongrowing_seventeen_zero_one (x u v : Nat)
    (h : NGCell 17 0 1 x u v) : x = 18 ∧ u = 1 ∧ v = 1 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

theorem output_no_two_five_eighteen
    (q : Nat → Nat) (W : Nat) (ha : Admissible W q) (hW : 3 ≤ W)
    (h0 : nextColumns q W 0 = 2) (h1 : nextColumns q W 1 = 5)
    (h2 : nextColumns q W 2 = 18) : False := by
  have hc := carry_bounded q W ha.2.2.1 W (Nat.le_refl W)
  by_cases hz : carry q W = 0
  · have hc0 : carry q 0 = 0 := rfl
    have cell0 : NGCell 2 0 0 (q 0) (carry q 1) (carry q (W-1)) := by
      simpa only [Nat.sub_zero,h0,hc0,hz] using
        actual_ng_cell q W 0 ha (by omega) hz
    obtain ⟨_hq0,hc1,hb1⟩ := ng_2_0_0 _ _ _ cell0
    have cell1 : NGCell 5 0 0 (q 1) (carry q 2) (carry q (W-2)) := by
      simpa only [show W-1-1 = W-2 by omega,h1,hc1,hb1] using
        actual_ng_cell q W 1 ha (by omega) hz
    obtain ⟨_hq1,hc2,hb2⟩ := ng_5_0_0 _ _ _ cell1
    have cell2 : NGCell 18 0 1 (q 2) (carry q 3) (carry q (W-3)) := by
      simpa only [show W-1-2 = W-3 by omega,h2,hc2,hb2] using
        actual_ng_cell q W 2 ha (by omega) hz
    exact no_nongrowing_eighteen_zero_one _ _ _ cell2
  · have hg : carry q W = 1 := by omega
    have cell0 := actual_outer_cell q W ha hg
    rw [h0] at cell0
    obtain ⟨hq0,hc1⟩ := grow_outer_2 _ _ _ cell0
    have cell1 : GCell 5 11 1 1 (q 1) (carry q 2)
        (carry q (W-1)) (carry q (W-2)) := by
      simpa only [show W-1+1 = W by omega,
        show W-1-1 = W-2 by omega,h1,hq0,hc1,hg] using
        actual_g_cell q W 1 ha (by omega) (by omega) hg
    rcases growing_second_five _ _ _ _ cell1 with
      ⟨hq1,hc2,hb1⟩ | ⟨hq1,hc2,hb1⟩
    · have cell2 : GCell 18 3 0 0 (q 2) (carry q 3)
          (carry q (W-2)) (carry q (W-3)) := by
        simpa only [show W-2+1 = W-1 by omega,
          show W-1-2 = W-3 by omega,h2,hq1,hc2,hb1] using
          actual_g_cell q W 2 ha (by omega) (by omega) hg
      exact no_growing_third_eighteen_small _ _ _ _ cell2
    · have cell2 : GCell 18 12 1 1 (q 2) (carry q 3)
          (carry q (W-2)) (carry q (W-3)) := by
        simpa only [show W-2+1 = W-1 by omega,
          show W-1-2 = W-3 by omega,h2,hq1,hc2,hb1] using
          actual_g_cell q W 2 ha (by omega) (by omega) hg
      exact no_growing_third_eighteen_large _ _ _ _ cell2

theorem canonical_no_two_five_eighteen
    (n : Nat) (a d : Nat → Nat) (W L : Nat)
    (ha : Canonical n a W) (hd : Canonical (step n) d L) (hL : 3 ≤ L)
    (h0 : columnSum d L 0 = 2) (h1 : columnSum d L 1 = 5)
    (h2 : columnSum d L 2 = 18) : False := by
  have hL4 : 4 ≤ L := by
    by_cases hEq : L = 3
    · have hs := columnSum_symmetric d L 0 (by omega)
      have hi : L-1-0 = 2 := by omega
      rw [hi,h0,h2] at hs
      omega
    · omega
  let q := columnSum a W
  have had : Admissible W q := NormalizationBridge.canonical_admissible n a W ha
  obtain ⟨hw,hcols⟩ := next_agrees n a d W L ha hd
  have hwq : nextWidth q W = L := hw
  have hsucc := next_width_le_succ q W
  have hW : 3 ≤ W := by omega
  have hn0 : nextColumns q W 0 = 2 := (hcols 0 (by omega)).trans h0
  have hn1 : nextColumns q W 1 = 5 := (hcols 1 (by omega)).trans h1
  have hn2 : nextColumns q W 2 = 18 := (hcols 2 (by omega)).trans h2
  exact output_no_two_five_eighteen q W had hW hn0 hn1 hn2

theorem numeric_after_one_no_two_five_eighteen
    (n t : Nat) (hn : 0 < n) (ht : 1 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L) (hL : 3 ≤ L)
    (h0 : columnSum d L 0 = 2) (h1 : columnSum d L 1 = 5)
    (h2 : columnSum d L 2 = 18) : False := by
  obtain ⟨a,W,ha⟩ := canonical_exists (orbit n (t-1)) (orbit_positive n hn _)
  have hstep : step (orbit n (t-1)) = orbit n t := by
    change orbit n (t-1+1) = orbit n t
    rw [show t-1+1 = t by omega]
  have hdStep : Canonical (step (orbit n (t-1))) d L := by
    rw [hstep]
    exact hd
  exact canonical_no_two_five_eighteen (orbit n (t-1)) a d W L
    ha hdStep hL h0 h1 h2

theorem output_four_eleven_seventeen_inverse
    (q : Nat → Nat) (W : Nat) (ha : Admissible W q) (hW : 4 ≤ W)
    (h0 : nextColumns q W 0 = 4) (h1 : nextColumns q W 1 = 11)
    (h2 : nextColumns q W 2 = 17)
    (h3 : nextColumns q W 3 = 16 ∨ nextColumns q W 3 = 18) :
    carry q W = 0 ∧ q 0 = 2 ∧ q 1 = 5 ∧ q 2 = 18 ∧
      carry q 1 = 0 ∧ carry q 2 = 0 ∧ carry q 3 = 1 ∧
      carry q (W-1) = 0 ∧ carry q (W-2) = 1 ∧ carry q (W-3) = 1 := by
  have hc := carry_bounded q W ha.2.2.1 W (Nat.le_refl W)
  have hz : carry q W = 0 := by
    by_cases hz : carry q W = 0
    · exact hz
    · have hg : carry q W = 1 := by omega
      have cell0 := actual_outer_cell q W ha hg
      rw [h0] at cell0
      obtain ⟨hq0,hc1⟩ := growing_outer_four _ _ _ cell0
      have cell1 : GCell 11 13 1 1 (q 1) (carry q 2)
          (carry q (W-1)) (carry q (W-2)) := by
        simpa only [show W-1+1 = W by omega,
          show W-1-1 = W-2 by omega,h1,hq0,hc1,hg] using
          actual_g_cell q W 1 ha (by omega) (by omega) hg
      rcases growing_second_eleven_after_thirteen _ _ _ _ cell1 with
        ⟨hq1,hc2,hb1⟩ | ⟨hq1,hc2,hb1⟩
      · have cell2 : GCell 17 7 0 0 (q 2) (carry q 3)
            (carry q (W-2)) (carry q (W-3)) := by
          simpa only [show W-2+1 = W-1 by omega,
            show W-1-2 = W-3 by omega,h2,hq1,hc2,hb1] using
            actual_g_cell q W 2 ha (by omega) (by omega) hg
        obtain ⟨hq2,hc3,hb2,_hb3⟩ :=
          growing_third_seventeen_small _ _ _ _ cell2
        have cell3 : GCell (nextColumns q W 3) 9 0 1 (q 3) (carry q 4)
            (carry q (W-3)) (carry q (W-4)) := by
          simpa only [show W-3+1 = W-2 by omega,
            show W-1-3 = W-4 by omega,hq2,hc3,hb2] using
            actual_g_cell q W 3 ha (by omega) (by omega) hg
        have hupper := growing_fourth_after_nine_upper _ _ _ _ _ cell3
        rcases h3 with h3 | h3 <;> omega
      · have cell2 : GCell 17 16 1 1 (q 2) (carry q 3)
            (carry q (W-2)) (carry q (W-3)) := by
          simpa only [show W-2+1 = W-1 by omega,
            show W-1-2 = W-3 by omega,h2,hq1,hc2,hb1] using
            actual_g_cell q W 2 ha (by omega) (by omega) hg
        exact False.elim (no_growing_third_seventeen_large _ _ _ _ cell2)
  have hc0 : carry q 0 = 0 := rfl
  have cell0 : NGCell 4 0 0 (q 0) (carry q 1) (carry q (W-1)) := by
    simpa only [Nat.sub_zero,h0,hc0,hz] using
      actual_ng_cell q W 0 ha (by omega) hz
  obtain ⟨hq0,hc1,hb1⟩ := ng_4_0_0 _ _ _ cell0
  have cell1 : NGCell 11 0 0 (q 1) (carry q 2) (carry q (W-2)) := by
    simpa only [show W-1-1 = W-2 by omega,h1,hc1,hb1] using
      actual_ng_cell q W 1 ha (by omega) hz
  obtain ⟨hq1,hc2,hb2⟩ := ng_11_0_0 _ _ _ cell1
  have cell2 : NGCell 17 0 1 (q 2) (carry q 3) (carry q (W-3)) := by
    simpa only [show W-1-2 = W-3 by omega,h2,hc2,hb2] using
      actual_ng_cell q W 2 ha (by omega) hz
  obtain ⟨hq2,hc3,hb3⟩ := nongrowing_seventeen_zero_one _ _ _ cell2
  exact ⟨hz,hq0,hq1,hq2,hc1,hc2,hc3,hb1,hb2,hb3⟩

theorem numeric_after_two_no_four_eleven_seventeen
    (n t : Nat) (hn : 0 < n) (ht : 2 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 4) (h1 : columnSum d L 1 = 11)
    (h2 : columnSum d L 2 = 17)
    (h3 : columnSum d L 3 = 16 ∨ columnSum d L 3 = 18) : False := by
  have hL5 : 5 ≤ L := by
    by_cases hEq : L = 4
    · have hs := columnSum_symmetric d L 0 (by omega)
      have hi : L-1-0 = 3 := by omega
      rw [hi,h0] at hs
      rcases h3 with h3 | h3 <;> omega
    · omega
  obtain ⟨a,W,ha⟩ := canonical_exists (orbit n (t-1)) (orbit_positive n hn _)
  have hstep : step (orbit n (t-1)) = orbit n t := by
    change orbit n (t-1+1) = orbit n t
    rw [show t-1+1 = t by omega]
  have hdStep : Canonical (step (orbit n (t-1))) d L := by
    rw [hstep]
    exact hd
  let q := columnSum a W
  have had : Admissible W q :=
    NormalizationBridge.canonical_admissible (orbit n (t-1)) a W ha
  obtain ⟨hw,hcols⟩ := next_agrees (orbit n (t-1)) a d W L ha hdStep
  have hwq : nextWidth q W = L := hw
  have hsucc := next_width_le_succ q W
  have hW : 4 ≤ W := by omega
  have hn0 : nextColumns q W 0 = 4 := (hcols 0 (by omega)).trans h0
  have hn1 : nextColumns q W 1 = 11 := (hcols 1 (by omega)).trans h1
  have hn2 : nextColumns q W 2 = 17 := (hcols 2 (by omega)).trans h2
  have hcol3 : nextColumns q W 3 = columnSum d L 3 := hcols 3 (by omega)
  have hn3 : nextColumns q W 3 = 16 ∨ nextColumns q W 3 = 18 := by
    rw [hcol3]
    exact h3
  obtain ⟨_hz,hq0,hq1,hq2,_hc1,_hc2,_hc3,_hb1,_hb2,_hb3⟩ :=
    output_four_eleven_seventeen_inverse q W had hW hn0 hn1 hn2 hn3
  exact numeric_after_one_no_two_five_eighteen n (t-1) hn (by omega)
    a W ha (by omega) hq0 hq1 hq2

#print axioms output_no_two_five_eighteen
#print axioms canonical_no_two_five_eighteen
#print axioms numeric_after_one_no_two_five_eighteen
#print axioms output_four_eleven_seventeen_inverse
#print axioms numeric_after_two_no_four_eleven_seventeen
end P196.Direct196Nongrowth.Prefix2518Exclusion
