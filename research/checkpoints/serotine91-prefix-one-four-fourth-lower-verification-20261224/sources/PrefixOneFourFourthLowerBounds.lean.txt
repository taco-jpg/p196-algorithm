import P196.Direct196Nongrowth.OuterOneSupport

/-! Physical fourth-column lower bound for output prefix [1,4,v], v=10 or11.
This closes four concrete low-fourth leaves in the incoming fourth14 ancestry.
No inverse census or ordinary-orbit query; source-only until original verification. -/
namespace P196.Direct196Nongrowth.PrefixOneFourFourthLowerBounds
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private def GCell (out prev l back x u b v : Nat) : Prop :=
  x ≤ 18 ∧ u ≤ 1 ∧ b ≤ 1 ∧ v ≤ 1 ∧
  u = (x+l)/10 ∧ b = (x+v)/10 ∧
  out + 10*(u+back) = x+prev+l+b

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

private theorem second_four_high_counterexample :
    GCell 4 10 1 1 12 1 1 0 ∧ ¬ (12 = 3 ∧ 1 = 0 ∧ 1 = 0) := by
  unfold GCell
  decide

private theorem second_four (x u b c : Nat)
    (h : GCell 4 10 1 1 x u b c) :
    (x = 3 ∧ u = 0 ∧ b = 0) ∨ (x = 12 ∧ u = 1 ∧ b = 1) := by
  obtain ⟨hx,hu,hb,hc,hl,hh,he⟩ := h
  have huCases : u = 0 ∨ u = 1 := by omega
  have hbCases : b = 0 ∨ b = 1 := by omega
  rcases huCases with hu0 | hu1 <;>
    rcases hbCases with hb0 | hb1 <;> omega

private theorem third_ten_eleven (v x u b c : Nat)
    (hlo : 10 ≤ v) (hhi : v ≤ 11) (h : GCell v 3 0 0 x u b c) :
    (x+3 = v ∧ u = 0 ∧ b = 0) ∨ (x = v+6 ∧ u = 1 ∧ b = 1) := by
  obtain ⟨hx,hu,hb,hc,hl,hh,he⟩ := h
  have huCases : u = 0 ∨ u = 1 := by omega
  have hbCases : b = 0 ∨ b = 1 := by omega
  rcases huCases with hu0 | hu1 <;>
    rcases hbCases with hb0 | hb1 <;> omega

private theorem third_ten_eleven_high (v x u b c : Nat)
    (hlo : 10 ≤ v) (hhi : v ≤ 11) (h : GCell v 12 1 1 x u b c) :
    (x+3 = v ∧ u = 0 ∧ b = 0) ∨ (x = v+6 ∧ u = 1 ∧ b = 1) := by
  obtain ⟨hx,hu,hb,hc,hl,hh,he⟩ := h
  have huCases : u = 0 ∨ u = 1 := by omega
  have hbCases : b = 0 ∨ b = 1 := by omega
  rcases huCases with hu0 | hu1 <;>
    rcases hbCases with hb0 | hb1 <;> omega

private theorem fourth_low_lower (out prev x u b c : Nat)
    (h : GCell out prev 0 0 x u b c) : prev ≤ out := by
  obtain ⟨hx,hu,hb,hc,hl,hh,he⟩ := h
  have huCases : u = 0 ∨ u = 1 := by omega
  have hbCases : b = 0 ∨ b = 1 := by omega
  rcases huCases with hu0 | hu1 <;>
    rcases hbCases with hb0 | hb1 <;> omega

private theorem fourth_high_lower (out prev x u b c : Nat)
    (h : GCell out prev 1 1 x u b c) : prev ≤ out+10 := by
  obtain ⟨hx,hu,hb,hc,hl,hh,he⟩ := h
  have huCases : u = 0 ∨ u = 1 := by omega
  have hbCases : b = 0 ∨ b = 1 := by omega
  rcases huCases with hu0 | hu1 <;>
    rcases hbCases with hb0 | hb1 <;> omega

theorem output_fourth_lower
    (q : Nat → Nat) (W v : Nat) (ha : Admissible W q)
    (hN : 4 ≤ nextWidth q W)
    (h0 : nextColumns q W 0 = 1) (h1 : nextColumns q W 1 = 4)
    (h2 : nextColumns q W 2 = v) (hv0 : 10 ≤ v) (hv1 : v ≤ 11) :
    v ≤ nextColumns q W 3 + 4 := by
  have hn : Admissible (nextWidth q W) (nextColumns q W) :=
    NormalizationBridge.admissible_next q W ha
  have hW : 4 ≤ W := by
    by_cases hlarge : 4 ≤ W
    · exact hlarge
    · have hsize := next_width_le_succ q W
      have hN4 : nextWidth q W = 4 := by omega
      have hs := hn.2.2.2.1 1 (by omega)
      have h12 : nextColumns q W 1 = nextColumns q W 2 := by
        simpa only [hN4] using hs
      omega
  have hbound := carry_bounded q W ha.2.2.1 W (Nat.le_refl W)
  have hg : carry q W = 1 := by
    by_cases hz : carry q W = 0
    · have hout := DecimalPrefixObstruction.no_overflow_outer_ge_two q W ha hz
      omega
    · omega
  have hout := next_column_overflow_outer q W ha.1 hg
  have hq0pos := ha.2.1
  have hq0bound := ha.2.2.1 0 ha.1
  have hq0 : q 0 = 10 := by omega
  have hc1 : carry q 1 = 1 := by simp [carry,hq0]
  have hidx1 : W-1-1 = W-2 := by omega
  have hidx2 : W-1-2 = W-3 := by omega
  have hidx3 : W-1-3 = W-4 := by omega
  have hsum1 : W-1+1 = W := by omega
  have hsum2 : W-2+1 = W-1 := by omega
  have hsum3 : W-3+1 = W-2 := by omega
  have cell1 : GCell 4 10 1 1 (q 1) (carry q 2)
      (carry q (W-1)) (carry q (W-2)) := by
    simpa only [hidx1,hsum1,hg,h1,hq0,hc1]
      using actual_g_cell q W 1 ha (by decide) (by omega) hg
  have secondCases := second_four (q 1) (carry q 2)
    (carry q (W-1)) (carry q (W-2)) cell1
  have cell2 : GCell v (q 1) (carry q 2) (carry q (W-1))
      (q 2) (carry q 3) (carry q (W-2)) (carry q (W-3)) := by
    simpa only [hidx2,hsum2,h2]
      using actual_g_cell q W 2 ha (by decide) (by omega) hg
  have hcases :
      (q 2+3 = v ∧ carry q 3 = 0 ∧ carry q (W-2) = 0) ∨
      (q 2 = v+6 ∧ carry q 3 = 1 ∧ carry q (W-2) = 1) := by
    rcases secondCases with ⟨hq1,hc2,hb1⟩ | ⟨hq1,hc2,hb1⟩
    · exact third_ten_eleven v (q 2) (carry q 3)
        (carry q (W-2)) (carry q (W-3)) hv0 hv1
        (by simpa only [hq1,hc2,hb1] using cell2)
    · exact third_ten_eleven_high v (q 2) (carry q 3)
        (carry q (W-2)) (carry q (W-3)) hv0 hv1
        (by simpa only [hq1,hc2,hb1] using cell2)
  have cell3 : GCell (nextColumns q W 3) (q 2) (carry q 3)
      (carry q (W-2)) (q 3) (carry q 4)
      (carry q (W-3)) (carry q (W-4)) := by
    simpa only [hidx3,hsum3]
      using actual_g_cell q W 3 ha (by decide) (by omega) hg
  rcases hcases with ⟨hvalue,hlow,hback⟩ | ⟨hvalue,hlow,hback⟩
  · have hlowBound := fourth_low_lower (nextColumns q W 3) (q 2)
      (q 3) (carry q 4) (carry q (W-3)) (carry q (W-4))
      (by simpa only [hlow,hback] using cell3)
    omega
  · have hhighBound := fourth_high_lower (nextColumns q W 3) (q 2)
      (q 3) (carry q 4) (carry q (W-3)) (carry q (W-4))
      (by simpa only [hlow,hback] using cell3)
    omega

theorem canonical_fourth_lower
    (n : Nat) (e d : Nat → Nat) (W L v : Nat)
    (he : Canonical n e W) (hd : Canonical (step n) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 1) (h1 : columnSum d L 1 = 4)
    (h2 : columnSum d L 2 = v) (hv0 : 10 ≤ v) (hv1 : v ≤ 11) :
    v ≤ columnSum d L 3 + 4 := by
  let q : Nat → Nat := columnSum e W
  have had : Admissible W q := NormalizationBridge.canonical_admissible n e W he
  obtain ⟨hw,hcols⟩ := next_agrees n e d W L he hd
  have hn0 : nextColumns q W 0 = 1 := (hcols 0 (by omega)).trans h0
  have hn1 : nextColumns q W 1 = 4 := (hcols 1 (by omega)).trans h1
  have hn2 : nextColumns q W 2 = v := (hcols 2 (by omega)).trans h2
  have hwq : nextWidth q W = L := hw
  have hN : 4 ≤ nextWidth q W := by
    rw [hwq]
    exact hL
  have hbound := output_fourth_lower q W v had hN hn0 hn1 hn2 hv0 hv1
  have hn3 : nextColumns q W 3 = columnSum d L 3 := hcols 3 (by omega)
  simpa only [hn3] using hbound

theorem numeric_after_one_fourth_lower
    (n t v : Nat) (hn : 0 < n) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 1) (h1 : columnSum d L 1 = 4)
    (h2 : columnSum d L 2 = v) (hv0 : 10 ≤ v) (hv1 : v ≤ 11) :
    v ≤ columnSum d L 3 + 4 := by
  have hs : t-1+1 = t := by omega
  have htime := LychrelCertificates.orbit_add n (t-1) 1
  rw [hs] at htime
  obtain ⟨e,W,he⟩ := canonical_exists (orbit n (t-1)) (orbit_positive n hn _)
  have hdStep : Canonical (step (orbit n (t-1))) d L := by
    change Canonical (orbit (orbit n (t-1)) 1) d L
    rw [← htime]
    exact hd
  exact canonical_fourth_lower (orbit n (t-1)) e d W L v he hdStep hL
    h0 h1 h2 hv0 hv1

#print axioms output_fourth_lower
#print axioms canonical_fourth_lower
#print axioms numeric_after_one_fourth_lower

end P196.Direct196Nongrowth.PrefixOneFourFourthLowerBounds
