import P196.Direct196Nongrowth.ElevenFifthSamePredecessors

/-! Exact incoming-growth cases for [9,16,11,3/12], including both carry directions.
The fifth-coordinate lower bound is tied to the SAME raw/canonical rows.
Source-only until original strict compilation, object replay and full type audit. -/
namespace P196.Direct196Nongrowth.FourteenAncestorGrowthRefinement
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
open P196.Direct196Nongrowth.Prefix10690Ancestry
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

private def OuterCell (out x u b : Nat) : Prop :=
  x ≤ 18 ∧ u ≤ 1 ∧ b ≤ 1 ∧
  u = x/10 ∧ 1 = (x+b)/10 ∧ out + 10*u = x+1

private theorem actual_outer_cell (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hg : carry q L = 1) :
    OuterCell (nextColumns q L 0) (q 0) (carry q 1) (carry q (L-1)) := by
  have hh := (folded_carry_transition q L 0 ha.1 ha.2.2.2.1).2
  simp only [Nat.sub_zero] at hh
  exact ⟨ha.2.2.1 0 ha.1,
    carry_bounded q L ha.2.2.1 1 (Nat.succ_le_of_lt ha.1),
    carry_bounded q L ha.2.2.1 (L-1) (Nat.sub_le L 1),
    rfl, hg.symm.trans hh, next_column_overflow_outer q L ha.1 hg⟩

private theorem four_prefix_width (q : Nat → Nat) (L a b c d : Nat)
    (ha : Admissible L q) (hp : PrefixFour q L a b c d)
    (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c) : 7 ≤ L := by
  obtain ⟨hL,h0,h1,h2,h3⟩ := hp
  by_cases hw : 7 ≤ L
  · exact hw
  · have hc : L = 4 ∨ L = 5 ∨ L = 6 := by omega
    rcases hc with hfour | hfive | hsix
    · have hs := ha.2.2.2.1 0 (by omega)
      have he : q 0 = q 3 := by simpa only [hfour] using hs
      omega
    · have hs := ha.2.2.2.1 1 (by omega)
      have he : q 1 = q 3 := by simpa only [hfive] using hs
      omega
    · have hs := ha.2.2.2.1 2 (by omega)
      have he : q 2 = q 3 := by simpa only [hsix] using hs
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

def GrowthSource (q : Nat → Nat) (W r : Nat) : Prop :=
  6 ≤ W ∧ q 0 = 18 ∧ carry q 1 = 1 ∧
  ((q 1 = 7 ∧ carry q 2 = 0 ∧ carry q (W-1) = 0) ∨
   (q 1 = 16 ∧ carry q 2 = 1 ∧ carry q (W-1) = 1)) ∧
  ((q 2 = 4 ∧ carry q 3 = 0 ∧ carry q (W-2) = 0) ∨
   (q 2 = 13 ∧ carry q 3 = 1 ∧ carry q (W-2) = 1)) ∧
  ((r = 0 ∧ q 2 = 13 ∧ carry q 3 = 1 ∧ carry q (W-2) = 1 ∧
      q 3 = 9 ∧ carry q 4 = 1 ∧ carry q (W-3) = 0 ∧ carry q (W-4) = 0) ∨
   (r = 1 ∧
      ((q 3 = 8 ∧ carry q 4 = 0 ∧ carry q (W-3) = 0) ∨
       (q 3 = 17 ∧ carry q 4 = 1 ∧ carry q (W-3) = 1))))

private theorem outer_nine (x u b : Nat) (h : OuterCell 9 x u b) :
    x = 18 ∧ u = 1 := by
  obtain ⟨hx,hu,hb,hl,hh,he⟩ := h
  omega

private theorem second_sixteen (x u b c : Nat)
    (h : GCell 16 18 1 1 x u b c) :
    (x = 7 ∧ u = 0 ∧ b = 0) ∨ (x = 16 ∧ u = 1 ∧ b = 1) := by
  obtain ⟨hx,hu,hb,hc,hl,hh,he⟩ := h
  have huCases : u = 0 ∨ u = 1 := by omega
  have hbCases : b = 0 ∨ b = 1 := by omega
  rcases huCases with hu0 | hu1 <;>
    rcases hbCases with hb0 | hb1 <;> omega

private theorem third_eleven_low (x u b c : Nat)
    (h : GCell 11 7 0 0 x u b c) :
    (x = 4 ∧ u = 0 ∧ b = 0) ∨ (x = 13 ∧ u = 1 ∧ b = 1) := by
  obtain ⟨hx,hu,hb,hc,hl,hh,he⟩ := h
  have huCases : u = 0 ∨ u = 1 := by omega
  have hbCases : b = 0 ∨ b = 1 := by omega
  rcases huCases with hu0 | hu1 <;>
    rcases hbCases with hb0 | hb1 <;> omega

private theorem third_eleven_high (x u b c : Nat)
    (h : GCell 11 16 1 1 x u b c) :
    (x = 4 ∧ u = 0 ∧ b = 0) ∨ (x = 13 ∧ u = 1 ∧ b = 1) := by
  obtain ⟨hx,hu,hb,hc,hl,hh,he⟩ := h
  have huCases : u = 0 ∨ u = 1 := by omega
  have hbCases : b = 0 ∨ b = 1 := by omega
  rcases huCases with hu0 | hu1 <;>
    rcases hbCases with hb0 | hb1 <;> omega

private theorem fourth_three_low (x u b c : Nat)
    (h : GCell 3 4 0 0 x u b c) :
    False := by
  obtain ⟨hx,hu,hb,hc,hl,hh,he⟩ := h
  have huCases : u = 0 ∨ u = 1 := by omega
  have hbCases : b = 0 ∨ b = 1 := by omega
  rcases huCases with hu0 | hu1 <;>
    rcases hbCases with hb0 | hb1 <;> omega

private theorem fourth_three_high (x u b c : Nat)
    (h : GCell 3 13 1 1 x u b c) :
    x = 9 ∧ u = 1 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨hx,hu,hb,hc,hl,hh,he⟩ := h
  have huCases : u = 0 ∨ u = 1 := by omega
  have hbCases : b = 0 ∨ b = 1 := by omega
  rcases huCases with hu0 | hu1 <;>
    rcases hbCases with hb0 | hb1 <;> omega

private theorem fourth_twelve_low (x u b c : Nat)
    (h : GCell 12 4 0 0 x u b c) :
    (x = 8 ∧ u = 0 ∧ b = 0) ∨ (x = 17 ∧ u = 1 ∧ b = 1) := by
  obtain ⟨hx,hu,hb,hc,hl,hh,he⟩ := h
  have huCases : u = 0 ∨ u = 1 := by omega
  have hbCases : b = 0 ∨ b = 1 := by omega
  rcases huCases with hu0 | hu1 <;>
    rcases hbCases with hb0 | hb1 <;> omega

private theorem fourth_twelve_high (x u b c : Nat)
    (h : GCell 12 13 1 1 x u b c) :
    (x = 8 ∧ u = 0 ∧ b = 0) ∨ (x = 17 ∧ u = 1 ∧ b = 1) := by
  obtain ⟨hx,hu,hb,hc,hl,hh,he⟩ := h
  have huCases : u = 0 ∨ u = 1 := by omega
  have hbCases : b = 0 ∨ b = 1 := by omega
  rcases huCases with hu0 | hu1 <;>
    rcases hbCases with hb0 | hb1 <;> omega

private theorem fifth_after_nine (out x u c : Nat)
    (h : GCell out 9 1 0 x u 0 c) : 9 ≤ out := by
  obtain ⟨hx,hu,_hb,hc,hl,hh,he⟩ := h
  have huCases : u = 0 ∨ u = 1 := by omega
  rcases huCases with hu0 | hu1 <;> omega

private theorem low_carry_lower (out prev x u b c : Nat)
    (h : GCell out prev 0 0 x u b c) : prev ≤ out := by
  obtain ⟨hx,hu,hb,hc,hl,hh,he⟩ := h
  have huCases : u = 0 ∨ u = 1 := by omega
  have hbCases : b = 0 ∨ b = 1 := by omega
  rcases huCases with hu0 | hu1 <;>
    rcases hbCases with hb0 | hb1 <;> omega

private theorem high_carry_lower (out prev x u b c : Nat)
    (h : GCell out prev 1 1 x u b c) : prev ≤ out+10 := by
  obtain ⟨hx,hu,hb,hc,hl,hh,he⟩ := h
  have huCases : u = 0 ∨ u = 1 := by omega
  have hbCases : b = 0 ∨ b = 1 := by omega
  rcases huCases with hu0 | hu1 <;>
    rcases hbCases with hb0 | hb1 <;> omega

theorem output_growth_refinement
    (q : Nat → Nat) (W r : Nat) (hr : r ≤ 1)
    (ha : Admissible W q) (hg : carry q W = 1)
    (hp : PrefixFour (nextColumns q W) (nextWidth q W) 9 16 11 (3+9*r)) :
    GrowthSource q W r ∧ 9 ≤ nextColumns q W 4 + 2*r := by
  have hnext : nextWidth q W = W+1 := by
    simp only [nextWidth,hg,Nat.one_ne_zero,if_false]
  have han : Admissible (nextWidth q W) (nextColumns q W) :=
    NormalizationBridge.admissible_next q W ha
  have hN7 := four_prefix_width (nextColumns q W) (nextWidth q W)
    9 16 11 (3+9*r) han hp (by omega) (by omega) (by omega)
  have hW : 6 ≤ W := by omega
  obtain ⟨_hN,h0,h1,h2,h3⟩ := hp
  have hout : OuterCell 9 (q 0) (carry q 1) (carry q (W-1)) := by
    simpa only [h0] using actual_outer_cell q W ha hg
  obtain ⟨hq0,hc1⟩ := outer_nine (q 0) (carry q 1) (carry q (W-1)) hout
  have hi1 : W-1-1 = W-2 := by omega
  have hi2 : W-1-2 = W-3 := by omega
  have hi3 : W-1-3 = W-4 := by omega
  have hi4 : W-1-4 = W-5 := by omega
  have hs1 : W-1+1 = W := by omega
  have hs2 : W-2+1 = W-1 := by omega
  have hs3 : W-3+1 = W-2 := by omega
  have hs4 : W-4+1 = W-3 := by omega
  have cell1 : GCell 16 18 1 1 (q 1) (carry q 2)
      (carry q (W-1)) (carry q (W-2)) := by
    simpa only [hi1,hs1,hg,h1,hq0,hc1]
      using actual_g_cell q W 1 ha (by decide) (by omega) hg
  have secondCases := second_sixteen (q 1) (carry q 2)
    (carry q (W-1)) (carry q (W-2)) cell1
  have cell2 : GCell 11 (q 1) (carry q 2) (carry q (W-1))
      (q 2) (carry q 3) (carry q (W-2)) (carry q (W-3)) := by
    simpa only [hi2,hs2,h2]
      using actual_g_cell q W 2 ha (by decide) (by omega) hg
  have thirdCases :
      (q 2 = 4 ∧ carry q 3 = 0 ∧ carry q (W-2) = 0) ∨
      (q 2 = 13 ∧ carry q 3 = 1 ∧ carry q (W-2) = 1) := by
    rcases secondCases with ⟨hq1,hc2,hb1⟩ | ⟨hq1,hc2,hb1⟩
    · exact third_eleven_low (q 2) (carry q 3)
        (carry q (W-2)) (carry q (W-3))
        (by simpa only [hq1,hc2,hb1] using cell2)
    · exact third_eleven_high (q 2) (carry q 3)
        (carry q (W-2)) (carry q (W-3))
        (by simpa only [hq1,hc2,hb1] using cell2)
  have cell3 : GCell (3+9*r) (q 2) (carry q 3) (carry q (W-2))
      (q 3) (carry q 4) (carry q (W-3)) (carry q (W-4)) := by
    simpa only [hi3,hs3,h3]
      using actual_g_cell q W 3 ha (by decide) (by omega) hg
  have cell4 : GCell (nextColumns q W 4) (q 3) (carry q 4)
      (carry q (W-3)) (q 4) (carry q 5)
      (carry q (W-4)) (carry q (W-5)) := by
    simpa only [hi4,hs4]
      using actual_g_cell q W 4 ha (by decide) (by omega) hg
  have hrCases : r = 0 ∨ r = 1 := by omega
  rcases hrCases with hr0 | hr1
  · have cellThree : GCell 3 (q 2) (carry q 3) (carry q (W-2))
        (q 3) (carry q 4) (carry q (W-3)) (carry q (W-4)) := by
      simpa only [hr0,Nat.mul_zero,Nat.add_zero] using cell3
    have hthird : q 2 = 13 ∧ carry q 3 = 1 ∧ carry q (W-2) = 1 := by
      rcases thirdCases with ⟨hq2,hc3,hb2⟩ | hlarge
      · exact False.elim (fourth_three_low (q 3) (carry q 4)
          (carry q (W-3)) (carry q (W-4))
          (by simpa only [hq2,hc3,hb2] using cellThree))
      · exact hlarge
    obtain ⟨hq3,hc4,hb3,hb4⟩ := fourth_three_high (q 3) (carry q 4)
      (carry q (W-3)) (carry q (W-4))
      (by simpa only [hthird.1,hthird.2.1,hthird.2.2] using cellThree)
    have hlower := fifth_after_nine (nextColumns q W 4)
      (q 4) (carry q 5) (carry q (W-5))
      (by simpa only [hq3,hc4,hb3,hb4] using cell4)
    refine ⟨?_,by omega⟩
    exact ⟨hW,hq0,hc1,secondCases,thirdCases,
      Or.inl ⟨hr0,hthird.1,hthird.2.1,hthird.2.2,hq3,hc4,hb3,hb4⟩⟩
  · have cellTwelve : GCell 12 (q 2) (carry q 3) (carry q (W-2))
        (q 3) (carry q 4) (carry q (W-3)) (carry q (W-4)) := by
      simpa only [hr1,Nat.mul_one] using cell3
    have fourthCases :
        (q 3 = 8 ∧ carry q 4 = 0 ∧ carry q (W-3) = 0) ∨
        (q 3 = 17 ∧ carry q 4 = 1 ∧ carry q (W-3) = 1) := by
      rcases thirdCases with ⟨hq2,hc3,hb2⟩ | ⟨hq2,hc3,hb2⟩
      · exact fourth_twelve_low (q 3) (carry q 4)
          (carry q (W-3)) (carry q (W-4))
          (by simpa only [hq2,hc3,hb2] using cellTwelve)
      · exact fourth_twelve_high (q 3) (carry q 4)
          (carry q (W-3)) (carry q (W-4))
          (by simpa only [hq2,hc3,hb2] using cellTwelve)
    have hlower : 7 ≤ nextColumns q W 4 := by
      rcases fourthCases with ⟨hq3,hc4,hb3⟩ | ⟨hq3,hc4,hb3⟩
      · have hbound := low_carry_lower (nextColumns q W 4) (q 3)
          (q 4) (carry q 5) (carry q (W-4)) (carry q (W-5))
          (by simpa only [hc4,hb3] using cell4)
        omega
      · have hbound := high_carry_lower (nextColumns q W 4) (q 3)
          (q 4) (carry q 5) (carry q (W-4)) (carry q (W-5))
          (by simpa only [hc4,hb3] using cell4)
        omega
    refine ⟨?_,by omega⟩
    exact ⟨hW,hq0,hc1,secondCases,thirdCases,Or.inr ⟨hr1,fourthCases⟩⟩

theorem canonical_growth_refinement
    (n r : Nat) (f a : Nat → Nat) (W V : Nat) (hr : r ≤ 1)
    (hf : Canonical n f W) (ha : Canonical (step n) a V)
    (hg : carry (columnSum f W) W = 1)
    (hp : PrefixFour (columnSum a V) V 9 16 11 (3+9*r)) :
    V = W+1 ∧ GrowthSource (columnSum f W) W r ∧
      9 ≤ columnSum a V 4 + 2*r := by
  let q : Nat → Nat := columnSum f W
  have hgq : carry q W = 1 := hg
  have had : Admissible W q := NormalizationBridge.canonical_admissible n f W hf
  obtain ⟨hw,hcols⟩ := next_agrees n f a W V hf ha
  have hwq : nextWidth q W = V := hw
  obtain ⟨hV,h0,h1,h2,h3⟩ := hp
  have hpr : PrefixFour (nextColumns q W) (nextWidth q W) 9 16 11 (3+9*r) :=
    ⟨by omega,(hcols 0 (by omega)).trans h0,(hcols 1 (by omega)).trans h1,
      (hcols 2 (by omega)).trans h2,(hcols 3 (by omega)).trans h3⟩
  obtain ⟨hs,hlower⟩ := output_growth_refinement q W r hr had hgq hpr
  have hW : 6 ≤ W := hs.1
  have hnext : nextWidth q W = W+1 := by
    simp only [nextWidth,hgq,Nat.one_ne_zero,if_false]
  have hVW : V = W+1 := hwq.symm.trans hnext
  have hc4 : nextColumns q W 4 = columnSum a V 4 := hcols 4 (by omega)
  refine ⟨hVW,hs,?_⟩
  simpa only [hc4] using hlower

#print axioms output_growth_refinement
#print axioms canonical_growth_refinement

end P196.Direct196Nongrowth.FourteenAncestorGrowthRefinement
