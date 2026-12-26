import P196.Orbit196.NongrowthWindows.Predecessors.OuterOneSupport

/-! Four-step ancestry obstruction for paired prefix (10,6,9,0).
All inverses retain the actual source, both carry directions, and finite
widths. This source is pending strict Lean verification. -/
namespace P196.Direct196Nongrowth.Prefix10690Ancestry
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open P196.Direct196Nongrowth.OuterOneSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def PrefixFour (q : Nat → Nat) (L a b c d : Nat) : Prop :=
  4 ≤ L ∧ q 0 = a ∧ q 1 = b ∧ q 2 = c ∧ q 3 = d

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

/-! Arithmetic is proved in private, minimal scalar contexts before it is
instantiated at physical cuts. No coordinate proof runs omega over the full
four-column physical system. This is a proposed response to the actual OOM,
not a diagnosis of an identified failed theorem. -/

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

private theorem input_six (L N : Nat) (hN : 7 ≤ N) (h : N ≤ L+1) :
    6 ≤ L := by omega

private theorem mirror_indices (L : Nat) (hL : 6 ≤ L) :
    L-1-1 = L-2 ∧ L-1-2 = L-3 ∧ L-1-3 = L-4 ∧
    L-1+1 = L ∧ L-2+1 = L-1 ∧ L-3+1 = L-2 := by omega

private theorem bit_one (b : Nat) (hb : b ≤ 1) (hne : b ≠ 0) : b = 1 := by
  omega

private theorem ng_10_0_0 (x u v : Nat)
    (h : NGCell 10 0 0 x u v) : x = 5 ∧ u = 0 ∧ v = 0 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

private theorem ng_6_0_0 (x u v : Nat)
    (h : NGCell 6 0 0 x u v) : x = 3 ∧ u = 0 ∧ v = 0 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

private theorem ng_9_0_0 (x u v : Nat)
    (h : NGCell 9 0 0 x u v) : x = 4 ∧ u = 0 ∧ v = 1 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

private theorem ng_0_0_1 (x u v : Nat)
    (h : NGCell 0 0 1 x u v) : x = 10 ∧ u = 1 ∧ v = 0 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

private theorem ng_5_0_0 (x u v : Nat)
    (h : NGCell 5 0 0 x u v) : x = 2 ∧ u = 0 ∧ v = 1 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

private theorem ng_3_0_1 (x u v : Nat)
    (h : NGCell 3 0 1 x u v) : x = 11 ∧ u = 1 ∧ v = 1 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

private theorem ng_4_1_1 (x u v : Nat)
    (h : NGCell 4 1 1 x u v) : x = 11 ∧ u = 1 ∧ v = 1 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

private theorem ng_10_1_1 (x u v : Nat)
    (h : NGCell 10 1 1 x u v) : x = 14 ∧ u = 1 ∧ v = 1 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

private theorem ng_2_0_0 (x u v : Nat)
    (h : NGCell 2 0 0 x u v) : x = 1 ∧ u = 0 ∧ v = 0 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

private theorem ng_11_0_0 (x u v : Nat)
    (h : NGCell 11 0 0 x u v) : x = 5 ∧ u = 0 ∧ v = 1 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

private theorem ng_11_0_1 (x u v : Nat)
    (h : NGCell 11 0 1 x u v) : x = 15 ∧ u = 1 ∧ v = 1 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

private theorem ng_14_1_1 (x u v : Nat)
    (h : NGCell 14 1 1 x u v) : x = 16 ∧ u = 1 ∧ v = 1 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

private theorem grow_outer_10 (x u b : Nat) (h : OuterCell 10 x u b) :
    x = 9 ∧ u = 0 ∧ b = 1 := by
  obtain ⟨hx,hu,hb,hl,hh,he⟩ := h
  omega

private theorem grow_outer_5 (x u b : Nat) (h : OuterCell 5 x u b) :
    x = 14 ∧ u = 1 := by
  obtain ⟨hx,hu,hb,hl,hh,he⟩ := h
  omega

private theorem grow_outer_2 (x u b : Nat) (h : OuterCell 2 x u b) :
    x = 11 ∧ u = 1 := by
  obtain ⟨hx,hu,hb,hl,hh,he⟩ := h
  omega

private theorem grow_second_6 (x u v : Nat) (h : GCell 6 9 0 1 x u 1 v) :
    x = 16 ∧ u = 1 := by
  obtain ⟨hx,hu,hb,hv,hl,hh,he⟩ := h
  omega

private theorem grow_second_11 (x u b v : Nat) (h : GCell 11 11 1 1 x u b v) :
    x = 18 ∧ u = 1 ∧ b = 1 := by
  obtain ⟨hx,hu,hb,hv,hl,hh,he⟩ := h
  omega

private theorem grow_third_9 (x u b v : Nat) (h : GCell 9 16 1 1 x u b v) :
    (x = 2 ∧ u = 0 ∧ b = 0) ∨ (x = 11 ∧ u = 1 ∧ b = 1) := by
  obtain ⟨hx,hu,hb,hv,hl,hh,he⟩ := h
  by_cases hb0 : b = 0
  · left
    omega
  · right
    have hb1 : b = 1 := bit_one b hb hb0
    omega

private theorem grow_third_11 (x u b v : Nat) (h : GCell 11 18 1 1 x u b v) :
    (x = 2 ∧ u = 0 ∧ b = 0) ∨ (x = 11 ∧ u = 1 ∧ b = 1) := by
  obtain ⟨hx,hu,hb,hv,hl,hh,he⟩ := h
  by_cases hb0 : b = 0
  · left
    omega
  · right
    have hb1 : b = 1 := bit_one b hb hb0
    omega

private theorem grow_second_three_false (x u b : Nat)
    (hl : u = (x+1)/10)
    (he : 3 + 10*(u+1) = x+14+1+b) : False := by omega

private theorem grow_fourth_zero_small (x u b : Nat)
    (hl : u = x/10)
    (he : 0 + 10*(u+0) = x+2+0+b) : False := by omega

private theorem grow_fourth_zero_large (x u b : Nat)
    (hl : u = (x+1)/10)
    (he : 0 + 10*(u+1) = x+11+1+b) : False := by omega

private theorem grow_fourth_fourteen_small (x u b : Nat) (hb : b ≤ 1)
    (hl : u = x/10)
    (he : 14 + 10*(u+0) = x+2+0+b) : False := by omega

private theorem grow_fourth_fourteen_large (x u b : Nat) (hb : b ≤ 1)
    (hl : u = (x+1)/10)
    (he : 14 + 10*(u+1) = x+11+1+b) : False := by omega

private theorem not_support_five_fifteen (h : Support 5 15) : False := by
  unfold Support at h
  omega

theorem prefix_10690_inverse (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hp : PrefixFour (nextColumns q L) (nextWidth q L) 10 6 9 0) :
    carry q L = 0 ∧ PrefixFour q L 5 3 4 10 := by
  have hwide := four_prefix_width (nextColumns q L) (nextWidth q L)
    10 6 9 0 (NormalizationBridge.admissible_next q L ha) hp
    (by decide) (by decide) (by decide)
  have hL := input_six L (nextWidth q L) hwide (next_width_le_succ q L)
  have hfour : 4 ≤ L := Nat.le_trans (by decide : 4 ≤ 6) hL
  have hi1 : 1 < L := Nat.lt_of_lt_of_le (by decide : 1 < 6) hL
  have hi2 : 2 < L := Nat.lt_of_lt_of_le (by decide : 2 < 6) hL
  have hi3 : 3 < L := Nat.lt_of_lt_of_le (by decide : 3 < 6) hL
  obtain ⟨hidx1,hidx2,hidx3,hsum1,hsum2,hsum3⟩ := mirror_indices L hL
  obtain ⟨_hN,h0,h1,h2,h3⟩ := hp
  have hb := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  by_cases hz : carry q L = 0
  ·
    have cell0 : NGCell 10 0 0 (q 0) (carry q 1) (carry q (L-1)) := by
      simpa only [Nat.sub_zero, Nat.zero_add, show carry q 0 = 0 by rfl, hz, h0]
        using actual_ng_cell q L 0 ha ha.1 hz
    have r0 := ng_10_0_0 (q 0) (carry q 1) (carry q (L-1)) cell0
    have cell1 : NGCell 6 0 0 (q 1) (carry q 2) (carry q (L-2)) := by
      simpa only [hidx1, h1, r0.2.1, r0.2.2]
        using actual_ng_cell q L 1 ha hi1 hz
    have r1 := ng_6_0_0 (q 1) (carry q 2) (carry q (L-2)) cell1
    have cell2 : NGCell 9 0 0 (q 2) (carry q 3) (carry q (L-3)) := by
      simpa only [hidx2, h2, r1.2.1, r1.2.2]
        using actual_ng_cell q L 2 ha hi2 hz
    have r2 := ng_9_0_0 (q 2) (carry q 3) (carry q (L-3)) cell2
    have cell3 : NGCell 0 0 1 (q 3) (carry q 4) (carry q (L-4)) := by
      simpa only [hidx3, h3, r2.2.1, r2.2.2]
        using actual_ng_cell q L 3 ha hi3 hz
    have r3 := ng_0_0_1 (q 3) (carry q 4) (carry q (L-4)) cell3
    exact ⟨hz,hfour,r0.1,r1.1,r2.1,r3.1⟩
  · have hg := bit_one (carry q L) hb hz
    obtain ⟨hq0,hc1,hb1⟩ := grow_outer_10 (q 0) (carry q 1) (carry q (L-1))
      (by simpa only [h0] using actual_outer_cell q L ha hg)
    have cell1 : GCell 6 9 0 1 (q 1) (carry q 2) 1 (carry q (L-2)) := by
      simpa only [hidx1,hsum1,hg,h1,hq0,hc1,hb1]
        using actual_g_cell q L 1 ha (by decide) hi1 hg
    obtain ⟨hq1,hc2⟩ := grow_second_6 (q 1) (carry q 2) (carry q (L-2)) cell1
    have cell2 : GCell 9 16 1 1 (q 2) (carry q 3) (carry q (L-2)) (carry q (L-3)) := by
      simpa only [hidx2,hsum2,h2,hq1,hc2,hb1]
        using actual_g_cell q L 2 ha (by decide) hi2 hg
    have cases2 := grow_third_9 (q 2) (carry q 3) (carry q (L-2)) (carry q (L-3)) cell2
    have he3 := next_column_overflow_interior q L 3 (by decide) hi3 ha.2.2.2.1 hg
    have hl4 : carry q 4 = (q 3 + carry q 3)/10 := rfl
    rcases cases2 with hsmall | hlarge
    · obtain ⟨hq2,hc3,hb2⟩ := hsmall
      exact False.elim (grow_fourth_zero_small (q 3) (carry q 4) (carry q (L-3))
        (by simpa only [hc3,Nat.add_zero] using hl4)
        (by simpa only [hsum3,h3,hq2,hc3,hb2] using he3))
    · obtain ⟨hq2,hc3,hb2⟩ := hlarge
      exact False.elim (grow_fourth_zero_large (q 3) (carry q 4) (carry q (L-3))
        (by simpa only [hc3] using hl4)
        (by simpa only [hsum3,h3,hq2,hc3,hb2] using he3))

theorem prefix_53410_inverse (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hp : PrefixFour (nextColumns q L) (nextWidth q L) 5 3 4 10) :
    carry q L = 0 ∧ PrefixFour q L 2 11 11 14 := by
  have hwide := four_prefix_width (nextColumns q L) (nextWidth q L)
    5 3 4 10 (NormalizationBridge.admissible_next q L ha) hp
    (by decide) (by decide) (by decide)
  have hL := input_six L (nextWidth q L) hwide (next_width_le_succ q L)
  have hfour : 4 ≤ L := Nat.le_trans (by decide : 4 ≤ 6) hL
  have hi1 : 1 < L := Nat.lt_of_lt_of_le (by decide : 1 < 6) hL
  have hi2 : 2 < L := Nat.lt_of_lt_of_le (by decide : 2 < 6) hL
  have hi3 : 3 < L := Nat.lt_of_lt_of_le (by decide : 3 < 6) hL
  obtain ⟨hidx1,hidx2,hidx3,hsum1,hsum2,hsum3⟩ := mirror_indices L hL
  obtain ⟨_hN,h0,h1,h2,h3⟩ := hp
  have hb := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  by_cases hz : carry q L = 0
  ·
    have cell0 : NGCell 5 0 0 (q 0) (carry q 1) (carry q (L-1)) := by
      simpa only [Nat.sub_zero, Nat.zero_add, show carry q 0 = 0 by rfl, hz, h0]
        using actual_ng_cell q L 0 ha ha.1 hz
    have r0 := ng_5_0_0 (q 0) (carry q 1) (carry q (L-1)) cell0
    have cell1 : NGCell 3 0 1 (q 1) (carry q 2) (carry q (L-2)) := by
      simpa only [hidx1, h1, r0.2.1, r0.2.2]
        using actual_ng_cell q L 1 ha hi1 hz
    have r1 := ng_3_0_1 (q 1) (carry q 2) (carry q (L-2)) cell1
    have cell2 : NGCell 4 1 1 (q 2) (carry q 3) (carry q (L-3)) := by
      simpa only [hidx2, h2, r1.2.1, r1.2.2]
        using actual_ng_cell q L 2 ha hi2 hz
    have r2 := ng_4_1_1 (q 2) (carry q 3) (carry q (L-3)) cell2
    have cell3 : NGCell 10 1 1 (q 3) (carry q 4) (carry q (L-4)) := by
      simpa only [hidx3, h3, r2.2.1, r2.2.2]
        using actual_ng_cell q L 3 ha hi3 hz
    have r3 := ng_10_1_1 (q 3) (carry q 4) (carry q (L-4)) cell3
    exact ⟨hz,hfour,r0.1,r1.1,r2.1,r3.1⟩
  · have hg := bit_one (carry q L) hb hz
    obtain ⟨hq0,hc1⟩ := grow_outer_5 (q 0) (carry q 1) (carry q (L-1))
      (by simpa only [h0] using actual_outer_cell q L ha hg)
    have he1 := next_column_overflow_interior q L 1 (by decide) hi1 ha.2.2.2.1 hg
    have hl2 : carry q 2 = (q 1 + carry q 1)/10 := rfl
    exact False.elim (grow_second_three_false (q 1) (carry q 2) (carry q (L-1))
      (by simpa only [hc1] using hl2)
      (by simpa only [hsum1,hg,h1,hq0,hc1] using he1))

theorem prefix_2111114_inverse (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hp : PrefixFour (nextColumns q L) (nextWidth q L) 2 11 11 14) :
    carry q L = 0 ∧ PrefixFour q L 1 5 15 16 := by
  have hwide := four_prefix_width (nextColumns q L) (nextWidth q L)
    2 11 11 14 (NormalizationBridge.admissible_next q L ha) hp
    (by decide) (by decide) (by decide)
  have hL := input_six L (nextWidth q L) hwide (next_width_le_succ q L)
  have hfour : 4 ≤ L := Nat.le_trans (by decide : 4 ≤ 6) hL
  have hi1 : 1 < L := Nat.lt_of_lt_of_le (by decide : 1 < 6) hL
  have hi2 : 2 < L := Nat.lt_of_lt_of_le (by decide : 2 < 6) hL
  have hi3 : 3 < L := Nat.lt_of_lt_of_le (by decide : 3 < 6) hL
  obtain ⟨hidx1,hidx2,hidx3,hsum1,hsum2,hsum3⟩ := mirror_indices L hL
  obtain ⟨_hN,h0,h1,h2,h3⟩ := hp
  have hb := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  by_cases hz : carry q L = 0
  ·
    have cell0 : NGCell 2 0 0 (q 0) (carry q 1) (carry q (L-1)) := by
      simpa only [Nat.sub_zero, Nat.zero_add, show carry q 0 = 0 by rfl, hz, h0]
        using actual_ng_cell q L 0 ha ha.1 hz
    have r0 := ng_2_0_0 (q 0) (carry q 1) (carry q (L-1)) cell0
    have cell1 : NGCell 11 0 0 (q 1) (carry q 2) (carry q (L-2)) := by
      simpa only [hidx1, h1, r0.2.1, r0.2.2]
        using actual_ng_cell q L 1 ha hi1 hz
    have r1 := ng_11_0_0 (q 1) (carry q 2) (carry q (L-2)) cell1
    have cell2 : NGCell 11 0 1 (q 2) (carry q 3) (carry q (L-3)) := by
      simpa only [hidx2, h2, r1.2.1, r1.2.2]
        using actual_ng_cell q L 2 ha hi2 hz
    have r2 := ng_11_0_1 (q 2) (carry q 3) (carry q (L-3)) cell2
    have cell3 : NGCell 14 1 1 (q 3) (carry q 4) (carry q (L-4)) := by
      simpa only [hidx3, h3, r2.2.1, r2.2.2]
        using actual_ng_cell q L 3 ha hi3 hz
    have r3 := ng_14_1_1 (q 3) (carry q 4) (carry q (L-4)) cell3
    exact ⟨hz,hfour,r0.1,r1.1,r2.1,r3.1⟩
  · have hg := bit_one (carry q L) hb hz
    obtain ⟨hq0,hc1⟩ := grow_outer_2 (q 0) (carry q 1) (carry q (L-1))
      (by simpa only [h0] using actual_outer_cell q L ha hg)
    have cell1 : GCell 11 11 1 1 (q 1) (carry q 2) (carry q (L-1)) (carry q (L-2)) := by
      simpa only [hidx1,hsum1,hg,h1,hq0,hc1]
        using actual_g_cell q L 1 ha (by decide) hi1 hg
    obtain ⟨hq1,hc2,hb1⟩ := grow_second_11 (q 1) (carry q 2) (carry q (L-1)) (carry q (L-2)) cell1
    have cell2 : GCell 11 18 1 1 (q 2) (carry q 3) (carry q (L-2)) (carry q (L-3)) := by
      simpa only [hidx2,hsum2,h2,hq1,hc2,hb1]
        using actual_g_cell q L 2 ha (by decide) hi2 hg
    have cases2 := grow_third_11 (q 2) (carry q 3) (carry q (L-2)) (carry q (L-3)) cell2
    have he3 := next_column_overflow_interior q L 3 (by decide) hi3 ha.2.2.2.1 hg
    have hl4 : carry q 4 = (q 3 + carry q 3)/10 := rfl
    have hb3 := carry_bounded q L ha.2.2.1 (L-3) (Nat.sub_le L 3)
    rcases cases2 with hsmall | hlarge
    · obtain ⟨hq2,hc3,hb2⟩ := hsmall
      exact False.elim (grow_fourth_fourteen_small (q 3) (carry q 4) (carry q (L-3)) hb3
        (by simpa only [hc3,Nat.add_zero] using hl4)
        (by simpa only [hsum3,h3,hq2,hc3,hb2] using he3))
    · obtain ⟨hq2,hc3,hb2⟩ := hlarge
      exact False.elim (grow_fourth_fourteen_large (q 3) (carry q 4) (carry q (L-3)) hb3
        (by simpa only [hc3] using hl4)
        (by simpa only [hsum3,h3,hq2,hc3,hb2] using he3))

private theorem canonical_pullback
    (a b c d a' b' c' d' : Nat)
    (hraw : ∀ (q : Nat → Nat) (W : Nat), Admissible W q →
      PrefixFour (nextColumns q W) (nextWidth q W) a b c d →
      carry q W = 0 ∧ PrefixFour q W a' b' c' d')
    (n : Nat) (e f : Nat → Nat) (W N : Nat)
    (hs : Canonical n e W) (ht : Canonical (step n) f N)
    (hp : PrefixFour (columnSum f N) N a b c d) :
    PrefixFour (columnSum e W) W a' b' c' d' := by
  let q := columnSum e W
  have ha : Admissible W q :=
    NormalizationBridge.canonical_admissible n e W hs
  obtain ⟨g,hg,hrep⟩ := representation_next n e q W hs (fun _ _ => rfl)
  obtain ⟨hw,hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step n) g f (nextWidth q W) N hg ht
  have hagree (i : Nat) (hi : i < N) :
      nextColumns q W i = columnSum f N i :=
    (hrep i (by omega)).symm.trans (hcols i (by omega))
  obtain ⟨hN,h0,h1,h2,h3⟩ := hp
  have hpr : PrefixFour (nextColumns q W) (nextWidth q W) a b c d := by
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · rw [hagree 0 (by omega)]
      exact h0
    · rw [hagree 1 (by omega)]
      exact h1
    · rw [hagree 2 (by omega)]
      exact h2
    · rw [hagree 3 (by omega)]
      exact h3
  exact (hraw q W ha hpr).2

theorem numeric_four_step_no_prefix
    (n : Nat) (hn : 0 < n) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n 4) d L) :
    ¬ PrefixFour (columnSum d L) L 10 6 9 0 := by
  intro hp
  obtain ⟨e0,W0,hcan0⟩ := canonical_exists n hn
  obtain ⟨e1,W1,hcan1⟩ := canonical_exists (orbit n 1) (orbit_positive n hn 1)
  obtain ⟨e2,W2,hcan2⟩ := canonical_exists (orbit n 2) (orbit_positive n hn 2)
  obtain ⟨e3,W3,hcan3⟩ := canonical_exists (orbit n 3) (orbit_positive n hn 3)
  have h3 := canonical_pullback 10 6 9 0 5 3 4 10 prefix_10690_inverse
    (orbit n 3) e3 d W3 L hcan3 hd hp
  have h2 := canonical_pullback 5 3 4 10 2 11 11 14 prefix_53410_inverse
    (orbit n 2) e2 e3 W2 W3 hcan2 hcan3 h3
  have h1 := canonical_pullback 2 11 11 14 1 5 15 16 prefix_2111114_inverse
    (orbit n 1) e1 e2 W1 W2 hcan1 hcan2 h2
  obtain ⟨hW,hzero,hfirst,hsecond,_hfourth⟩ := h1
  have hsupport := canonical_output_support n e0 e1 W0 W1
    hcan0 hcan1 (by omega) hzero
  rw [hfirst,hsecond] at hsupport
  exact not_support_five_fifteen hsupport

theorem numeric_after_four_no_prefix
    (n t : Nat) (hn : 0 < n) (ht : 4 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) :
    ¬ PrefixFour (columnSum d L) L 10 6 9 0 := by
  have hs : t-4+4 = t := by omega
  have he := LychrelCertificates.orbit_add n (t-4) 4
  rw [hs] at he
  have hcan : Canonical (orbit (orbit n (t-4)) 4) d L := by
    rw [← he]
    exact hd
  exact numeric_four_step_no_prefix (orbit n (t-4))
    (orbit_positive n hn _) d L hcan

theorem actual196_after_four_no_prefix
    (t : Nat) (ht : 4 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) :
    ¬ PrefixFour (columnSum d L) L 10 6 9 0 :=
  numeric_after_four_no_prefix 196 t (by decide) ht d L hd

#print axioms prefix_10690_inverse
#print axioms prefix_53410_inverse
#print axioms prefix_2111114_inverse
#print axioms numeric_four_step_no_prefix
#print axioms numeric_after_four_no_prefix
#print axioms actual196_after_four_no_prefix
end P196.Direct196Nongrowth.Prefix10690Ancestry
