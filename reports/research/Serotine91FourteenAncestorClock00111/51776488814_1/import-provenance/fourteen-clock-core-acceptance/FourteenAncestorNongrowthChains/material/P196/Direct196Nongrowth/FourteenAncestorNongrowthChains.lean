import P196.Direct196Nongrowth.ElevenFifthSamePredecessors

/-!
Symbolic incoming chains for the four fourth14 ancestor prefixes.
The six raw inverses preserve the source row and every inspected low/reflected
carry. Only the first [9,16,11,3/12] edge requires a nongrowth premise.
All intermediate [4,18,...] and [2,9,0/2,...] edges prove nongrowth.
No inverse enumeration, graph recurrence, orbit query, or physical leaf
exclusion is included. This source remains UNCOMPILED until original verification.
-/
namespace P196.Direct196Nongrowth.FourteenAncestorNongrowthChains
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
open P196.Direct196Nongrowth.Prefix10690Ancestry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def NongrowthRow (q : Nat → Nat)
    (L a b c d l1 l2 l3 l4 h1 h2 h3 h4 : Nat) : Prop :=
  7 ≤ L ∧ carry q L = 0 ∧ PrefixFour q L a b c d ∧
  carry q 1 = l1 ∧ carry q 2 = l2 ∧
  carry q 3 = l3 ∧ carry q 4 = l4 ∧
  carry q (L-1) = h1 ∧ carry q (L-2) = h2 ∧
  carry q (L-3) = h3 ∧ carry q (L-4) = h4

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

private theorem ng_2_0_0 (x u v : Nat)
    (h : NGCell 2 0 0 x u v) : x = 1 ∧ u = 0 ∧ v = 0 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

private theorem ng_2_0_1 (x u v : Nat)
    (h : NGCell 2 0 1 x u v) : x = 11 ∧ u = 1 ∧ v = 0 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

private theorem ng_9_0_0 (x u v : Nat)
    (h : NGCell 9 0 0 x u v) : x = 4 ∧ u = 0 ∧ v = 1 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

private theorem grow_outer_2 (x u b : Nat) (h : OuterCell 2 x u b) :
    x = 11 ∧ u = 1 := by
  obtain ⟨hx,hu,hb,hl,hh,he⟩ := h
  omega

private theorem ng_16_0_1 (x u v : Nat)
    (h : NGCell 16 0 1 x u v) : x = 18 ∧ u = 1 ∧ v = 0 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

private theorem ng_11_1_0 (x u v : Nat)
    (h : NGCell 11 1 0 x u v) : x = 5 ∧ u = 0 ∧ v = 0 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

private theorem grow_outer_nine (x u b : Nat) (h : OuterCell 9 x u b) :
    x = 18 ∧ u = 1 := by
  obtain ⟨hx,hu,hb,hl,hh,he⟩ := h
  omega

private theorem ng_4_0_0 (x u v : Nat)
    (h : NGCell 4 0 0 x u v) : x = 2 ∧ u = 0 ∧ v = 0 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

private theorem ng_18_0_0 (x u v : Nat)
    (h : NGCell 18 0 0 x u v) : x = 9 ∧ u = 0 ∧ v = 0 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

private theorem ng_5_0_0 (x u v : Nat)
    (h : NGCell 5 0 0 x u v) : x = 2 ∧ u = 0 ∧ v = 1 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

private theorem grow_outer_four (x u b : Nat) (h : OuterCell 4 x u b) :
    x = 13 ∧ u = 1 := by
  obtain ⟨hx,hu,hb,hl,hh,he⟩ := h
  omega

private theorem no_growing_second_eighteen (x u b v : Nat)
    (h : GCell 18 13 1 1 x u b v) : False := by
  obtain ⟨hx,hu,hb,hv,hl,hh,he⟩ := h
  have hcases : u = 0 ∨ u = 1 := by omega
  rcases hcases with hzero | hone <;> omega

private theorem ng_0_0_1 (x u v : Nat)
    (h : NGCell 0 0 1 x u v) : x = 10 ∧ u = 1 ∧ v = 0 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

private theorem ng_2_1_0 (x u v : Nat)
    (h : NGCell 2 1 0 x u v) : x = 0 ∧ u = 0 ∧ v = 1 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

private theorem ng_0_0_0 (x u v : Nat)
    (h : NGCell 0 0 0 x u v) : x = 0 ∧ u = 0 ∧ v = 0 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

private theorem ng_9162_fourth (r x u v : Nat) (hr : r ≤ 1)
    (h : NGCell (3+9*r) 0 1 x u v) :
    x = 11+5*r ∧ u = 1 ∧ v = 1-r := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  have hrCases : r = 0 ∨ r = 1 := by omega
  rcases hrCases with hr0 | hr1 <;> omega

private theorem ng_91611_fourth (r x u v : Nat) (hr : r ≤ 1)
    (h : NGCell (3+9*r) 0 0 x u v) :
    x = 1+5*r ∧ u = 0 ∧ v = 1-r := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  have hrCases : r = 0 ∨ r = 1 := by omega
  rcases hrCases with hr0 | hr1 <;> omega

private theorem ng_4180_fourth (r x u v : Nat) (hr : r ≤ 1)
    (h : NGCell (11+5*r) 0 0 x u v) :
    x = 5+3*r ∧ u = 0 ∧ v = 1-r := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  have hrCases : r = 0 ∨ r = 1 := by omega
  rcases hrCases with hr0 | hr1 <;> omega

private theorem ng_4185_fourth (r x u v : Nat) (hr : r ≤ 1)
    (h : NGCell (1+5*r) 0 1 x u v) :
    x = 10+3*r ∧ u = 1 ∧ v = 1-r := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  have hrCases : r = 0 ∨ r = 1 := by omega
  rcases hrCases with hr0 | hr1 <;> omega

private theorem ng_290_fourth (r x u v : Nat) (hr : r ≤ 1)
    (h : NGCell (5+3*r) 1 0 x u v) :
    x = 2+r ∧ u = 0 ∧ v = r := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  have hrCases : r = 0 ∨ r = 1 := by omega
  rcases hrCases with hr0 | hr1 <;> omega

private theorem ng_292_fourth (r x u v : Nat) (hr : r ≤ 1)
    (h : NGCell (10+3*r) 1 0 x u v) :
    x = 4+2*r ∧ u = 0 ∧ v = 1-r := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  have hrCases : r = 0 ∨ r = 1 := by omega
  rcases hrCases with hr0 | hr1 <;> omega

private theorem grow_second_sixteen (x u b v : Nat)
    (h : GCell 16 18 1 1 x u b v) :
    (x = 7 ∧ u = 0 ∧ b = 0) ∨ (x = 16 ∧ u = 1 ∧ b = 1) := by
  obtain ⟨hx,hu,hb,hv,hl,hh,he⟩ := h
  have huCases : u = 0 ∨ u = 1 := by omega
  have hbCases : b = 0 ∨ b = 1 := by omega
  rcases huCases with hu0 | hu1
  · rcases hbCases with hb0 | hb1
    · exact Or.inl ⟨by omega,hu0,hb0⟩
    · omega
  · rcases hbCases with hb0 | hb1
    · omega
    · exact Or.inr ⟨by omega,hu1,hb1⟩

private theorem grow_second_nine (x u b v : Nat)
    (h : GCell 9 11 1 1 x u b v) :
    (x = 7 ∧ u = 0 ∧ b = 0) ∨ (x = 16 ∧ u = 1 ∧ b = 1) := by
  obtain ⟨hx,hu,hb,hv,hl,hh,he⟩ := h
  have huCases : u = 0 ∨ u = 1 := by omega
  have hbCases : b = 0 ∨ b = 1 := by omega
  rcases huCases with hu0 | hu1
  · rcases hbCases with hb0 | hb1
    · exact Or.inl ⟨by omega,hu0,hb0⟩
    · omega
  · rcases hbCases with hb0 | hb1
    · omega
    · exact Or.inr ⟨by omega,hu1,hb1⟩

private theorem grow_small_third_false (out x u b v : Nat) (hout : out ≤ 2)
    (h : GCell out 7 0 0 x u b v) : False := by
  obtain ⟨hx,hu,hb,hv,hl,hh,he⟩ := h
  have huCases : u = 0 ∨ u = 1 := by omega
  rcases huCases with hu0 | hu1 <;> omega

private theorem grow_large_third_false (out x u b v : Nat) (hout : out ≤ 2)
    (h : GCell out 16 1 1 x u b v) : False := by
  obtain ⟨hx,hu,hb,hv,hl,hh,he⟩ := h
  have huCases : u = 0 ∨ u = 1 := by omega
  rcases huCases with hu0 | hu1 <;> omega

private theorem nongrowth_of_9162 (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 6 ≤ L)
    (h0 : nextColumns q L 0 = 9) (h1 : nextColumns q L 1 = 16)
    (h2 : nextColumns q L 2 = 2) : carry q L = 0 := by
  have hb := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  by_cases hz : carry q L = 0
  · exact hz
  · have hg : carry q L = 1 := by omega
    obtain ⟨hidx1,hidx2,hidx3,hsum1,hsum2,hsum3⟩ := mirror_indices L hL
    obtain ⟨hq0,hc1⟩ := grow_outer_nine (q 0) (carry q 1) (carry q (L-1))
      (by simpa only [h0] using actual_outer_cell q L ha hg)
    have cell1 : GCell 16 18 1 1 (q 1) (carry q 2)
        (carry q (L-1)) (carry q (L-2)) := by
      simpa only [hidx1,hsum1,hg,h1,hq0,hc1]
        using actual_g_cell q L 1 ha (by decide) (by omega) hg
    have cases1 := grow_second_sixteen (q 1) (carry q 2)
      (carry q (L-1)) (carry q (L-2)) cell1
    rcases cases1 with ⟨hq1,hc2,hb1⟩ | ⟨hq1,hc2,hb1⟩
    · have cell2 : GCell (nextColumns q L 2) 7 0 0 (q 2) (carry q 3)
          (carry q (L-2)) (carry q (L-3)) := by
        simpa only [hidx2,hsum2,hq1,hc2,hb1]
          using actual_g_cell q L 2 ha (by decide) (by omega) hg
      exact False.elim (grow_small_third_false (nextColumns q L 2)
        (q 2) (carry q 3) (carry q (L-2)) (carry q (L-3)) (by omega) cell2)
    · have cell2 : GCell (nextColumns q L 2) 16 1 1 (q 2) (carry q 3)
          (carry q (L-2)) (carry q (L-3)) := by
        simpa only [hidx2,hsum2,hq1,hc2,hb1]
          using actual_g_cell q L 2 ha (by decide) (by omega) hg
      exact False.elim (grow_large_third_false (nextColumns q L 2)
        (q 2) (carry q 3) (carry q (L-2)) (carry q (L-3)) (by omega) cell2)

private theorem nongrowth_of_29small (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 6 ≤ L)
    (h0 : nextColumns q L 0 = 2) (h1 : nextColumns q L 1 = 9)
    (h2 : nextColumns q L 2 ≤ 2) : carry q L = 0 := by
  have hb := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  by_cases hz : carry q L = 0
  · exact hz
  · have hg : carry q L = 1 := by omega
    obtain ⟨hidx1,hidx2,hidx3,hsum1,hsum2,hsum3⟩ := mirror_indices L hL
    obtain ⟨hq0,hc1⟩ := grow_outer_2 (q 0) (carry q 1) (carry q (L-1))
      (by simpa only [h0] using actual_outer_cell q L ha hg)
    have cell1 : GCell 9 11 1 1 (q 1) (carry q 2)
        (carry q (L-1)) (carry q (L-2)) := by
      simpa only [hidx1,hsum1,hg,h1,hq0,hc1]
        using actual_g_cell q L 1 ha (by decide) (by omega) hg
    have cases1 := grow_second_nine (q 1) (carry q 2)
      (carry q (L-1)) (carry q (L-2)) cell1
    rcases cases1 with ⟨hq1,hc2,hb1⟩ | ⟨hq1,hc2,hb1⟩
    · have cell2 : GCell (nextColumns q L 2) 7 0 0 (q 2) (carry q 3)
          (carry q (L-2)) (carry q (L-3)) := by
        simpa only [hidx2,hsum2,hq1,hc2,hb1]
          using actual_g_cell q L 2 ha (by decide) (by omega) hg
      exact False.elim (grow_small_third_false (nextColumns q L 2)
        (q 2) (carry q 3) (carry q (L-2)) (carry q (L-3)) (by omega) cell2)
    · have cell2 : GCell (nextColumns q L 2) 16 1 1 (q 2) (carry q 3)
          (carry q (L-2)) (carry q (L-3)) := by
        simpa only [hidx2,hsum2,hq1,hc2,hb1]
          using actual_g_cell q L 2 ha (by decide) (by omega) hg
      exact False.elim (grow_large_third_false (nextColumns q L 2)
        (q 2) (carry q 3) (carry q (L-2)) (carry q (L-3)) (by omega) cell2)

private theorem nongrowth_of_418 (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 6 ≤ L)
    (h0 : nextColumns q L 0 = 4) (h1 : nextColumns q L 1 = 18) :
    carry q L = 0 := by
  have hb := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  by_cases hz : carry q L = 0
  · exact hz
  · have hg : carry q L = 1 := by omega
    obtain ⟨hidx1,hidx2,hidx3,hsum1,hsum2,hsum3⟩ := mirror_indices L hL
    obtain ⟨hq0,hc1⟩ := grow_outer_four (q 0) (carry q 1) (carry q (L-1))
      (by simpa only [h0] using actual_outer_cell q L ha hg)
    have cell1 : GCell 18 13 1 1 (q 1) (carry q 2)
        (carry q (L-1)) (carry q (L-2)) := by
      simpa only [hidx1,hsum1,hg,h1,hq0,hc1]
        using actual_g_cell q L 1 ha (by decide) (by omega) hg
    exact False.elim (no_growing_second_eighteen
      (q 1) (carry q 2) (carry q (L-1)) (carry q (L-2)) cell1)

theorem prefix_9162_inverse (q : Nat → Nat) (L r : Nat)
    (hr : r ≤ 1) (ha : Admissible L q)
    (hp : PrefixFour (nextColumns q L) (nextWidth q L) 9 16 2 (3+9*r)) :
    NongrowthRow q L 4 18 0 (11+5*r)
      0 1 0 1 1 0 1 (1-r) := by
  have hwide := four_prefix_width (nextColumns q L) (nextWidth q L)
    9 16 2 (3+9*r) (NormalizationBridge.admissible_next q L ha) hp
    (by omega) (by omega) (by omega)
  have hL := input_six L (nextWidth q L) hwide (next_width_le_succ q L)
  obtain ⟨hidx1,hidx2,hidx3,hsum1,hsum2,hsum3⟩ := mirror_indices L hL
  obtain ⟨_hN,h0,h1,h2,h3⟩ := hp
  have hz : carry q L = 0 := nongrowth_of_9162 q L ha hL h0 h1 h2
  have hwidth : nextWidth q L = L := by
    simp only [nextWidth,hz,if_true]
  have hL7 : 7 ≤ L := by simpa only [hwidth] using hwide
  have cell0 : NGCell 9 0 0
      (q 0) (carry q 1) (carry q (L-1)) := by
    simpa only [Nat.sub_zero,Nat.zero_add,show carry q 0 = 0 by rfl,hz,h0]
      using actual_ng_cell q L 0 ha ha.1 hz
  obtain ⟨hq0,hc1,hb1⟩ := ng_9_0_0 (q 0) (carry q 1)
    (carry q (L-1)) cell0
  have cell1 : NGCell 16 0 1
      (q 1) (carry q 2) (carry q (L-2)) := by
    simpa only [hidx1,h1,hc1,hb1]
      using actual_ng_cell q L 1 ha (by omega) hz
  obtain ⟨hq1,hc2,hb2⟩ := ng_16_0_1 (q 1) (carry q 2)
    (carry q (L-2)) cell1
  have cell2 : NGCell 2 1 0
      (q 2) (carry q 3) (carry q (L-3)) := by
    simpa only [hidx2,h2,hc2,hb2]
      using actual_ng_cell q L 2 ha (by omega) hz
  obtain ⟨hq2,hc3,hb3⟩ := ng_2_1_0 (q 2) (carry q 3)
    (carry q (L-3)) cell2
  have cell3 : NGCell (3+9*r) 0 1
      (q 3) (carry q 4) (carry q (L-4)) := by
    simpa only [hidx3,h3,hc3,hb3]
      using actual_ng_cell q L 3 ha (by omega) hz
  obtain ⟨hq3,hc4,hb4⟩ := ng_9162_fourth r (q 3) (carry q 4)
    (carry q (L-4)) hr cell3
  exact ⟨hL7,hz,⟨by omega,hq0,hq1,hq2,hq3⟩,
    hc1,hc2,hc3,hc4,hb1,hb2,hb3,hb4⟩

theorem nongrowing_91611_inverse (q : Nat → Nat) (L r : Nat)
    (hr : r ≤ 1) (ha : Admissible L q)
    (hz : carry q L = 0)
    (hp : PrefixFour (nextColumns q L) (nextWidth q L) 9 16 11 (3+9*r)) :
    NongrowthRow q L 4 18 5 (1+5*r)
      0 1 0 0 1 0 0 (1-r) := by
  have hwide := four_prefix_width (nextColumns q L) (nextWidth q L)
    9 16 11 (3+9*r) (NormalizationBridge.admissible_next q L ha) hp
    (by omega) (by omega) (by omega)
  have hL := input_six L (nextWidth q L) hwide (next_width_le_succ q L)
  obtain ⟨hidx1,hidx2,hidx3,hsum1,hsum2,hsum3⟩ := mirror_indices L hL
  obtain ⟨_hN,h0,h1,h2,h3⟩ := hp
  have hwidth : nextWidth q L = L := by
    simp only [nextWidth,hz,if_true]
  have hL7 : 7 ≤ L := by simpa only [hwidth] using hwide
  have cell0 : NGCell 9 0 0
      (q 0) (carry q 1) (carry q (L-1)) := by
    simpa only [Nat.sub_zero,Nat.zero_add,show carry q 0 = 0 by rfl,hz,h0]
      using actual_ng_cell q L 0 ha ha.1 hz
  obtain ⟨hq0,hc1,hb1⟩ := ng_9_0_0 (q 0) (carry q 1)
    (carry q (L-1)) cell0
  have cell1 : NGCell 16 0 1
      (q 1) (carry q 2) (carry q (L-2)) := by
    simpa only [hidx1,h1,hc1,hb1]
      using actual_ng_cell q L 1 ha (by omega) hz
  obtain ⟨hq1,hc2,hb2⟩ := ng_16_0_1 (q 1) (carry q 2)
    (carry q (L-2)) cell1
  have cell2 : NGCell 11 1 0
      (q 2) (carry q 3) (carry q (L-3)) := by
    simpa only [hidx2,h2,hc2,hb2]
      using actual_ng_cell q L 2 ha (by omega) hz
  obtain ⟨hq2,hc3,hb3⟩ := ng_11_1_0 (q 2) (carry q 3)
    (carry q (L-3)) cell2
  have cell3 : NGCell (3+9*r) 0 0
      (q 3) (carry q 4) (carry q (L-4)) := by
    simpa only [hidx3,h3,hc3,hb3]
      using actual_ng_cell q L 3 ha (by omega) hz
  obtain ⟨hq3,hc4,hb4⟩ := ng_91611_fourth r (q 3) (carry q 4)
    (carry q (L-4)) hr cell3
  exact ⟨hL7,hz,⟨by omega,hq0,hq1,hq2,hq3⟩,
    hc1,hc2,hc3,hc4,hb1,hb2,hb3,hb4⟩

theorem prefix_4180_inverse (q : Nat → Nat) (L r : Nat)
    (hr : r ≤ 1) (ha : Admissible L q)
    (hp : PrefixFour (nextColumns q L) (nextWidth q L) 4 18 0 (11+5*r)) :
    NongrowthRow q L 2 9 0 (5+3*r)
      0 0 0 0 0 0 0 (1-r) := by
  have hwide := four_prefix_width (nextColumns q L) (nextWidth q L)
    4 18 0 (11+5*r) (NormalizationBridge.admissible_next q L ha) hp
    (by omega) (by omega) (by omega)
  have hL := input_six L (nextWidth q L) hwide (next_width_le_succ q L)
  obtain ⟨hidx1,hidx2,hidx3,hsum1,hsum2,hsum3⟩ := mirror_indices L hL
  obtain ⟨_hN,h0,h1,h2,h3⟩ := hp
  have hz : carry q L = 0 := nongrowth_of_418 q L ha hL h0 h1
  have hwidth : nextWidth q L = L := by
    simp only [nextWidth,hz,if_true]
  have hL7 : 7 ≤ L := by simpa only [hwidth] using hwide
  have cell0 : NGCell 4 0 0
      (q 0) (carry q 1) (carry q (L-1)) := by
    simpa only [Nat.sub_zero,Nat.zero_add,show carry q 0 = 0 by rfl,hz,h0]
      using actual_ng_cell q L 0 ha ha.1 hz
  obtain ⟨hq0,hc1,hb1⟩ := ng_4_0_0 (q 0) (carry q 1)
    (carry q (L-1)) cell0
  have cell1 : NGCell 18 0 0
      (q 1) (carry q 2) (carry q (L-2)) := by
    simpa only [hidx1,h1,hc1,hb1]
      using actual_ng_cell q L 1 ha (by omega) hz
  obtain ⟨hq1,hc2,hb2⟩ := ng_18_0_0 (q 1) (carry q 2)
    (carry q (L-2)) cell1
  have cell2 : NGCell 0 0 0
      (q 2) (carry q 3) (carry q (L-3)) := by
    simpa only [hidx2,h2,hc2,hb2]
      using actual_ng_cell q L 2 ha (by omega) hz
  obtain ⟨hq2,hc3,hb3⟩ := ng_0_0_0 (q 2) (carry q 3)
    (carry q (L-3)) cell2
  have cell3 : NGCell (11+5*r) 0 0
      (q 3) (carry q 4) (carry q (L-4)) := by
    simpa only [hidx3,h3,hc3,hb3]
      using actual_ng_cell q L 3 ha (by omega) hz
  obtain ⟨hq3,hc4,hb4⟩ := ng_4180_fourth r (q 3) (carry q 4)
    (carry q (L-4)) hr cell3
  exact ⟨hL7,hz,⟨by omega,hq0,hq1,hq2,hq3⟩,
    hc1,hc2,hc3,hc4,hb1,hb2,hb3,hb4⟩

theorem prefix_4185_inverse (q : Nat → Nat) (L r : Nat)
    (hr : r ≤ 1) (ha : Admissible L q)
    (hp : PrefixFour (nextColumns q L) (nextWidth q L) 4 18 5 (1+5*r)) :
    NongrowthRow q L 2 9 2 (10+3*r)
      0 0 0 1 0 0 1 (1-r) := by
  have hwide := four_prefix_width (nextColumns q L) (nextWidth q L)
    4 18 5 (1+5*r) (NormalizationBridge.admissible_next q L ha) hp
    (by omega) (by omega) (by omega)
  have hL := input_six L (nextWidth q L) hwide (next_width_le_succ q L)
  obtain ⟨hidx1,hidx2,hidx3,hsum1,hsum2,hsum3⟩ := mirror_indices L hL
  obtain ⟨_hN,h0,h1,h2,h3⟩ := hp
  have hz : carry q L = 0 := nongrowth_of_418 q L ha hL h0 h1
  have hwidth : nextWidth q L = L := by
    simp only [nextWidth,hz,if_true]
  have hL7 : 7 ≤ L := by simpa only [hwidth] using hwide
  have cell0 : NGCell 4 0 0
      (q 0) (carry q 1) (carry q (L-1)) := by
    simpa only [Nat.sub_zero,Nat.zero_add,show carry q 0 = 0 by rfl,hz,h0]
      using actual_ng_cell q L 0 ha ha.1 hz
  obtain ⟨hq0,hc1,hb1⟩ := ng_4_0_0 (q 0) (carry q 1)
    (carry q (L-1)) cell0
  have cell1 : NGCell 18 0 0
      (q 1) (carry q 2) (carry q (L-2)) := by
    simpa only [hidx1,h1,hc1,hb1]
      using actual_ng_cell q L 1 ha (by omega) hz
  obtain ⟨hq1,hc2,hb2⟩ := ng_18_0_0 (q 1) (carry q 2)
    (carry q (L-2)) cell1
  have cell2 : NGCell 5 0 0
      (q 2) (carry q 3) (carry q (L-3)) := by
    simpa only [hidx2,h2,hc2,hb2]
      using actual_ng_cell q L 2 ha (by omega) hz
  obtain ⟨hq2,hc3,hb3⟩ := ng_5_0_0 (q 2) (carry q 3)
    (carry q (L-3)) cell2
  have cell3 : NGCell (1+5*r) 0 1
      (q 3) (carry q 4) (carry q (L-4)) := by
    simpa only [hidx3,h3,hc3,hb3]
      using actual_ng_cell q L 3 ha (by omega) hz
  obtain ⟨hq3,hc4,hb4⟩ := ng_4185_fourth r (q 3) (carry q 4)
    (carry q (L-4)) hr cell3
  exact ⟨hL7,hz,⟨by omega,hq0,hq1,hq2,hq3⟩,
    hc1,hc2,hc3,hc4,hb1,hb2,hb3,hb4⟩

theorem prefix_290_inverse (q : Nat → Nat) (L r : Nat)
    (hr : r ≤ 1) (ha : Admissible L q)
    (hp : PrefixFour (nextColumns q L) (nextWidth q L) 2 9 0 (5+3*r)) :
    NongrowthRow q L 1 4 10 (2+r)
      0 0 1 0 0 1 0 (r) := by
  have hwide := four_prefix_width (nextColumns q L) (nextWidth q L)
    2 9 0 (5+3*r) (NormalizationBridge.admissible_next q L ha) hp
    (by omega) (by omega) (by omega)
  have hL := input_six L (nextWidth q L) hwide (next_width_le_succ q L)
  obtain ⟨hidx1,hidx2,hidx3,hsum1,hsum2,hsum3⟩ := mirror_indices L hL
  obtain ⟨_hN,h0,h1,h2,h3⟩ := hp
  have hz : carry q L = 0 := nongrowth_of_29small q L ha hL h0 h1 (by omega)
  have hwidth : nextWidth q L = L := by
    simp only [nextWidth,hz,if_true]
  have hL7 : 7 ≤ L := by simpa only [hwidth] using hwide
  have cell0 : NGCell 2 0 0
      (q 0) (carry q 1) (carry q (L-1)) := by
    simpa only [Nat.sub_zero,Nat.zero_add,show carry q 0 = 0 by rfl,hz,h0]
      using actual_ng_cell q L 0 ha ha.1 hz
  obtain ⟨hq0,hc1,hb1⟩ := ng_2_0_0 (q 0) (carry q 1)
    (carry q (L-1)) cell0
  have cell1 : NGCell 9 0 0
      (q 1) (carry q 2) (carry q (L-2)) := by
    simpa only [hidx1,h1,hc1,hb1]
      using actual_ng_cell q L 1 ha (by omega) hz
  obtain ⟨hq1,hc2,hb2⟩ := ng_9_0_0 (q 1) (carry q 2)
    (carry q (L-2)) cell1
  have cell2 : NGCell 0 0 1
      (q 2) (carry q 3) (carry q (L-3)) := by
    simpa only [hidx2,h2,hc2,hb2]
      using actual_ng_cell q L 2 ha (by omega) hz
  obtain ⟨hq2,hc3,hb3⟩ := ng_0_0_1 (q 2) (carry q 3)
    (carry q (L-3)) cell2
  have cell3 : NGCell (5+3*r) 1 0
      (q 3) (carry q 4) (carry q (L-4)) := by
    simpa only [hidx3,h3,hc3,hb3]
      using actual_ng_cell q L 3 ha (by omega) hz
  obtain ⟨hq3,hc4,hb4⟩ := ng_290_fourth r (q 3) (carry q 4)
    (carry q (L-4)) hr cell3
  exact ⟨hL7,hz,⟨by omega,hq0,hq1,hq2,hq3⟩,
    hc1,hc2,hc3,hc4,hb1,hb2,hb3,hb4⟩

theorem prefix_292_inverse (q : Nat → Nat) (L r : Nat)
    (hr : r ≤ 1) (ha : Admissible L q)
    (hp : PrefixFour (nextColumns q L) (nextWidth q L) 2 9 2 (10+3*r)) :
    NongrowthRow q L 1 4 11 (4+2*r)
      0 0 1 0 0 1 0 (1-r) := by
  have hwide := four_prefix_width (nextColumns q L) (nextWidth q L)
    2 9 2 (10+3*r) (NormalizationBridge.admissible_next q L ha) hp
    (by omega) (by omega) (by omega)
  have hL := input_six L (nextWidth q L) hwide (next_width_le_succ q L)
  obtain ⟨hidx1,hidx2,hidx3,hsum1,hsum2,hsum3⟩ := mirror_indices L hL
  obtain ⟨_hN,h0,h1,h2,h3⟩ := hp
  have hz : carry q L = 0 := nongrowth_of_29small q L ha hL h0 h1 (by omega)
  have hwidth : nextWidth q L = L := by
    simp only [nextWidth,hz,if_true]
  have hL7 : 7 ≤ L := by simpa only [hwidth] using hwide
  have cell0 : NGCell 2 0 0
      (q 0) (carry q 1) (carry q (L-1)) := by
    simpa only [Nat.sub_zero,Nat.zero_add,show carry q 0 = 0 by rfl,hz,h0]
      using actual_ng_cell q L 0 ha ha.1 hz
  obtain ⟨hq0,hc1,hb1⟩ := ng_2_0_0 (q 0) (carry q 1)
    (carry q (L-1)) cell0
  have cell1 : NGCell 9 0 0
      (q 1) (carry q 2) (carry q (L-2)) := by
    simpa only [hidx1,h1,hc1,hb1]
      using actual_ng_cell q L 1 ha (by omega) hz
  obtain ⟨hq1,hc2,hb2⟩ := ng_9_0_0 (q 1) (carry q 2)
    (carry q (L-2)) cell1
  have cell2 : NGCell 2 0 1
      (q 2) (carry q 3) (carry q (L-3)) := by
    simpa only [hidx2,h2,hc2,hb2]
      using actual_ng_cell q L 2 ha (by omega) hz
  obtain ⟨hq2,hc3,hb3⟩ := ng_2_0_1 (q 2) (carry q 3)
    (carry q (L-3)) cell2
  have cell3 : NGCell (10+3*r) 1 0
      (q 3) (carry q 4) (carry q (L-4)) := by
    simpa only [hidx3,h3,hc3,hb3]
      using actual_ng_cell q L 3 ha (by omega) hz
  obtain ⟨hq3,hc4,hb4⟩ := ng_292_fourth r (q 3) (carry q 4)
    (carry q (L-4)) hr cell3
  exact ⟨hL7,hz,⟨by omega,hq0,hq1,hq2,hq3⟩,
    hc1,hc2,hc3,hc4,hb1,hb2,hb3,hb4⟩

theorem numeric_pullback
    (a b c d : Nat) (R : (Nat → Nat) → Nat → Prop)
    (hraw : ∀ (q : Nat → Nat) (W : Nat), Admissible W q →
      PrefixFour (nextColumns q W) (nextWidth q W) a b c d → R q W)
    (n : Nat) (e f : Nat → Nat) (W L : Nat)
    (he : Canonical n e W) (hf : Canonical (step n) f L)
    (hp : PrefixFour (columnSum f L) L a b c d) :
    nextWidth (columnSum e W) W = L ∧ R (columnSum e W) W := by
  let q := columnSum e W
  have ha : Admissible W q :=
    NormalizationBridge.canonical_admissible n e W he
  obtain ⟨g,hg,hrep⟩ := representation_next n e q W he (fun _ _ => rfl)
  obtain ⟨hw,hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step n) g f (nextWidth q W) L hg hf
  have hagree (i : Nat) (hi : i < L) :
      nextColumns q W i = columnSum f L i :=
    (hrep i (by omega)).symm.trans (hcols i (by omega))
  obtain ⟨hL,h0,h1,h2,h3⟩ := hp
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
  exact ⟨hw,hraw q W ha hpr⟩

#print axioms prefix_9162_inverse
#print axioms nongrowing_91611_inverse
#print axioms prefix_4180_inverse
#print axioms prefix_4185_inverse
#print axioms prefix_290_inverse
#print axioms prefix_292_inverse
#print axioms numeric_pullback
end P196.Direct196Nongrowth.FourteenAncestorNongrowthChains
