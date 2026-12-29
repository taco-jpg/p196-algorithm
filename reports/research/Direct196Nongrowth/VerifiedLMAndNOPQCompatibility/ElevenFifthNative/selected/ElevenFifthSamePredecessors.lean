import P196.Direct196Nongrowth.Prefix1715SamePredecessor
import P196.Direct196Nongrowth.Prefix10690Ancestry

/-!
Incoming-only extension for current paired prefix (1,7,15,11,r), 5 <= r <= 8.
Every predecessor below is the same supplied canonical orbit row.
This source is UNCOMPILED until its exact source/object/type audit is accepted.
Private physical carry interfaces and unchanged scalar lemmas are copied from
accepted Prefix10690Ancestry at 2efb5d3bc9afbbe1035ae333c49ecc7a5b83f894.
No new orbit evaluation, inverse census, future-prefix coverage, or P196 decision.
-/
namespace P196.Direct196Nongrowth.ElevenFifthSamePredecessors
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
open P196.Direct196Nongrowth.OuterOneSupport
open P196.Direct196Nongrowth.Prefix10690Ancestry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.00.four_prefix_width"
  out.flush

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

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.01.NGCell"
  out.flush

private def NGCell (out l b x u v : Nat) : Prop :=
  x ≤ 18 ∧ u ≤ 1 ∧ v ≤ 1 ∧
  u = (x+l)/10 ∧ b = (x+v)/10 ∧
  out + 10*(u+b) = 2*x+l+v

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.02.OuterCell"
  out.flush

private def OuterCell (out x u b : Nat) : Prop :=
  x ≤ 18 ∧ u ≤ 1 ∧ b ≤ 1 ∧
  u = x/10 ∧ 1 = (x+b)/10 ∧ out + 10*u = x+1

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.03.GCell"
  out.flush

private def GCell (out prev l back x u b v : Nat) : Prop :=
  x ≤ 18 ∧ u ≤ 1 ∧ b ≤ 1 ∧ v ≤ 1 ∧
  u = (x+l)/10 ∧ b = (x+v)/10 ∧
  out + 10*(u+back) = x+prev+l+b

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.04.actual_ng_cell"
  out.flush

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

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.05.actual_outer_cell"
  out.flush

private theorem actual_outer_cell (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hg : carry q L = 1) :
    OuterCell (nextColumns q L 0) (q 0) (carry q 1) (carry q (L-1)) := by
  have hh := (folded_carry_transition q L 0 ha.1 ha.2.2.2.1).2
  simp only [Nat.sub_zero] at hh
  exact ⟨ha.2.2.1 0 ha.1,
    carry_bounded q L ha.2.2.1 1 (Nat.succ_le_of_lt ha.1),
    carry_bounded q L ha.2.2.1 (L-1) (Nat.sub_le L 1),
    rfl, hg.symm.trans hh, next_column_overflow_outer q L ha.1 hg⟩

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.06.actual_g_cell"
  out.flush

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

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.07.next_width_le_succ"
  out.flush

private theorem next_width_le_succ (q : Nat → Nat) (L : Nat) :
    nextWidth q L ≤ L+1 := by
  unfold nextWidth
  split <;> omega

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.08.input_six"
  out.flush

private theorem input_six (L N : Nat) (hN : 7 ≤ N) (h : N ≤ L+1) :
    6 ≤ L := by omega

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.09.mirror_indices"
  out.flush

private theorem mirror_indices (L : Nat) (hL : 6 ≤ L) :
    L-1-1 = L-2 ∧ L-1-2 = L-3 ∧ L-1-3 = L-4 ∧
    L-1+1 = L ∧ L-2+1 = L-1 ∧ L-3+1 = L-2 := by omega

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.10.bit_one"
  out.flush

private theorem bit_one (b : Nat) (hb : b ≤ 1) (hne : b ≠ 0) : b = 1 := by
  omega

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.11.ng_10_0_0"
  out.flush

private theorem ng_10_0_0 (x u v : Nat)
    (h : NGCell 10 0 0 x u v) : x = 5 ∧ u = 0 ∧ v = 0 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.12.ng_6_0_0"
  out.flush

private theorem ng_6_0_0 (x u v : Nat)
    (h : NGCell 6 0 0 x u v) : x = 3 ∧ u = 0 ∧ v = 0 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.13.ng_9_0_0"
  out.flush

private theorem ng_9_0_0 (x u v : Nat)
    (h : NGCell 9 0 0 x u v) : x = 4 ∧ u = 0 ∧ v = 1 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.14.ng_5_0_0"
  out.flush

private theorem ng_5_0_0 (x u v : Nat)
    (h : NGCell 5 0 0 x u v) : x = 2 ∧ u = 0 ∧ v = 1 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.15.ng_3_0_1"
  out.flush

private theorem ng_3_0_1 (x u v : Nat)
    (h : NGCell 3 0 1 x u v) : x = 11 ∧ u = 1 ∧ v = 1 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.16.ng_4_1_1"
  out.flush

private theorem ng_4_1_1 (x u v : Nat)
    (h : NGCell 4 1 1 x u v) : x = 11 ∧ u = 1 ∧ v = 1 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.17.ng_2_0_0"
  out.flush

private theorem ng_2_0_0 (x u v : Nat)
    (h : NGCell 2 0 0 x u v) : x = 1 ∧ u = 0 ∧ v = 0 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.18.ng_11_0_0"
  out.flush

private theorem ng_11_0_0 (x u v : Nat)
    (h : NGCell 11 0 0 x u v) : x = 5 ∧ u = 0 ∧ v = 1 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.19.ng_11_0_1"
  out.flush

private theorem ng_11_0_1 (x u v : Nat)
    (h : NGCell 11 0 1 x u v) : x = 15 ∧ u = 1 ∧ v = 1 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.20.grow_outer_10"
  out.flush

private theorem grow_outer_10 (x u b : Nat) (h : OuterCell 10 x u b) :
    x = 9 ∧ u = 0 ∧ b = 1 := by
  obtain ⟨hx,hu,hb,hl,hh,he⟩ := h
  omega

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.21.grow_outer_5"
  out.flush

private theorem grow_outer_5 (x u b : Nat) (h : OuterCell 5 x u b) :
    x = 14 ∧ u = 1 := by
  obtain ⟨hx,hu,hb,hl,hh,he⟩ := h
  omega

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.22.grow_outer_2"
  out.flush

private theorem grow_outer_2 (x u b : Nat) (h : OuterCell 2 x u b) :
    x = 11 ∧ u = 1 := by
  obtain ⟨hx,hu,hb,hl,hh,he⟩ := h
  omega

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.23.grow_second_6"
  out.flush

private theorem grow_second_6 (x u v : Nat) (h : GCell 6 9 0 1 x u 1 v) :
    x = 16 ∧ u = 1 := by
  obtain ⟨hx,hu,hb,hv,hl,hh,he⟩ := h
  omega

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.24.grow_second_11"
  out.flush

private theorem grow_second_11 (x u b v : Nat) (h : GCell 11 11 1 1 x u b v) :
    x = 18 ∧ u = 1 ∧ b = 1 := by
  obtain ⟨hx,hu,hb,hv,hl,hh,he⟩ := h
  omega

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.25.grow_third_9"
  out.flush

private theorem grow_third_9 (x u b v : Nat) (h : GCell 9 16 1 1 x u b v) :
    (x = 2 ∧ u = 0 ∧ b = 0) ∨ (x = 11 ∧ u = 1 ∧ b = 1) := by
  obtain ⟨hx,hu,hb,hv,hl,hh,he⟩ := h
  by_cases hb0 : b = 0
  · left
    omega
  · right
    have hb1 : b = 1 := bit_one b hb hb0
    omega

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.26.grow_third_11"
  out.flush

private theorem grow_third_11 (x u b v : Nat) (h : GCell 11 18 1 1 x u b v) :
    (x = 2 ∧ u = 0 ∧ b = 0) ∨ (x = 11 ∧ u = 1 ∧ b = 1) := by
  obtain ⟨hx,hu,hb,hv,hl,hh,he⟩ := h
  by_cases hb0 : b = 0
  · left
    omega
  · right
    have hb1 : b = 1 := bit_one b hb hb0
    omega

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.27.grow_second_three_false"
  out.flush

private theorem grow_second_three_false (x u b : Nat)
    (hl : u = (x+1)/10)
    (he : 3 + 10*(u+1) = x+14+1+b) : False := by omega

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.28.not_support_five_fifteen"
  out.flush

private theorem not_support_five_fifteen (h : Support 5 15) : False := by
  unfold Support at h
  omega

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.29.ng_2_0_1"
  out.flush

private theorem ng_2_0_1 (x u v : Nat)
    (h : NGCell 2 0 1 x u v) : x = 11 ∧ u = 1 ∧ v = 0 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.30.ng_11_1_1"
  out.flush

private theorem ng_11_1_1 (x u v : Nat)
    (h : NGCell 11 1 1 x u v) : x = 15 ∧ u = 1 ∧ v = 0 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.31.ng_15_1_1"
  out.flush

private theorem ng_15_1_1 (x u v : Nat)
    (h : NGCell 15 1 1 x u v) : x = 17 ∧ u = 1 ∧ v = 0 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.32.grow_fourth_fifteen_small"
  out.flush

private theorem grow_fourth_fifteen_small (x u b : Nat) (hb : b ≤ 1)
    (hl : u = x/10)
    (he : 15 + 10*(u+0) = x+2+0+b) : False := by omega

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.33.grow_fourth_fifteen_large"
  out.flush

private theorem grow_fourth_fifteen_large (x u b : Nat) (hb : b ≤ 1)
    (hl : u = (x+1)/10)
    (he : 15 + 10*(u+1) = x+11+1+b) : False := by omega

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.34.grow_fourth_two_small"
  out.flush

private theorem grow_fourth_two_small (x u b v : Nat)
    (h : GCell 2 2 0 0 x u b v) : x = 0 ∧ u = 0 ∧ b = 0 := by
  obtain ⟨hx,hu,hb,hv,hl,hh,he⟩ := h
  omega

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.35.grow_fourth_two_large"
  out.flush

private theorem grow_fourth_two_large (x u b v : Nat)
    (h : GCell 2 11 1 1 x u b v) :
    (x = 0 ∧ u = 0 ∧ b = 0) ∨
      (x = 9 ∧ u = 1 ∧ b = 1 ∧ v = 1) := by
  obtain ⟨hx,hu,hb,hv,hl,hh,he⟩ := h
  by_cases hb0 : b = 0
  · left
    omega
  · right
    have hb1 : b = 1 := by omega
    omega

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.36.fifth_after_zero_bound"
  out.flush

private theorem fifth_after_zero_bound (out x u b v : Nat)
    (h : GCell out 0 0 0 x u b v) : out ≤ 10 := by
  obtain ⟨hx,hu,hb,hv,hl,hh,he⟩ := h
  omega

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.37.fifth_after_nine"
  out.flush

private theorem fifth_after_nine (out x u v : Nat)
    (h : GCell out 9 1 1 x u 1 v) : out ≤ 9 ∧ x = out+9 := by
  obtain ⟨hx,hu,hb,hv,hl,hh,he⟩ := h
  omega

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.38.current_fifth_small"
  out.flush

private theorem current_fifth_small (r x u b v : Nat)
    (hr0 : 5 ≤ r) (hr1 : r ≤ 8) (hxsmall : x ≤ 10)
    (h : GCell r 2 0 0 x u b v) :
    x = r-2 ∧ u = 0 ∧ b = 0 := by
  obtain ⟨hx,hu,hb,hv,hl,hh,he⟩ := h
  simp only [Nat.add_zero] at hl he
  have hu0 : u = 0 := by
    by_cases hz : u = 0
    · exact hz
    · have hu1 : u = 1 := by omega
      have hx10 : x = 10 := by omega
      have hb1 : b = 1 := by omega
      omega
  have hb0 : b = 0 := by
    by_cases hz : b = 0
    · exact hz
    · have hb1 : b = 1 := by omega
      have hx9 : x = 9 := by omega
      omega
  exact ⟨by omega,hu0,hb0⟩

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.39.fifth_after_zero_cases"
  out.flush

private theorem fifth_after_zero_cases (r x u b v : Nat)
    (hr0 : 5 ≤ r) (hr1 : r ≤ 8)
    (h : GCell (r-2) 0 0 0 x u b v) :
    x = r-2 ∨ x = r+7 := by
  obtain ⟨hx,hu,hb,hv,hl,hh,he⟩ := h
  by_cases hu0 : u = 0
  · left
    omega
  · right
    have hu1 : u = 1 := by omega
    omega

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.40.prefix_53411_inverse"
  out.flush

theorem prefix_53411_inverse (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hp : PrefixFour (nextColumns q L) (nextWidth q L) 5 3 4 11) :
    carry q L = 0 ∧ PrefixFour q L 2 11 11 15 := by
  have hwide := four_prefix_width (nextColumns q L) (nextWidth q L)
    5 3 4 11 (NormalizationBridge.admissible_next q L ha) hp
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
    have cell3 : NGCell 11 1 1 (q 3) (carry q 4) (carry q (L-4)) := by
      simpa only [hidx3, h3, r2.2.1, r2.2.2]
        using actual_ng_cell q L 3 ha hi3 hz
    have r3 := ng_11_1_1 (q 3) (carry q 4) (carry q (L-4)) cell3
    exact ⟨hz,hfour,r0.1,r1.1,r2.1,r3.1⟩
  · have hg := bit_one (carry q L) hb hz
    obtain ⟨hq0,hc1⟩ := grow_outer_5 (q 0) (carry q 1) (carry q (L-1))
      (by simpa only [h0] using actual_outer_cell q L ha hg)
    have he1 := next_column_overflow_interior q L 1 (by decide) hi1 ha.2.2.2.1 hg
    have hl2 : carry q 2 = (q 1 + carry q 1)/10 := rfl
    exact False.elim (grow_second_three_false (q 1) (carry q 2) (carry q (L-1))
      (by simpa only [hc1] using hl2)
      (by simpa only [hsum1,hg,h1,hq0,hc1] using he1))

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.41.prefix_2111115_inverse"
  out.flush

theorem prefix_2111115_inverse (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hp : PrefixFour (nextColumns q L) (nextWidth q L) 2 11 11 15) :
    carry q L = 0 ∧ PrefixFour q L 1 5 15 17 := by
  have hwide := four_prefix_width (nextColumns q L) (nextWidth q L)
    2 11 11 15 (NormalizationBridge.admissible_next q L ha) hp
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
    have cell3 : NGCell 15 1 1 (q 3) (carry q 4) (carry q (L-4)) := by
      simpa only [hidx3, h3, r2.2.1, r2.2.2]
        using actual_ng_cell q L 3 ha hi3 hz
    have r3 := ng_15_1_1 (q 3) (carry q 4) (carry q (L-4)) cell3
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
      exact False.elim (grow_fourth_fifteen_small (q 3) (carry q 4) (carry q (L-3)) hb3
        (by simpa only [hc3,Nat.add_zero] using hl4)
        (by simpa only [hsum3,h3,hq2,hc3,hb2] using he3))
    · obtain ⟨hq2,hc3,hb2⟩ := hlarge
      exact False.elim (grow_fourth_fifteen_large (q 3) (carry q 4) (carry q (L-3)) hb3
        (by simpa only [hc3] using hl4)
        (by simpa only [hsum3,h3,hq2,hc3,hb2] using he3))

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.42.canonical_pullback"
  out.flush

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

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.43.numeric_three_step_no_53411"
  out.flush

private theorem numeric_three_step_no_53411
    (n : Nat) (hn : 0 < n) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n 3) d L) :
    ¬ PrefixFour (columnSum d L) L 5 3 4 11 := by
  intro hp
  obtain ⟨e0,W0,hcan0⟩ := canonical_exists n hn
  obtain ⟨e1,W1,hcan1⟩ := canonical_exists (orbit n 1) (orbit_positive n hn 1)
  obtain ⟨e2,W2,hcan2⟩ := canonical_exists (orbit n 2) (orbit_positive n hn 2)
  have h2 := canonical_pullback 5 3 4 11 2 11 11 15 prefix_53411_inverse
    (orbit n 2) e2 d W2 L hcan2 hd hp
  have h1 := canonical_pullback 2 11 11 15 1 5 15 17 prefix_2111115_inverse
    (orbit n 1) e1 e2 W1 W2 hcan1 hcan2 h2
  obtain ⟨hW,hzero,hfirst,hsecond,_hfourth⟩ := h1
  have hsupport := canonical_output_support n e0 e1 W0 W1
    hcan0 hcan1 (by omega) hzero
  rw [hfirst,hsecond] at hsupport
  exact not_support_five_fifteen hsupport

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.44.numeric_after_three_no_53411"
  out.flush

theorem numeric_after_three_no_53411
    (n t : Nat) (hn : 0 < n) (ht : 3 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) :
    ¬ PrefixFour (columnSum d L) L 5 3 4 11 := by
  have hs : t-3+3 = t := by omega
  have he := LychrelCertificates.orbit_add n (t-3) 3
  rw [hs] at he
  have hcan : Canonical (orbit (orbit n (t-3)) 3) d L := by
    rw [← he]
    exact hd
  exact numeric_three_step_no_53411 (orbit n (t-3))
    (orbit_positive n hn _) d L hcan

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.45.nongrowing_10692_inverse"
  out.flush

private theorem nongrowing_10692_inverse (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hp : PrefixFour (nextColumns q L) (nextWidth q L) 10 6 9 2)
    (hz : carry q L = 0) :
    PrefixFour q L 5 3 4 11 := by
  have hwide := four_prefix_width (nextColumns q L) (nextWidth q L)
    10 6 9 2 (NormalizationBridge.admissible_next q L ha) hp
    (by decide) (by decide) (by decide)
  have hL := input_six L (nextWidth q L) hwide (next_width_le_succ q L)
  have hfour : 4 ≤ L := Nat.le_trans (by decide : 4 ≤ 6) hL
  have hi1 : 1 < L := Nat.lt_of_lt_of_le (by decide : 1 < 6) hL
  have hi2 : 2 < L := Nat.lt_of_lt_of_le (by decide : 2 < 6) hL
  have hi3 : 3 < L := Nat.lt_of_lt_of_le (by decide : 3 < 6) hL
  obtain ⟨hidx1,hidx2,hidx3,hsum1,hsum2,hsum3⟩ := mirror_indices L hL
  obtain ⟨_hN,h0,h1,h2,h3⟩ := hp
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
  have cell3 : NGCell 2 0 1 (q 3) (carry q 4) (carry q (L-4)) := by
    simpa only [hidx3, h3, r2.2.1, r2.2.2]
      using actual_ng_cell q L 3 ha hi3 hz
  have r3 := ng_2_0_1 (q 3) (carry q 4) (carry q (L-4)) cell3
  exact ⟨hfour,r0.1,r1.1,r2.1,r3.1⟩

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.46.growing_10692_coordinates"
  out.flush

private theorem growing_10692_coordinates (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 5 ≤ L) (hg : carry q L = 1)
    (h0 : nextColumns q L 0 = 10) (h1 : nextColumns q L 1 = 6)
    (h2 : nextColumns q L 2 = 9) (h3 : nextColumns q L 3 = 2) :
    q 0 = 9 ∧ q 1 = 16 ∧
      ((q 2 = 2 ∧ q 3 = 0 ∧ carry q 4 = 0 ∧ carry q (L-3) = 0) ∨
       (q 2 = 11 ∧ q 3 = 0 ∧ carry q 4 = 0 ∧ carry q (L-3) = 0) ∨
       (q 2 = 11 ∧ q 3 = 9 ∧ carry q 4 = 1 ∧
        carry q (L-3) = 1 ∧ carry q (L-4) = 1)) := by
  have hi1 : 1 < L := by omega
  have hi2 : 2 < L := by omega
  have hi3 : 3 < L := by omega
  have hidx1 : L-1-1 = L-2 := by omega
  have hidx2 : L-1-2 = L-3 := by omega
  have hidx3 : L-1-3 = L-4 := by omega
  have hsum1 : L-1+1 = L := by omega
  have hsum2 : L-2+1 = L-1 := by omega
  have hsum3 : L-3+1 = L-2 := by omega
  obtain ⟨hq0,hc1,hb1⟩ := grow_outer_10 (q 0) (carry q 1) (carry q (L-1))
    (by simpa only [h0] using actual_outer_cell q L ha hg)
  have cell1 : GCell 6 9 0 1 (q 1) (carry q 2) 1 (carry q (L-2)) := by
    simpa only [hidx1,hsum1,hg,h1,hq0,hc1,hb1]
      using actual_g_cell q L 1 ha (by decide) hi1 hg
  obtain ⟨hq1,hc2⟩ := grow_second_6 (q 1) (carry q 2) (carry q (L-2)) cell1
  have cell2 : GCell 9 16 1 1 (q 2) (carry q 3)
      (carry q (L-2)) (carry q (L-3)) := by
    simpa only [hidx2,hsum2,h2,hq1,hc2,hb1]
      using actual_g_cell q L 2 ha (by decide) hi2 hg
  refine ⟨hq0,hq1,?_⟩
  rcases grow_third_9 (q 2) (carry q 3) (carry q (L-2)) (carry q (L-3)) cell2 with
      ⟨hq2,hc3,hb2⟩ | ⟨hq2,hc3,hb2⟩
  · have cell3 : GCell 2 2 0 0 (q 3) (carry q 4)
        (carry q (L-3)) (carry q (L-4)) := by
      simpa only [hidx3,hsum3,h3,hq2,hc3,hb2]
        using actual_g_cell q L 3 ha (by decide) hi3 hg
    obtain ⟨hq3,hc4,hb3⟩ := grow_fourth_two_small
      (q 3) (carry q 4) (carry q (L-3)) (carry q (L-4)) cell3
    exact Or.inl ⟨hq2,hq3,hc4,hb3⟩
  · have cell3 : GCell 2 11 1 1 (q 3) (carry q 4)
        (carry q (L-3)) (carry q (L-4)) := by
      simpa only [hidx3,hsum3,h3,hq2,hc3,hb2]
        using actual_g_cell q L 3 ha (by decide) hi3 hg
    rcases grow_fourth_two_large (q 3) (carry q 4)
        (carry q (L-3)) (carry q (L-4)) cell3 with
        ⟨hq3,hc4,hb3⟩ | ⟨hq3,hc4,hb3,hb4⟩
    · exact Or.inr (Or.inl ⟨hq2,hq3,hc4,hb3⟩)
    · exact Or.inr (Or.inr ⟨hq2,hq3,hc4,hb3,hb4⟩)

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.47.next_agrees"
  out.flush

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

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.48.coordinates_five"
  out.flush

private theorem coordinates_five (q : Nat → Nat) (a b c d e : Nat)
    (h : [q 0,q 1,q 2,q 3,q 4] = [a,b,c,d,e]) :
    q 0 = a ∧ q 1 = b ∧ q 2 = c ∧ q 3 = d ∧ q 4 = e := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa using congrArg (fun xs : List Nat => xs[0]!) h
  · simpa using congrArg (fun xs : List Nat => xs[1]!) h
  · simpa using congrArg (fun xs : List Nat => xs[2]!) h
  · simpa using congrArg (fun xs : List Nat => xs[3]!) h
  · simpa using congrArg (fun xs : List Nat => xs[4]!) h

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.49.FifthHistory"
  out.flush

/-- Exact SAME incoming rows; this relation makes no future claim. -/
def FifthHistory (a e : Nat → Nat) (V W L r : Nat) : Prop :=
  5 ≤ V ∧ 6 ≤ W ∧ W = V+1 ∧ L = W+1 ∧
  P196.Direct196Nongrowth.Prefix1715SamePredecessor.Incoming
    (columnSum e W) W L 11 ∧
  [columnSum e W 0,columnSum e W 1,columnSum e W 2,
    columnSum e W 3,columnSum e W 4] = [10,6,9,2,r-2] ∧
  carry (columnSum a V) V = 1 ∧
  carry (columnSum e W) 5 = 0 ∧ carry (columnSum e W) (W-4) = 0 ∧
  [columnSum a V 0,columnSum a V 1,columnSum a V 2,
    columnSum a V 3,columnSum a V 4] ∈
      [[9,16,2,0,r-2],[9,16,2,0,r+7],
       [9,16,11,0,r-2],[9,16,11,0,r+7],[9,16,11,9,r+7]]

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.50.numeric_after_five"
  out.flush

theorem numeric_after_five
    (n t : Nat) (hn : 0 < n) (ht : 5 ≤ t)
    (a e d : Nat → Nat) (V W L r : Nat)
    (ha : Canonical (orbit n (t-2)) a V)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L)
    (hL : 6 ≤ L) (hr0 : 5 ≤ r) (hr1 : r ≤ 8)
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4] = [1,7,15,11,r]) :
    FifthHistory a e V W L r := by
  obtain ⟨hd0,hd1,hd2,hd3,hd4⟩ := coordinates_five (columnSum d L)
    1 7 15 11 r hcurrent
  let q := columnSum e W
  let p := columnSum a V
  have hinc : P196.Direct196Nongrowth.Prefix1715SamePredecessor.Incoming q W L 11 := by
    simpa only [hd3] using
      P196.Direct196Nongrowth.Prefix1715SamePredecessor.numeric_after_five
        n t hn ht e d W L he hd (by omega) hd0 hd1 hd2 (by omega)
  obtain ⟨hW4,hLW,hgE,he0,he1,he2,he3add,hcE1,hcE2,hcE3,hcE4,
    hbE1,hbE2,hbE3⟩ := hinc
  have he3 : q 3 = 2 := by omega
  have hwide : 7 ≤ L :=
    four_prefix_width (columnSum d L) L 1 7 15 11
      (NormalizationBridge.canonical_admissible (orbit n t) d L hd)
      ⟨by omega,hd0,hd1,hd2,hd3⟩ (by decide) (by decide) (by decide)
  have hW6 : 6 ≤ W := by omega
  have hshiftE : t-1+1 = t := by omega
  have hstepE : step (orbit n (t-1)) = orbit n t := by
    change orbit n (t-1+1) = orbit n t
    rw [hshiftE]
  have hdStep : Canonical (step (orbit n (t-1))) d L := by
    rw [hstepE]
    exact hd
  obtain ⟨hnextE,hcolsE⟩ := next_agrees (orbit n (t-1)) e d W L he hdStep
  have hshiftA : t-2+1 = t-1 := by omega
  have hstepA : step (orbit n (t-2)) = orbit n (t-1) := by
    change orbit n (t-2+1) = orbit n (t-1)
    rw [hshiftA]
  have heStep : Canonical (step (orbit n (t-2))) e W := by
    rw [hstepA]
    exact he
  obtain ⟨hnextA,hcolsA⟩ := next_agrees (orbit n (t-2)) a e V W ha heStep
  have hV5 : 5 ≤ V := by
    have hmax := next_width_le_succ p V
    change nextWidth p V = W at hnextA
    omega
  have hadmE : Admissible W q :=
    NormalizationBridge.canonical_admissible (orbit n (t-1)) e W he
  have hadmA : Admissible V p :=
    NormalizationBridge.canonical_admissible (orbit n (t-2)) a V ha
  have hpraw : PrefixFour (nextColumns p V) (nextWidth p V) 10 6 9 2 := by
    refine ⟨by change 4 ≤ nextWidth (columnSum a V) V; rw [hnextA]; exact hW4,?_,?_,?_,?_⟩
    · exact (hcolsA 0 (by omega)).trans he0
    · exact (hcolsA 1 (by omega)).trans he1
    · exact (hcolsA 2 (by omega)).trans he2
    · exact (hcolsA 3 (by omega)).trans he3
  have hgA : carry p V = 1 := by
    have hb := carry_bounded p V hadmA.2.2.1 V (Nat.le_refl V)
    by_cases hz : carry p V = 0
    · have hbad := nongrowing_10692_inverse p V hadmA hpraw hz
      exact False.elim
        ((numeric_after_three_no_53411 n (t-2) hn (by omega) a V ha) hbad)
    · omega
  have hWV : W = V+1 := by
    have hw : nextWidth p V = V+1 := by
      simp only [nextWidth, hgA, Nat.one_ne_zero, if_false]
    exact hnextA.symm.trans hw
  obtain ⟨hp0,hp1,hbranches⟩ := growing_10692_coordinates p V hadmA hV5 hgA
    ((hcolsA 0 (by omega)).trans he0)
    ((hcolsA 1 (by omega)).trans he1)
    ((hcolsA 2 (by omega)).trans he2)
    ((hcolsA 3 (by omega)).trans he3)
  have hidxE : W-1-4 = W-5 := by omega
  have hsumE : W-4+1 = W-3 := by omega
  have houtE4 : nextColumns q W 4 = r :=
    (hcolsE 4 (by omega)).trans hd4
  have hcellE : GCell r 2 0 0 (q 4) (carry q 5)
      (carry q (W-4)) (carry q (W-5)) := by
    simpa only [hidxE,hsumE,houtE4,he3,hcE4,hbE3]
      using actual_g_cell q W 4 hadmE (by decide) (by omega) hgE
  have hidxA : V-1-4 = V-5 := by omega
  have hsumA : V-4+1 = V-3 := by omega
  have houtA4 : nextColumns p V 4 = q 4 := hcolsA 4 (by omega)
  have hcellA : GCell (q 4) (p 3) (carry p 4) (carry p (V-3))
      (p 4) (carry p 5) (carry p (V-4)) (carry p (V-5)) := by
    simpa only [hidxA,hsumA,houtA4]
      using actual_g_cell p V 4 hadmA (by decide) (by omega) hgA
  have hfifth :
      q 4 = r-2 ∧ carry q 5 = 0 ∧ carry q (W-4) = 0 ∧
      [p 0,p 1,p 2,p 3,p 4] ∈
        [[9,16,2,0,r-2],[9,16,2,0,r+7],
         [9,16,11,0,r-2],[9,16,11,0,r+7],[9,16,11,9,r+7]] := by
    rcases hbranches with
        ⟨hp2,hp3,hc4,hb3⟩ | ⟨hp2,hp3,hc4,hb3⟩ | ⟨hp2,hp3,hc4,hb3,hb4⟩
    · have hc : GCell (q 4) 0 0 0 (p 4) (carry p 5)
          (carry p (V-4)) (carry p (V-5)) := by
        simpa only [hp3,hc4,hb3] using hcellA
      have hbound := fifth_after_zero_bound (q 4) (p 4) (carry p 5)
        (carry p (V-4)) (carry p (V-5)) hc
      obtain ⟨he4,hc5,hb4⟩ := current_fifth_small r (q 4) (carry q 5)
        (carry q (W-4)) (carry q (W-5)) hr0 hr1 hbound hcellE
      refine ⟨he4,hc5,hb4,?_⟩
      rw [he4] at hc
      rcases fifth_after_zero_cases r (p 4) (carry p 5)
          (carry p (V-4)) (carry p (V-5)) hr0 hr1 hc with hp4 | hp4
      · simp [hp0,hp1,hp2,hp3,hp4]
      · simp [hp0,hp1,hp2,hp3,hp4]
    · have hc : GCell (q 4) 0 0 0 (p 4) (carry p 5)
          (carry p (V-4)) (carry p (V-5)) := by
        simpa only [hp3,hc4,hb3] using hcellA
      have hbound := fifth_after_zero_bound (q 4) (p 4) (carry p 5)
        (carry p (V-4)) (carry p (V-5)) hc
      obtain ⟨he4,hc5,hb4⟩ := current_fifth_small r (q 4) (carry q 5)
        (carry q (W-4)) (carry q (W-5)) hr0 hr1 hbound hcellE
      refine ⟨he4,hc5,hb4,?_⟩
      rw [he4] at hc
      rcases fifth_after_zero_cases r (p 4) (carry p 5)
          (carry p (V-4)) (carry p (V-5)) hr0 hr1 hc with hp4 | hp4
      · simp [hp0,hp1,hp2,hp3,hp4]
      · simp [hp0,hp1,hp2,hp3,hp4]
    · have hc : GCell (q 4) 9 1 1 (p 4) (carry p 5) 1
          (carry p (V-5)) := by
        simpa only [hp3,hc4,hb3,hb4] using hcellA
      obtain ⟨hbound,hp4add⟩ := fifth_after_nine (q 4) (p 4) (carry p 5)
        (carry p (V-5)) hc
      obtain ⟨he4,hc5,hb4E⟩ := current_fifth_small r (q 4) (carry q 5)
        (carry q (W-4)) (carry q (W-5)) hr0 hr1 (by omega) hcellE
      have hp4 : p 4 = r+7 := by omega
      refine ⟨he4,hc5,hb4E,?_⟩
      simp [hp0,hp1,hp2,hp3,hp4]
  obtain ⟨he4,hcE5,hbE4,hcases⟩ := hfifth
  refine ⟨hV5,hW6,hWV,hLW,?_,?_,hgA,hcE5,hbE4,hcases⟩
  · exact ⟨hW4,hLW,hgE,he0,he1,he2,he3add,hcE1,hcE2,hcE3,hcE4,
      hbE1,hbE2,hbE3⟩
  · change [q 0,q 1,q 2,q 3,q 4] = [10,6,9,2,r-2]
    simp only [he0,he1,he2,he3,he4]

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.51.numeric_after_five_exists"
  out.flush

theorem numeric_after_five_exists
    (n t : Nat) (hn : 0 < n) (ht : 5 ≤ t)
    (d : Nat → Nat) (L r : Nat)
    (hd : Canonical (orbit n t) d L)
    (hL : 6 ≤ L) (hr0 : 5 ≤ r) (hr1 : r ≤ 8)
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4] = [1,7,15,11,r]) :
    ∃ (a e : Nat → Nat) (V W : Nat),
      Canonical (orbit n (t-2)) a V ∧ Canonical (orbit n (t-1)) e W ∧
      FifthHistory a e V W L r := by
  obtain ⟨a,V,ha⟩ := canonical_exists (orbit n (t-2)) (orbit_positive n hn (t-2))
  obtain ⟨e,W,he⟩ := canonical_exists (orbit n (t-1)) (orbit_positive n hn (t-1))
  exact ⟨a,e,V,W,ha,he,numeric_after_five n t hn ht a e d V W L r
    ha he hd hL hr0 hr1 hcurrent⟩

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.52.actual196_history"
  out.flush

theorem actual196_history
    (t : Nat) (a e d : Nat → Nat) (V W L r : Nat)
    (ha : Canonical (orbit 196 (t-2)) a V)
    (he : Canonical (orbit 196 (t-1)) e W)
    (hd : Canonical (orbit 196 t) d L)
    (hL : 6 ≤ L) (hr0 : 5 ≤ r) (hr1 : r ≤ 8)
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4] = [1,7,15,11,r]) :
    FifthHistory a e V W L r := by
  by_cases ht : 5 ≤ t
  · exact numeric_after_five 196 t (by decide) ht a e d V W L r
      ha he hd hL hr0 hr1 hcurrent
  · have h0 := (coordinates_five (columnSum d L) 1 7 15 11 r hcurrent).1
    exact False.elim
      ((P196.Direct196Nongrowth.Prefix17159AfterFive.actual196_before_five_outer_ne_one
        t (by omega) d L hd) h0)

#print axioms prefix_53411_inverse
#print axioms prefix_2111115_inverse
#print axioms numeric_after_three_no_53411
#print axioms numeric_after_five
#print axioms numeric_after_five_exists
#print axioms actual196_history

/-! New boundary cases only. All preceding declarations remain byte-identical. -/
#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.53.boundary_current_fifth_small"
  out.flush

private theorem boundary_current_fifth_small (r x u b v : Nat)
    (hBoundary : r = 4 ∨ r = 9) (hxsmall : x ≤ 10)
    (h : GCell r 2 0 0 x u b v) :
    x = r-2 ∧ u = 0 ∧ b = 0 := by
  obtain ⟨hx,hu,hb,hv,hl,hh,he⟩ := h
  simp only [Nat.add_zero] at hl he
  have huCases : u = 0 ∨ u = 1 := by omega
  have hbCases : b = 0 ∨ b = 1 := by omega
  rcases hBoundary with rfl | rfl <;>
    rcases huCases with rfl | rfl <;>
    rcases hbCases with rfl | rfl <;> omega

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.54.boundary_fifth_after_zero_cases"
  out.flush

private theorem boundary_fifth_after_zero_cases (r x u b v : Nat)
    (hBoundary : r = 4 ∨ r = 9)
    (h : GCell (r-2) 0 0 0 x u b v) :
    x = r-2 ∨ x = r+7 := by
  obtain ⟨hx,hu,hb,hv,hl,hh,he⟩ := h
  simp only [Nat.add_zero] at hl he
  have huCases : u = 0 ∨ u = 1 := by omega
  have hbCases : b = 0 ∨ b = 1 := by omega
  rcases hBoundary with rfl | rfl <;>
    rcases huCases with rfl | rfl <;>
    rcases hbCases with rfl | rfl <;> omega

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "direct386.fifth.55.numeric_after_five_four_or_nine"
  out.flush

theorem numeric_after_five_four_or_nine
    (n t : Nat) (hn : 0 < n) (ht : 5 ≤ t)
    (a e d : Nat → Nat) (V W L r : Nat)
    (ha : Canonical (orbit n (t-2)) a V)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L)
    (hL : 6 ≤ L) (hBoundary : r = 4 ∨ r = 9)
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4] = [1,7,15,11,r]) :
    FifthHistory a e V W L r := by
  obtain ⟨hd0,hd1,hd2,hd3,hd4⟩ := coordinates_five (columnSum d L)
    1 7 15 11 r hcurrent
  let q := columnSum e W
  let p := columnSum a V
  have hinc : P196.Direct196Nongrowth.Prefix1715SamePredecessor.Incoming q W L 11 := by
    simpa only [hd3] using
      P196.Direct196Nongrowth.Prefix1715SamePredecessor.numeric_after_five
        n t hn ht e d W L he hd (by omega) hd0 hd1 hd2 (by omega)
  obtain ⟨hW4,hLW,hgE,he0,he1,he2,he3add,hcE1,hcE2,hcE3,hcE4,
    hbE1,hbE2,hbE3⟩ := hinc
  have he3 : q 3 = 2 := by omega
  have hwide : 7 ≤ L :=
    four_prefix_width (columnSum d L) L 1 7 15 11
      (NormalizationBridge.canonical_admissible (orbit n t) d L hd)
      ⟨by omega,hd0,hd1,hd2,hd3⟩ (by decide) (by decide) (by decide)
  have hW6 : 6 ≤ W := by omega
  have hshiftE : t-1+1 = t := by omega
  have hstepE : step (orbit n (t-1)) = orbit n t := by
    change orbit n (t-1+1) = orbit n t
    rw [hshiftE]
  have hdStep : Canonical (step (orbit n (t-1))) d L := by
    rw [hstepE]
    exact hd
  obtain ⟨hnextE,hcolsE⟩ := next_agrees (orbit n (t-1)) e d W L he hdStep
  have hshiftA : t-2+1 = t-1 := by omega
  have hstepA : step (orbit n (t-2)) = orbit n (t-1) := by
    change orbit n (t-2+1) = orbit n (t-1)
    rw [hshiftA]
  have heStep : Canonical (step (orbit n (t-2))) e W := by
    rw [hstepA]
    exact he
  obtain ⟨hnextA,hcolsA⟩ := next_agrees (orbit n (t-2)) a e V W ha heStep
  have hV5 : 5 ≤ V := by
    have hmax := next_width_le_succ p V
    change nextWidth p V = W at hnextA
    omega
  have hadmE : Admissible W q :=
    NormalizationBridge.canonical_admissible (orbit n (t-1)) e W he
  have hadmA : Admissible V p :=
    NormalizationBridge.canonical_admissible (orbit n (t-2)) a V ha
  have hpraw : PrefixFour (nextColumns p V) (nextWidth p V) 10 6 9 2 := by
    refine ⟨by change 4 ≤ nextWidth (columnSum a V) V; rw [hnextA]; exact hW4,?_,?_,?_,?_⟩
    · exact (hcolsA 0 (by omega)).trans he0
    · exact (hcolsA 1 (by omega)).trans he1
    · exact (hcolsA 2 (by omega)).trans he2
    · exact (hcolsA 3 (by omega)).trans he3
  have hgA : carry p V = 1 := by
    have hb := carry_bounded p V hadmA.2.2.1 V (Nat.le_refl V)
    by_cases hz : carry p V = 0
    · have hbad := nongrowing_10692_inverse p V hadmA hpraw hz
      exact False.elim
        ((numeric_after_three_no_53411 n (t-2) hn (by omega) a V ha) hbad)
    · omega
  have hWV : W = V+1 := by
    have hw : nextWidth p V = V+1 := by
      simp only [nextWidth, hgA, Nat.one_ne_zero, if_false]
    exact hnextA.symm.trans hw
  obtain ⟨hp0,hp1,hbranches⟩ := growing_10692_coordinates p V hadmA hV5 hgA
    ((hcolsA 0 (by omega)).trans he0)
    ((hcolsA 1 (by omega)).trans he1)
    ((hcolsA 2 (by omega)).trans he2)
    ((hcolsA 3 (by omega)).trans he3)
  have hidxE : W-1-4 = W-5 := by omega
  have hsumE : W-4+1 = W-3 := by omega
  have houtE4 : nextColumns q W 4 = r :=
    (hcolsE 4 (by omega)).trans hd4
  have hcellE : GCell r 2 0 0 (q 4) (carry q 5)
      (carry q (W-4)) (carry q (W-5)) := by
    simpa only [hidxE,hsumE,houtE4,he3,hcE4,hbE3]
      using actual_g_cell q W 4 hadmE (by decide) (by omega) hgE
  have hidxA : V-1-4 = V-5 := by omega
  have hsumA : V-4+1 = V-3 := by omega
  have houtA4 : nextColumns p V 4 = q 4 := hcolsA 4 (by omega)
  have hcellA : GCell (q 4) (p 3) (carry p 4) (carry p (V-3))
      (p 4) (carry p 5) (carry p (V-4)) (carry p (V-5)) := by
    simpa only [hidxA,hsumA,houtA4]
      using actual_g_cell p V 4 hadmA (by decide) (by omega) hgA
  have hfifth :
      q 4 = r-2 ∧ carry q 5 = 0 ∧ carry q (W-4) = 0 ∧
      [p 0,p 1,p 2,p 3,p 4] ∈
        [[9,16,2,0,r-2],[9,16,2,0,r+7],
         [9,16,11,0,r-2],[9,16,11,0,r+7],[9,16,11,9,r+7]] := by
    rcases hbranches with
        ⟨hp2,hp3,hc4,hb3⟩ | ⟨hp2,hp3,hc4,hb3⟩ | ⟨hp2,hp3,hc4,hb3,hb4⟩
    · have hc : GCell (q 4) 0 0 0 (p 4) (carry p 5)
          (carry p (V-4)) (carry p (V-5)) := by
        simpa only [hp3,hc4,hb3] using hcellA
      have hbound := fifth_after_zero_bound (q 4) (p 4) (carry p 5)
        (carry p (V-4)) (carry p (V-5)) hc
      obtain ⟨he4,hc5,hb4⟩ := boundary_current_fifth_small r (q 4) (carry q 5)
        (carry q (W-4)) (carry q (W-5)) hBoundary hbound hcellE
      refine ⟨he4,hc5,hb4,?_⟩
      rw [he4] at hc
      rcases boundary_fifth_after_zero_cases r (p 4) (carry p 5)
          (carry p (V-4)) (carry p (V-5)) hBoundary hc with hp4 | hp4
      · simp [hp0,hp1,hp2,hp3,hp4]
      · simp [hp0,hp1,hp2,hp3,hp4]
    · have hc : GCell (q 4) 0 0 0 (p 4) (carry p 5)
          (carry p (V-4)) (carry p (V-5)) := by
        simpa only [hp3,hc4,hb3] using hcellA
      have hbound := fifth_after_zero_bound (q 4) (p 4) (carry p 5)
        (carry p (V-4)) (carry p (V-5)) hc
      obtain ⟨he4,hc5,hb4⟩ := boundary_current_fifth_small r (q 4) (carry q 5)
        (carry q (W-4)) (carry q (W-5)) hBoundary hbound hcellE
      refine ⟨he4,hc5,hb4,?_⟩
      rw [he4] at hc
      rcases boundary_fifth_after_zero_cases r (p 4) (carry p 5)
          (carry p (V-4)) (carry p (V-5)) hBoundary hc with hp4 | hp4
      · simp [hp0,hp1,hp2,hp3,hp4]
      · simp [hp0,hp1,hp2,hp3,hp4]
    · have hc : GCell (q 4) 9 1 1 (p 4) (carry p 5) 1
          (carry p (V-5)) := by
        simpa only [hp3,hc4,hb3,hb4] using hcellA
      obtain ⟨hbound,hp4add⟩ := fifth_after_nine (q 4) (p 4) (carry p 5)
        (carry p (V-5)) hc
      obtain ⟨he4,hc5,hb4E⟩ := boundary_current_fifth_small r (q 4) (carry q 5)
        (carry q (W-4)) (carry q (W-5)) hBoundary (by omega) hcellE
      have hp4 : p 4 = r+7 := by omega
      refine ⟨he4,hc5,hb4E,?_⟩
      simp [hp0,hp1,hp2,hp3,hp4]
  obtain ⟨he4,hcE5,hbE4,hcases⟩ := hfifth
  refine ⟨hV5,hW6,hWV,hLW,?_,?_,hgA,hcE5,hbE4,hcases⟩
  · exact ⟨hW4,hLW,hgE,he0,he1,he2,he3add,hcE1,hcE2,hcE3,hcE4,
      hbE1,hbE2,hbE3⟩
  · change [q 0,q 1,q 2,q 3,q 4] = [10,6,9,2,r-2]
    simp only [he0,he1,he2,he3,he4]

#print axioms numeric_after_five_four_or_nine

end P196.Direct196Nongrowth.ElevenFifthSamePredecessors
