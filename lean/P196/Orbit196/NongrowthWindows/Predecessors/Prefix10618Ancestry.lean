import P196.Orbit196.NongrowthWindows.Predecessors.OuterOneSupport

/-!
A bounded-fourth strengthening of the accepted 10618 ancestry cases.
The actual carry-cell definitions, extraction lemmas, fixed scalar helpers and
first-three-coordinate proofs are copied unchanged from accepted Remaining13:
source5c24158d39273ad61af04fb972f54e3c7374353b, acceptancecbb748ddd5e4d6db6839b39d929f3121dc3b5a24.
Those helpers were private there; this file does not claim new credit for them.
The new content is the three bounded fourth-coordinate pullbacks and their
composition on one positive ordinary orbit. No inverse census is assumed.
Complete excluded-source candidate: UNCOMPILED until native verification.
-/
namespace P196.Direct196Nongrowth.Prefix10618Ancestry
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
open P196.Direct196Nongrowth.OuterOneSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def PrefixFourLE (q : Nat → Nat) (L a b c bound : Nat) : Prop :=
  4 ≤ L ∧ q 0 = a ∧ q 1 = b ∧ q 2 = c ∧ q 3 ≤ bound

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

private theorem ng_10_0_0 (x u v : Nat)
    (h : NGCell 10 0 0 x u v) :
    x = 5 ∧ u = 0 ∧ v = 0 := by
  rcases h with ⟨hx, hu, hv, huq, hbq, he⟩
  omega

private theorem ng_6_0_0 (x u v : Nat)
    (h : NGCell 6 0 0 x u v) :
    x = 3 ∧ u = 0 ∧ v = 0 := by
  rcases h with ⟨hx, hu, hv, huq, hbq, he⟩
  omega

private theorem ng_18_0_0 (x u v : Nat)
    (h : NGCell 18 0 0 x u v) :
    x = 9 ∧ u = 0 ∧ v = 0 := by
  rcases h with ⟨hx, hu, hv, huq, hbq, he⟩
  omega

private theorem ng_5_0_0 (x u v : Nat)
    (h : NGCell 5 0 0 x u v) :
    x = 2 ∧ u = 0 ∧ v = 1 := by
  rcases h with ⟨hx, hu, hv, huq, hbq, he⟩
  omega

private theorem ng_3_0_1 (x u v : Nat)
    (h : NGCell 3 0 1 x u v) :
    x = 11 ∧ u = 1 ∧ v = 1 := by
  rcases h with ⟨hx, hu, hv, huq, hbq, he⟩
  omega

private theorem ng_9_1_1 (x u v : Nat)
    (h : NGCell 9 1 1 x u v) :
    x = 14 ∧ u = 1 ∧ v = 0 := by
  rcases h with ⟨hx, hu, hv, huq, hbq, he⟩
  omega

private theorem ng_2_0_0 (x u v : Nat)
    (h : NGCell 2 0 0 x u v) :
    x = 1 ∧ u = 0 ∧ v = 0 := by
  rcases h with ⟨hx, hu, hv, huq, hbq, he⟩
  omega

private theorem ng_11_0_0 (x u v : Nat)
    (h : NGCell 11 0 0 x u v) :
    x = 5 ∧ u = 0 ∧ v = 1 := by
  rcases h with ⟨hx, hu, hv, huq, hbq, he⟩
  omega

private theorem ng_14_0_1 (x u v : Nat)
    (h : NGCell 14 0 1 x u v) :
    x = 17 ∧ u = 1 ∧ v = 0 := by
  rcases h with ⟨hx, hu, hv, huq, hbq, he⟩
  omega

private theorem one_of_bounded_ne_zero (c : Nat) (hb : c ≤ 1) (hz : c ≠ 0) :
    c = 1 := by
  omega

private theorem outer_10 (x u b : Nat) (h : OuterCell 10 x u b) :
    x = 9 ∧ u = 0 ∧ b = 1 := by
  rcases h with ⟨hx, hu, hb, huq, hbq, he⟩
  omega

private theorem outer_5 (x u b : Nat) (h : OuterCell 5 x u b) :
    x = 14 ∧ u = 1 := by
  rcases h with ⟨hx, hu, hb, huq, hbq, he⟩
  omega

private theorem outer_2 (x u b : Nat) (h : OuterCell 2 x u b) :
    x = 11 ∧ u = 1 := by
  rcases h with ⟨hx, hu, hb, huq, hbq, he⟩
  omega

private theorem g_6_9_0_1_b1 (x u v : Nat) (h : GCell 6 9 0 1 x u 1 v) :
    x = 16 ∧ u = 1 := by
  rcases h with ⟨hx, hu, hb, hv, huq, hbq, he⟩
  omega

private theorem g_18_16_1_1_false (x u b v : Nat) (h : GCell 18 16 1 1 x u b v) :
    False := by
  rcases h with ⟨hx, hu, hb, hv, huq, hbq, he⟩
  omega

private theorem g_3_14_1_1_false (x u b v : Nat) (h : GCell 3 14 1 1 x u b v) :
    False := by
  rcases h with ⟨hx, hu, hb, hv, huq, hbq, he⟩
  omega

private theorem g_11_11_1_1 (x u b v : Nat) (h : GCell 11 11 1 1 x u b v) :
    x = 18 ∧ u = 1 ∧ b = 1 := by
  rcases h with ⟨hx, hu, hb, hv, huq, hbq, he⟩
  omega

private theorem g_14_18_1_1 (x u b v : Nat) (h : GCell 14 18 1 1 x u b v) :
    (x = 5 ∧ u = 0 ∧ b = 0) ∨ (x = 14 ∧ u = 1 ∧ b = 1) := by
  rcases h with ⟨hx, hu, hb, hv, huq, hbq, he⟩
  by_cases hb0 : b = 0
  · left
    have hsmall : x + v < 10 := by omega
    have hu0 : u = 0 := by omega
    exact ⟨by omega, hu0, hb0⟩
  · right
    have hb1 : b = 1 := by omega
    have hlarge : 10 ≤ x + v := by omega
    have hu1 : u = 1 := by omega
    exact ⟨by omega, hu1, hb1⟩

private theorem three_10618_coordinates (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hp : Prefix (nextColumns q L) (nextWidth q L) 10 6 18) :
    carry q L = 0 ∧ q 0 = 5 ∧ q 1 = 3 ∧ q 2 = 9 ∧
      carry q 3 = 0 ∧ carry q (L-3) = 0 := by
  have hL := input_width_ge_four q L 10 6 18 ha hp (by decide) (by decide)
  have hi1 : 1 < L := by omega
  have hi2 : 2 < L := by omega
  have hidx11 : L-1-1 = L-2 := by omega
  have hidx12 : L-1-2 = L-3 := by omega
  have hplus1 : L-1+1 = L := by omega
  have hplus2 : L-2+1 = L-1 := by omega
  have hzero : carry q 0 = 0 := rfl
  have hb := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  obtain ⟨_hN,h0,h1,h2⟩ := hp
  by_cases hz : carry q L = 0
  · have c0 := actual_ng_cell q L 0 ha ha.1 hz
    simp only [Nat.sub_zero, Nat.zero_add, hzero, hz, h0] at c0
    obtain ⟨hq0,hc1,hb1⟩ := ng_10_0_0 (q 0) (carry q 1) (carry q (L-1)) c0
    have c1 := actual_ng_cell q L 1 ha hi1 hz
    rw [hidx11,h1,hc1,hb1] at c1
    obtain ⟨hq1,hc2,hb2⟩ := ng_6_0_0 (q 1) (carry q 2) (carry q (L-2)) c1
    have c2 := actual_ng_cell q L 2 ha hi2 hz
    rw [hidx12,h2,hc2,hb2] at c2
    obtain ⟨hq2,hc3,hb3⟩ := ng_18_0_0 (q 2) (carry q 3) (carry q (L-3)) c2
    exact ⟨hz,hq0,hq1,hq2,hc3,hb3⟩
  · have hg := one_of_bounded_ne_zero (carry q L) hb hz
    have c0 := actual_outer_cell q L ha hg
    rw [h0] at c0
    obtain ⟨hq0,hc1,hb1⟩ := outer_10 (q 0) (carry q 1) (carry q (L-1)) c0
    have c1 := actual_g_cell q L 1 ha (by decide) hi1 hg
    rw [hplus1,hidx11,h1,hq0,hc1,hg,hb1] at c1
    obtain ⟨hq1,hc2⟩ := g_6_9_0_1_b1 (q 1) (carry q 2) (carry q (L-2)) c1
    have c2 := actual_g_cell q L 2 ha (by decide) hi2 hg
    rw [hplus2,hidx12,h2,hq1,hc2,hb1] at c2
    exact False.elim (g_18_16_1_1_false (q 2) (carry q 3)
      (carry q (L-2)) (carry q (L-3)) c2)

private theorem three_539_coordinates (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hp : Prefix (nextColumns q L) (nextWidth q L) 5 3 9) :
    carry q L = 0 ∧ q 0 = 2 ∧ q 1 = 11 ∧ q 2 = 14 ∧
      carry q 3 = 1 ∧ carry q (L-3) = 0 := by
  have hL := input_width_ge_four q L 5 3 9 ha hp (by decide) (by decide)
  have hi1 : 1 < L := by omega
  have hi2 : 2 < L := by omega
  have hidx11 : L-1-1 = L-2 := by omega
  have hidx12 : L-1-2 = L-3 := by omega
  have hplus1 : L-1+1 = L := by omega
  have hzero : carry q 0 = 0 := rfl
  have hb := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  obtain ⟨_hN,h0,h1,h2⟩ := hp
  by_cases hz : carry q L = 0
  · have c0 := actual_ng_cell q L 0 ha ha.1 hz
    simp only [Nat.sub_zero, Nat.zero_add, hzero, hz, h0] at c0
    obtain ⟨hq0,hc1,hb1⟩ := ng_5_0_0 (q 0) (carry q 1) (carry q (L-1)) c0
    have c1 := actual_ng_cell q L 1 ha hi1 hz
    rw [hidx11,h1,hc1,hb1] at c1
    obtain ⟨hq1,hc2,hb2⟩ := ng_3_0_1 (q 1) (carry q 2) (carry q (L-2)) c1
    have c2 := actual_ng_cell q L 2 ha hi2 hz
    rw [hidx12,h2,hc2,hb2] at c2
    obtain ⟨hq2,hc3,hb3⟩ := ng_9_1_1 (q 2) (carry q 3) (carry q (L-3)) c2
    exact ⟨hz,hq0,hq1,hq2,hc3,hb3⟩
  · have hg := one_of_bounded_ne_zero (carry q L) hb hz
    have c0 := actual_outer_cell q L ha hg
    rw [h0] at c0
    obtain ⟨hq0,hc1⟩ := outer_5 (q 0) (carry q 1) (carry q (L-1)) c0
    have c1 := actual_g_cell q L 1 ha (by decide) hi1 hg
    rw [hplus1,hidx11,h1,hq0,hc1,hg] at c1
    exact False.elim (g_3_14_1_1_false (q 1) (carry q 2)
      (carry q (L-1)) (carry q (L-2)) c1)

private theorem ng_le_seventeen_0_0 (out x u v : Nat)
    (hout : out ≤ 17) (h : NGCell out 0 0 x u v) : x ≤ 8 := by
  rcases h with ⟨hx, hu, hv, huq, hbq, he⟩
  have hsmall : x + v < 10 := by omega
  have hu0 : u = 0 := by omega
  omega

private theorem ng_le_eight_1_0 (out x u v : Nat)
    (hout : out ≤ 8) (h : NGCell out 1 0 x u v) : x ≤ 3 := by
  rcases h with ⟨hx, hu, hv, huq, hbq, he⟩
  by_cases hu0 : u = 0
  · omega
  · have hu1 : u = 1 := by omega
    have hlarge : 10 ≤ x + 1 := by omega
    have hsmall : x + v < 10 := by omega
    omega

private theorem g_le_three_5_0_0_false (out x u b v : Nat)
    (hout : out ≤ 3) (h : GCell out 5 0 0 x u b v) : False := by
  rcases h with ⟨hx, hu, hb, hv, huq, hbq, he⟩
  by_cases hu0 : u = 0
  · omega
  · have hu1 : u = 1 := by omega
    have hlarge : 10 ≤ x := by omega
    omega

private theorem g_le_three_14_1_1_false (out x u b v : Nat)
    (hout : out ≤ 3) (h : GCell out 14 1 1 x u b v) : False := by
  rcases h with ⟨hx, hu, hb, hv, huq, hbq, he⟩
  by_cases hu0 : u = 0
  · omega
  · have hu1 : u = 1 := by omega
    have hlarge : 10 ≤ x + 1 := by omega
    omega

private theorem support_5_17_false (h : Support 5 17) : False := by
  unfold Support at h
  omega

/-- Every genuine bounded 10618 output has one nongrowing 539 predecessor. -/
theorem prefix_10618_le_seventeen_inverse (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hp : PrefixFourLE (nextColumns q L) (nextWidth q L) 10 6 18 17) :
    carry q L = 0 ∧ PrefixFourLE q L 5 3 9 8 := by
  have hthree : Prefix (nextColumns q L) (nextWidth q L) 10 6 18 :=
    ⟨by have h := hp.1; omega, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
  have hL := input_width_ge_four q L 10 6 18 ha hthree (by decide) (by decide)
  have hi3 : 3 < L := by omega
  have hidx13 : L-1-3 = L-4 := by omega
  obtain ⟨hz,hq0,hq1,hq2,hc3,hback3⟩ := three_10618_coordinates q L ha hthree
  have c3 := actual_ng_cell q L 3 ha hi3 hz
  rw [hidx13,hc3,hback3] at c3
  have hq3 := ng_le_seventeen_0_0 (nextColumns q L 3) (q 3)
    (carry q 4) (carry q (L-4)) hp.2.2.2.2 c3
  exact ⟨hz,hL,hq0,hq1,hq2,hq3⟩

/-- The bounded 539 output has a nongrowing 21114 predecessor with fourth≤3. -/
theorem prefix_539_le_eight_inverse (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hp : PrefixFourLE (nextColumns q L) (nextWidth q L) 5 3 9 8) :
    carry q L = 0 ∧ PrefixFourLE q L 2 11 14 3 := by
  have hthree : Prefix (nextColumns q L) (nextWidth q L) 5 3 9 :=
    ⟨by have h := hp.1; omega, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
  have hL := input_width_ge_four q L 5 3 9 ha hthree (by decide) (by decide)
  have hi3 : 3 < L := by omega
  have hidx13 : L-1-3 = L-4 := by omega
  obtain ⟨hz,hq0,hq1,hq2,hc3,hback3⟩ := three_539_coordinates q L ha hthree
  have c3 := actual_ng_cell q L 3 ha hi3 hz
  rw [hidx13,hc3,hback3] at c3
  have hq3 := ng_le_eight_1_0 (nextColumns q L 3) (q 3)
    (carry q 4) (carry q (L-4)) hp.2.2.2.2 c3
  exact ⟨hz,hL,hq0,hq1,hq2,hq3⟩

/-- Fourth≤3 eliminates both growing cases, leaving the forbidden 1517 prefix. -/
theorem prefix_21114_le_three_inverse (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hp : PrefixFourLE (nextColumns q L) (nextWidth q L) 2 11 14 3) :
    carry q L = 0 ∧ Prefix q L 1 5 17 := by
  have hthree : Prefix (nextColumns q L) (nextWidth q L) 2 11 14 :=
    ⟨by have h := hp.1; omega, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
  have hL := input_width_ge_four q L 2 11 14 ha hthree (by decide) (by decide)
  have hL3 : 3 ≤ L := by omega
  have hi1 : 1 < L := by omega
  have hi2 : 2 < L := by omega
  have hi3 : 3 < L := by omega
  have hidx11 : L-1-1 = L-2 := by omega
  have hidx12 : L-1-2 = L-3 := by omega
  have hidx13 : L-1-3 = L-4 := by omega
  have hplus1 : L-1+1 = L := by omega
  have hplus2 : L-2+1 = L-1 := by omega
  have hplus3 : L-3+1 = L-2 := by omega
  have hzero : carry q 0 = 0 := rfl
  have hb := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  obtain ⟨_hN,h0,h1,h2,h3⟩ := hp
  by_cases hz : carry q L = 0
  · have c0 := actual_ng_cell q L 0 ha ha.1 hz
    simp only [Nat.sub_zero, Nat.zero_add, hzero, hz, h0] at c0
    obtain ⟨hq0,hc1,hb1⟩ := ng_2_0_0 (q 0) (carry q 1) (carry q (L-1)) c0
    have c1 := actual_ng_cell q L 1 ha hi1 hz
    rw [hidx11,h1,hc1,hb1] at c1
    obtain ⟨hq1,hc2,hb2⟩ := ng_11_0_0 (q 1) (carry q 2) (carry q (L-2)) c1
    have c2 := actual_ng_cell q L 2 ha hi2 hz
    rw [hidx12,h2,hc2,hb2] at c2
    obtain ⟨hq2,_hc3,_hb3⟩ := ng_14_0_1 (q 2) (carry q 3) (carry q (L-3)) c2
    exact ⟨hz,hL3,hq0,hq1,hq2⟩
  · have hg := one_of_bounded_ne_zero (carry q L) hb hz
    have c0 := actual_outer_cell q L ha hg
    rw [h0] at c0
    obtain ⟨hq0,hc1⟩ := outer_2 (q 0) (carry q 1) (carry q (L-1)) c0
    have c1 := actual_g_cell q L 1 ha (by decide) hi1 hg
    rw [hplus1,hidx11,h1,hq0,hc1,hg] at c1
    obtain ⟨hq1,hc2,hb1⟩ := g_11_11_1_1 (q 1) (carry q 2)
      (carry q (L-1)) (carry q (L-2)) c1
    have c2 := actual_g_cell q L 2 ha (by decide) hi2 hg
    rw [hplus2,hidx12,h2,hq1,hc2,hb1] at c2
    have hcases := g_14_18_1_1 (q 2) (carry q 3)
      (carry q (L-2)) (carry q (L-3)) c2
    have c3 := actual_g_cell q L 3 ha (by decide) hi3 hg
    rw [hplus3,hidx13] at c3
    rcases hcases with hsmall | hlarge
    · obtain ⟨hq2,hc3,hb2⟩ := hsmall
      rw [hq2,hc3,hb2] at c3
      exact False.elim (g_le_three_5_0_0_false (nextColumns q L 3) (q 3)
        (carry q 4) (carry q (L-3)) (carry q (L-4)) h3 c3)
    · obtain ⟨hq2,hc3,hb2⟩ := hlarge
      rw [hq2,hc3,hb2] at c3
      exact False.elim (g_le_three_14_1_1_false (nextColumns q L 3) (q 3)
        (carry q 4) (carry q (L-3)) (carry q (L-4)) h3 c3)

private theorem canonical_pullback
    (a b c bound : Nat) (P : (Nat → Nat) → Nat → Prop)
    (hraw : ∀ (q : Nat → Nat) (W : Nat), Admissible W q →
      PrefixFourLE (nextColumns q W) (nextWidth q W) a b c bound → P q W)
    (n : Nat) (e f : Nat → Nat) (W N : Nat)
    (hs : Canonical n e W) (ht : Canonical (step n) f N)
    (hp : PrefixFourLE (columnSum f N) N a b c bound) :
    P (columnSum e W) W := by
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
  have hpr : PrefixFourLE (nextColumns q W) (nextWidth q W) a b c bound := by
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · rw [hagree 0 (by omega)]
      exact h0
    · rw [hagree 1 (by omega)]
      exact h1
    · rw [hagree 2 (by omega)]
      exact h2
    · rw [hagree 3 (by omega)]
      exact h3
  exact hraw q W ha hpr

/-- Three same-number nongrowth pullbacks end at an impossible positive output. -/
theorem numeric_four_step_no_small_fourth
    (n : Nat) (hn : 0 < n) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n 4) d L) :
    ¬ PrefixFourLE (columnSum d L) L 10 6 18 17 := by
  intro hp
  obtain ⟨e0,W0,hcan0⟩ := canonical_exists n hn
  obtain ⟨e1,W1,hcan1⟩ := canonical_exists (orbit n 1) (orbit_positive n hn 1)
  obtain ⟨e2,W2,hcan2⟩ := canonical_exists (orbit n 2) (orbit_positive n hn 2)
  obtain ⟨e3,W3,hcan3⟩ := canonical_exists (orbit n 3) (orbit_positive n hn 3)
  have h3 := canonical_pullback 10 6 18 17
    (fun q W => PrefixFourLE q W 5 3 9 8)
    (fun q W ha hp => (prefix_10618_le_seventeen_inverse q W ha hp).2)
    (orbit n 3) e3 d W3 L hcan3 hd hp
  have h2 := canonical_pullback 5 3 9 8
    (fun q W => PrefixFourLE q W 2 11 14 3)
    (fun q W ha hp => (prefix_539_le_eight_inverse q W ha hp).2)
    (orbit n 2) e2 e3 W2 W3 hcan2 hcan3 h3
  have h1 := canonical_pullback 2 11 14 3
    (fun q W => Prefix q W 1 5 17)
    (fun q W ha hp => (prefix_21114_le_three_inverse q W ha hp).2)
    (orbit n 1) e1 e2 W1 W2 hcan1 hcan2 h2
  obtain ⟨hW,hzero,hfirst,hsecond⟩ := h1
  have hsupport := canonical_output_support n e0 e1 W0 W1
    hcan0 hcan1 hW hzero
  rw [hfirst,hsecond] at hsupport
  exact support_5_17_false hsupport

/-- The obstruction persists at every time at least four in any positive orbit. -/
theorem numeric_after_four_no_small_fourth
    (n t : Nat) (hn : 0 < n) (ht : 4 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) :
    ¬ PrefixFourLE (columnSum d L) L 10 6 18 17 := by
  have hs : t-4+4 = t := by omega
  have he := LychrelCertificates.orbit_add n (t-4) 4
  rw [hs] at he
  have hcan : Canonical (orbit (orbit n (t-4)) 4) d L := by
    rw [← he]
    exact hd
  exact numeric_four_step_no_small_fourth (orbit n (t-4))
    (orbit_positive n hn _) d L hcan

/-- If the first three paired columns are 10,6,18 after four steps, the fourth is 18. -/
theorem numeric_after_four
    (n t : Nat) (hn : 0 < n) (ht : 4 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 10) (h1 : columnSum d L 1 = 6)
    (h2 : columnSum d L 2 = 18) :
    columnSum d L 3 = 18 := by
  have ha := NormalizationBridge.canonical_admissible (orbit n t) d L hd
  have hbound : columnSum d L 3 ≤ 18 := ha.2.2.1 3 (by omega)
  by_cases heq : columnSum d L 3 = 18
  · exact heq
  · have hsmall : columnSum d L 3 ≤ 17 := by omega
    exact False.elim (numeric_after_four_no_small_fourth n t hn ht d L hd
      ⟨hL,h0,h1,h2,hsmall⟩)

#print axioms prefix_10618_le_seventeen_inverse
#print axioms prefix_539_le_eight_inverse
#print axioms prefix_21114_le_three_inverse
#print axioms numeric_four_step_no_small_fourth
#print axioms numeric_after_four_no_small_fourth
#print axioms numeric_after_four

end P196.Direct196Nongrowth.Prefix10618Ancestry
