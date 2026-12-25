import P196.Direct196Nongrowth.ElevenFifthSamePredecessors

/-!
Incoming-only classification for the SAME canonical predecessor of [10,6,9,5].
The current [1,7,15,14] wrapper preserves the accepted SAME predecessor theorem.
The nongrowing branch uses one new [5,3,4,12] transfer, then calls the accepted
[2,11,11,15] inverse and output-support cut. No new inverse census or orbit query.
This source is UNCOMPILED until its original strict/object/full-type verification.
-/
namespace P196.Direct196Nongrowth.Prefix10695Ancestry
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
open P196.Direct196Nongrowth.OuterOneSupport
open P196.Direct196Nongrowth.Prefix10690Ancestry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def NongrowthIncoming (q : Nat → Nat) (W L : Nat) : Prop :=
  7 ≤ W ∧ L = W ∧ carry q W = 0 ∧
  q 0 = 5 ∧ q 1 = 3 ∧ q 2 = 4 ∧ q 3 = 12 ∧
  carry q 1 = 0 ∧ carry q 2 = 0 ∧ carry q 3 = 0 ∧ carry q 4 = 1 ∧
  carry q (W-1) = 0 ∧ carry q (W-2) = 0 ∧
  carry q (W-3) = 1 ∧ carry q (W-4) = 1

def GrowthIncoming (q : Nat → Nat) (W L : Nat) : Prop :=
  7 ≤ W ∧ L = W+1 ∧ carry q W = 1 ∧
  q 0 = 9 ∧ q 1 = 16 ∧
  carry q 1 = 0 ∧ carry q 2 = 1 ∧ carry q (W-1) = 1 ∧
  ((q 2 = 2 ∧ carry q 3 = 0 ∧ carry q (W-2) = 0) ∨
   (q 2 = 11 ∧ carry q 3 = 1 ∧ carry q (W-2) = 1)) ∧
  ((q 3 = 3 ∧ carry q 4 = 0 ∧ carry q (W-3) = 0) ∨
   (q 3 = 12 ∧ carry q 4 = 1 ∧ carry q (W-3) = 1))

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

private theorem grow_outer_10 (x u b : Nat) (h : OuterCell 10 x u b) :
    x = 9 ∧ u = 0 ∧ b = 1 := by
  obtain ⟨hx,hu,hb,hl,hh,he⟩ := h
  omega

private theorem grow_outer_5 (x u b : Nat) (h : OuterCell 5 x u b) :
    x = 14 ∧ u = 1 := by
  obtain ⟨hx,hu,hb,hl,hh,he⟩ := h
  omega

private theorem grow_second_6 (x u v : Nat) (h : GCell 6 9 0 1 x u 1 v) :
    x = 16 ∧ u = 1 := by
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

private theorem grow_second_three_false (x u b : Nat)
    (hl : u = (x+1)/10)
    (he : 3 + 10*(u+1) = x+14+1+b) : False := by omega

private theorem not_support_five_fifteen (h : Support 5 15) : False := by
  unfold Support at h
  omega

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

private theorem ng_5_0_1 (x u v : Nat)
    (h : NGCell 5 0 1 x u v) : x = 12 ∧ u = 1 ∧ v = 1 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

private theorem ng_12_1_1 (x u v : Nat)
    (h : NGCell 12 1 1 x u v) : x = 15 ∧ u = 1 ∧ v = 1 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

private theorem grow_fourth_five_small (x u b v : Nat)
    (h : GCell 5 2 0 0 x u b v) :
    (x = 3 ∧ u = 0 ∧ b = 0) ∨ (x = 12 ∧ u = 1 ∧ b = 1) := by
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

private theorem grow_fourth_five_large (x u b v : Nat)
    (h : GCell 5 11 1 1 x u b v) :
    (x = 3 ∧ u = 0 ∧ b = 0) ∨ (x = 12 ∧ u = 1 ∧ b = 1) := by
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

theorem prefix_53412_inverse (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hp : PrefixFour (nextColumns q L) (nextWidth q L) 5 3 4 12) :
    carry q L = 0 ∧ PrefixFour q L 2 11 11 15 := by
  have hwide := four_prefix_width (nextColumns q L) (nextWidth q L)
    5 3 4 12 (NormalizationBridge.admissible_next q L ha) hp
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
    have cell3 : NGCell 12 1 1 (q 3) (carry q 4) (carry q (L-4)) := by
      simpa only [hidx3, h3, r2.2.1, r2.2.2]
        using actual_ng_cell q L 3 ha hi3 hz
    have r3 := ng_12_1_1 (q 3) (carry q 4) (carry q (L-4)) cell3
    exact ⟨hz,hfour,r0.1,r1.1,r2.1,r3.1⟩
  · have hg := bit_one (carry q L) hb hz
    obtain ⟨hq0,hc1⟩ := grow_outer_5 (q 0) (carry q 1) (carry q (L-1))
      (by simpa only [h0] using actual_outer_cell q L ha hg)
    have he1 := next_column_overflow_interior q L 1 (by decide) hi1 ha.2.2.2.1 hg
    have hl2 : carry q 2 = (q 1 + carry q 1)/10 := rfl
    exact False.elim (grow_second_three_false (q 1) (carry q 2) (carry q (L-1))
      (by simpa only [hc1] using hl2)
      (by simpa only [hsum1,hg,h1,hq0,hc1] using he1))

private theorem numeric_three_step_no_53412
    (n : Nat) (hn : 0 < n) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n 3) d L) :
    ¬ PrefixFour (columnSum d L) L 5 3 4 12 := by
  intro hp
  obtain ⟨e0,W0,hcan0⟩ := canonical_exists n hn
  obtain ⟨e1,W1,hcan1⟩ := canonical_exists (orbit n 1) (orbit_positive n hn 1)
  obtain ⟨e2,W2,hcan2⟩ := canonical_exists (orbit n 2) (orbit_positive n hn 2)
  have h2 := canonical_pullback 5 3 4 12 2 11 11 15 prefix_53412_inverse
    (orbit n 2) e2 d W2 L hcan2 hd hp
  have h1 := canonical_pullback 2 11 11 15 1 5 15 17 P196.Direct196Nongrowth.ElevenFifthSamePredecessors.prefix_2111115_inverse
    (orbit n 1) e1 e2 W1 W2 hcan1 hcan2 h2
  obtain ⟨hW,hzero,hfirst,hsecond,_hfourth⟩ := h1
  have hsupport := canonical_output_support n e0 e1 W0 W1
    hcan0 hcan1 (by omega) hzero
  rw [hfirst,hsecond] at hsupport
  exact not_support_five_fifteen hsupport

theorem numeric_after_three_no_53412
    (n t : Nat) (hn : 0 < n) (ht : 3 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) :
    ¬ PrefixFour (columnSum d L) L 5 3 4 12 := by
  have hs : t-3+3 = t := by omega
  have he := LychrelCertificates.orbit_add n (t-3) 3
  rw [hs] at he
  have hcan : Canonical (orbit (orbit n (t-3)) 3) d L := by
    rw [← he]
    exact hd
  exact numeric_three_step_no_53412 (orbit n (t-3))
    (orbit_positive n hn _) d L hcan

private theorem nongrowing_10695_coordinates (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hp : PrefixFour (nextColumns q L) (nextWidth q L) 10 6 9 5)
    (hz : carry q L = 0) :
    NongrowthIncoming q L (nextWidth q L) := by
  have hwide := four_prefix_width (nextColumns q L) (nextWidth q L)
    10 6 9 5 (NormalizationBridge.admissible_next q L ha) hp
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
  have cell3 : NGCell 5 0 1 (q 3) (carry q 4) (carry q (L-4)) := by
    simpa only [hidx3, h3, r2.2.1, r2.2.2]
      using actual_ng_cell q L 3 ha hi3 hz
  have r3 := ng_5_0_1 (q 3) (carry q 4) (carry q (L-4)) cell3
  have hsource7 : 7 ≤ L := four_prefix_width q L 5 3 4 12 ha
    ⟨hfour,r0.1,r1.1,r2.1,r3.1⟩ (by decide) (by decide) (by decide)
  have hnext : nextWidth q L = L := by simp only [nextWidth,hz,if_true]
  exact ⟨hsource7,hnext,hz,r0.1,r1.1,r2.1,r3.1,
    r0.2.1,r1.2.1,r2.2.1,r3.2.1,r0.2.2,r1.2.2,r2.2.2,r3.2.2⟩

private theorem growing_10695_coordinates (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 6 ≤ L) (hg : carry q L = 1)
    (h0 : nextColumns q L 0 = 10) (h1 : nextColumns q L 1 = 6)
    (h2 : nextColumns q L 2 = 9) (h3 : nextColumns q L 3 = 5) :
    GrowthIncoming q L (nextWidth q L) := by
  have hi1 : 1 < L := by omega
  have hi2 : 2 < L := by omega
  have hi3 : 3 < L := by omega
  obtain ⟨hidx1,hidx2,hidx3,hsum1,hsum2,hsum3⟩ := mirror_indices L hL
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
  have cases2 := grow_third_9 (q 2) (carry q 3)
    (carry q (L-2)) (carry q (L-3)) cell2
  have cases3 :
      (q 3 = 3 ∧ carry q 4 = 0 ∧ carry q (L-3) = 0) ∨
      (q 3 = 12 ∧ carry q 4 = 1 ∧ carry q (L-3) = 1) := by
    rcases cases2 with ⟨hq2,hc3,hb2⟩ | ⟨hq2,hc3,hb2⟩
    · have cell3 : GCell 5 2 0 0 (q 3) (carry q 4)
          (carry q (L-3)) (carry q (L-4)) := by
        simpa only [hidx3,hsum3,h3,hq2,hc3,hb2]
          using actual_g_cell q L 3 ha (by decide) hi3 hg
      exact grow_fourth_five_small (q 3) (carry q 4)
        (carry q (L-3)) (carry q (L-4)) cell3
    · have cell3 : GCell 5 11 1 1 (q 3) (carry q 4)
          (carry q (L-3)) (carry q (L-4)) := by
        simpa only [hidx3,hsum3,h3,hq2,hc3,hb2]
          using actual_g_cell q L 3 ha (by decide) hi3 hg
      exact grow_fourth_five_large (q 3) (carry q 4)
        (carry q (L-3)) (carry q (L-4)) cell3
  have hq2cases : q 2 = 2 ∨ q 2 = 11 := cases2.elim
    (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hq3cases : q 3 = 3 ∨ q 3 = 12 := cases3.elim
    (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hsource7 : 7 ≤ L := four_prefix_width q L 9 16 (q 2) (q 3) ha
    ⟨by omega,hq0,hq1,rfl,rfl⟩ (by omega) (by omega) (by omega)
  have hnext : nextWidth q L = L+1 := by
    simp only [nextWidth,hg,Nat.one_ne_zero,if_false]
  exact ⟨hsource7,hnext,hg,hq0,hq1,hc1,hc2,hb1,cases2,cases3⟩

theorem prefix_10695_inverse (q : Nat → Nat) (W : Nat)
    (ha : Admissible W q)
    (hp : PrefixFour (nextColumns q W) (nextWidth q W) 10 6 9 5) :
    NongrowthIncoming q W (nextWidth q W) ∨
      GrowthIncoming q W (nextWidth q W) := by
  by_cases hz : carry q W = 0
  · exact Or.inl (nongrowing_10695_coordinates q W ha hp hz)
  · have hb := carry_bounded q W ha.2.2.1 W (Nat.le_refl W)
    have hg : carry q W = 1 := by omega
    have hwide := four_prefix_width (nextColumns q W) (nextWidth q W)
      10 6 9 5 (NormalizationBridge.admissible_next q W ha) hp
      (by decide) (by decide) (by decide)
    have hW := input_six W (nextWidth q W) hwide (next_width_le_succ q W)
    obtain ⟨_hN,h0,h1,h2,h3⟩ := hp
    exact Or.inr (growing_10695_coordinates q W ha hW hg h0 h1 h2 h3)

theorem numeric_after_four_growth
    (n t : Nat) (hn : 0 < n) (ht : 4 ≤ t)
    (e d : Nat → Nat) (W L : Nat)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L)
    (hp : PrefixFour (columnSum d L) L 10 6 9 5) :
    GrowthIncoming (columnSum e W) W L := by
  have hshift : t-1+1 = t := by omega
  have hstep : step (orbit n (t-1)) = orbit n t := by
    change orbit n (t-1+1) = orbit n t
    rw [hshift]
  have hdStep : Canonical (step (orbit n (t-1))) d L := by
    rw [hstep]
    exact hd
  obtain ⟨hw,hcols⟩ := next_agrees (orbit n (t-1)) e d W L he hdStep
  have had : Admissible W (columnSum e W) :=
    NormalizationBridge.canonical_admissible (orbit n (t-1)) e W he
  have hpraw : PrefixFour (nextColumns (columnSum e W) W)
      (nextWidth (columnSum e W) W) 10 6 9 5 := by
    obtain ⟨hL,h0,h1,h2,h3⟩ := hp
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [hw]
      exact hL
    · rw [hcols 0 (by omega)]
      exact h0
    · rw [hcols 1 (by omega)]
      exact h1
    · rw [hcols 2 (by omega)]
      exact h2
    · rw [hcols 3 (by omega)]
      exact h3
  rcases prefix_10695_inverse (columnSum e W) W had hpraw with hng | hg
  · rcases hng with ⟨hW7,_hNW,_hc,h0,h1,h2,h3,_hrest⟩
    have hcut : PrefixFour (columnSum e W) W 5 3 4 12 :=
      ⟨by omega,h0,h1,h2,h3⟩
    exact False.elim
      ((numeric_after_three_no_53412 n (t-1) hn (by omega) e W he) hcut)
  · rw [hw] at hg
    exact hg

theorem actual196_growth
    (t : Nat) (e d : Nat → Nat) (W L : Nat)
    (he : Canonical (orbit 196 (t-1)) e W)
    (hd : Canonical (orbit 196 t) d L)
    (hp : PrefixFour (columnSum d L) L 10 6 9 5) :
    GrowthIncoming (columnSum e W) W L := by
  have had : Admissible L (columnSum d L) :=
    NormalizationBridge.canonical_admissible (orbit 196 t) d L hd
  have hL7 : 7 ≤ L := four_prefix_width (columnSum d L) L
    10 6 9 5 had hp (by decide) (by decide) (by decide)
  obtain ⟨f,N,hf,_hl,hh⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  have hLN : L = N :=
    (DecimalPrefixObstruction.canonical_columns_agree (orbit 196 t) d f L N hd hf).1
  have ht : 4 ≤ t := by omega
  exact numeric_after_four_growth 196 t (by decide) ht e d W L he hd hp

theorem actual196_fourteen_history
    (t : Nat) (a e d : Nat → Nat) (V W L : Nat)
    (ha : Canonical (orbit 196 (t-2)) a V)
    (he : Canonical (orbit 196 (t-1)) e W)
    (hd : Canonical (orbit 196 t) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 1) (h1 : columnSum d L 1 = 7)
    (h2 : columnSum d L 2 = 15) (h3 : columnSum d L 3 = 14) :
    Prefix1715SamePredecessor.Incoming (columnSum e W) W L 14 ∧
      columnSum e W 3 = 5 ∧
      GrowthIncoming (columnSum a V) V W ∧ L = V+2 := by
  have hinc := Prefix1715SamePredecessor.actual196_same_predecessor
    t e d W L he hd hL h0 h1 h2 (by omega)
  rw [h3] at hinc
  have hkeep := hinc
  obtain ⟨hW4,hLW,_hc,he0,he1,he2,he3,_hrest⟩ := hinc
  have he3' : columnSum e W 3 = 5 := by omega
  have hePrefix : PrefixFour (columnSum e W) W 10 6 9 5 :=
    ⟨hW4,he0,he1,he2,he3'⟩
  have htime : (t-1)-1 = t-2 := by omega
  have haPrev : Canonical (orbit 196 ((t-1)-1)) a V := by
    rw [htime]
    exact ha
  have hgrowth := actual196_growth (t-1) a e V W haPrev he hePrefix
  have hWV : W = V+1 := hgrowth.2.1
  exact ⟨hkeep,he3',hgrowth,by omega⟩

#print axioms prefix_53412_inverse
#print axioms numeric_after_three_no_53412
#print axioms prefix_10695_inverse
#print axioms numeric_after_four_growth
#print axioms actual196_growth
#print axioms actual196_fourteen_history

end P196.Direct196Nongrowth.Prefix10695Ancestry
