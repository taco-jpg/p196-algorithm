import P196.Direct196Nongrowth.EarlierFiveAncestryCuts
import P196.Direct196Nongrowth.NeighborFiveRankCertificate

/-! Incoming-only fifth-four/five growth from existing saved five-column rows.
The accepted rank-one certificate for [2,9,2,12,5] is reused directly.
Only scalar carry equations and a literal accepted-tree lookup are added.
No new inverse enumeration or ordinary196 search is performed. -/
namespace P196.Direct196Nongrowth.Prefix916119FourFiveGrowth
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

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

private theorem coordinates_five (q : Nat → Nat) (a b c d e : Nat)
    (h : [q 0,q 1,q 2,q 3,q 4] = [a,b,c,d,e]) :
    q 0 = a ∧ q 1 = b ∧ q 2 = c ∧ q 3 = d ∧ q 4 = e := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa using congrArg (fun xs : List Nat => xs[0]!) h
  · simpa using congrArg (fun xs : List Nat => xs[1]!) h
  · simpa using congrArg (fun xs : List Nat => xs[2]!) h
  · simpa using congrArg (fun xs : List Nat => xs[3]!) h
  · simpa using congrArg (fun xs : List Nat => xs[4]!) h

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

private theorem ng_4_0_1 (x u v : Nat)
    (h : NGCell 4 0 1 x u v) : x = 12 ∧ u = 1 ∧ v = 0 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

private theorem ng_12_1_0 (x u v : Nat)
    (h : NGCell 12 1 0 x u v) : x = 5 ∧ u = 0 ∧ v = 1 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

private theorem ng_four_five_0_1 (r x u v : Nat)
    (hr : r = 4 ∨ r = 5) (h : NGCell r 0 1 x u v) :
    x = 12 ∧ u = 1 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  rcases hr with hr | hr <;> omega

private theorem grow_outer_four (x u b : Nat) (h : OuterCell 4 x u b) :
    x = 13 ∧ u = 1 := by
  obtain ⟨hx,hu,hb,hl,hh,he⟩ := h
  omega

private theorem no_growing_second_eighteen (x u b v : Nat)
    (h : GCell 18 13 1 1 x u b v) : False := by
  obtain ⟨hx,hu,hb,hv,hl,hh,he⟩ := h
  have hcases : u = 0 ∨ u = 1 := by omega
  rcases hcases with hzero | hone <;> omega

private theorem width_from_ends
    (q : Nat → Nat) (L a b c d e : Nat)
    (ha : Admissible L q) (hL : 5 ≤ L)
    (hp : wordPrefix q 5 = [a,b,c,d,e])
    (h0e : a ≠ e) (h1e : b ≠ e) : 7 ≤ L := by
  change [q 0,q 1,q 2,q 3,q 4] = [a,b,c,d,e] at hp
  obtain ⟨h0,h1,_h2,_h3,h4⟩ := coordinates_five q a b c d e hp
  by_cases hwide : 7 ≤ L
  · exact hwide
  · have hcases : L = 5 ∨ L = 6 := by omega
    rcases hcases with hfive | hsix
    · have hs := ha.2.2.2.1 0 (by omega)
      have he : q 0 = q 4 := by simpa only [hfive] using hs
      omega
    · have hs := ha.2.2.2.1 1 (by omega)
      have he : q 1 = q 4 := by simpa only [hsix] using hs
      omega

private theorem growth_target_width (q : Nat → Nat) (L r : Nat)
    (hr : r = 4 ∨ r = 5) (ha : Admissible L q) (hL : 5 ≤ L)
    (hp : wordPrefix q 5 = [9,16,11,9,r]) : 7 ≤ L := by
  exact width_from_ends q L 9 16 11 9 r ha hL hp
    (by rcases hr with h | h <;> omega)
    (by rcases hr with h | h <;> omega)

private theorem accepted_rank_one :
    lookup NeighborFiveRankCertificate.rankTree [2,9,2,12,5] = some 1 := by
  decide

theorem prefix_4185412_inverse (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hN : 5 ≤ nextWidth q L)
    (hp : wordPrefix (nextColumns q L) 5 = [4,18,5,4,12]) :
    6 ≤ L ∧ carry q L = 0 ∧ wordPrefix q 5 = [2,9,2,12,5] := by
  have hwide := width_from_ends (nextColumns q L) (nextWidth q L) 4 18 5 4 12
    (NormalizationBridge.admissible_next q L ha) hN hp (by decide) (by decide)
  have hmax := next_width_le_succ q L
  have hL : 6 ≤ L := by omega
  change [nextColumns q L 0,nextColumns q L 1,nextColumns q L 2,
    nextColumns q L 3,nextColumns q L 4] = [4,18,5,4,12] at hp
  obtain ⟨h0,h1,h2,h3,h4⟩ := coordinates_five (nextColumns q L) 4 18 5 4 12 hp
  have hidx1 : L-1-1 = L-2 := by omega
  have hidx2 : L-1-2 = L-3 := by omega
  have hidx3 : L-1-3 = L-4 := by omega
  have hidx4 : L-1-4 = L-5 := by omega
  have hsum1 : L-1+1 = L := by omega
  have hb := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  have hz : carry q L = 0 := by
    by_cases hz : carry q L = 0
    · exact hz
    · have hg : carry q L = 1 := by omega
      obtain ⟨hq0,hc1⟩ := grow_outer_four (q 0) (carry q 1) (carry q (L-1))
        (by simpa only [h0] using actual_outer_cell q L ha hg)
      have cell1 : GCell 18 13 1 1 (q 1) (carry q 2)
          (carry q (L-1)) (carry q (L-2)) := by
        simpa only [hidx1,hsum1,hg,h1,hq0,hc1]
          using actual_g_cell q L 1 ha (by decide) (by omega) hg
      exact False.elim (no_growing_second_eighteen
        (q 1) (carry q 2) (carry q (L-1)) (carry q (L-2)) cell1)
  have cell0 : NGCell 4 0 0 (q 0) (carry q 1) (carry q (L-1)) := by
    simpa only [Nat.sub_zero,Nat.zero_add,show carry q 0 = 0 by rfl,hz,h0]
      using actual_ng_cell q L 0 ha ha.1 hz
  obtain ⟨hq0,hc1,hb1⟩ := ng_4_0_0 (q 0) (carry q 1) (carry q (L-1)) cell0
  have cell1 : NGCell 18 0 0 (q 1) (carry q 2) (carry q (L-2)) := by
    simpa only [hidx1,h1,hc1,hb1]
      using actual_ng_cell q L 1 ha (by omega) hz
  obtain ⟨hq1,hc2,hb2⟩ := ng_18_0_0 (q 1) (carry q 2) (carry q (L-2)) cell1
  have cell2 : NGCell 5 0 0 (q 2) (carry q 3) (carry q (L-3)) := by
    simpa only [hidx2,h2,hc2,hb2]
      using actual_ng_cell q L 2 ha (by omega) hz
  obtain ⟨hq2,hc3,hb3⟩ := ng_5_0_0 (q 2) (carry q 3) (carry q (L-3)) cell2
  have cell3 : NGCell 4 0 1 (q 3) (carry q 4) (carry q (L-4)) := by
    simpa only [hidx3,h3,hc3,hb3]
      using actual_ng_cell q L 3 ha (by omega) hz
  obtain ⟨hq3,hc4,hb4⟩ := ng_4_0_1 (q 3) (carry q 4) (carry q (L-4)) cell3
  have cell4 : NGCell 12 1 0 (q 4) (carry q 5) (carry q (L-5)) := by
    simpa only [hidx4,h4,hc4,hb4]
      using actual_ng_cell q L 4 ha (by omega) hz
  obtain ⟨hq4,_hc5,_hb5⟩ := ng_12_1_0 (q 4) (carry q 5) (carry q (L-5)) cell4
  refine ⟨hL,hz,?_⟩
  change [q 0,q 1,q 2,q 3,q 4] = [2,9,2,12,5]
  simp only [hq0,hq1,hq2,hq3,hq4]

theorem numeric_after_three_no_cut_prefix
    (n t : Nat) (hn : 0 < n) (ht : 3 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 5 ≤ L) (hp : wordPrefix (columnSum d L) 5 = [4,18,5,4,12]) :
    False := by
  obtain ⟨e,W,he⟩ := canonical_exists (orbit n (t-1)) (orbit_positive n hn (t-1))
  have hshift : t-1+1 = t := by omega
  have hstep : step (orbit n (t-1)) = orbit n t := by
    change orbit n (t-1+1) = orbit n t
    rw [hshift]
  have hdStep : Canonical (step (orbit n (t-1))) d L := by
    rw [hstep]
    exact hd
  obtain ⟨hnext,hcols⟩ := next_agrees (orbit n (t-1)) e d W L he hdStep
  let q := columnSum e W
  have hadm : Admissible W q :=
    NormalizationBridge.canonical_admissible (orbit n (t-1)) e W he
  have hN : 5 ≤ nextWidth q W := by
    change 5 ≤ nextWidth (columnSum e W) W
    rw [hnext]
    exact hL
  have hagree (i : Nat) (hi : i < L) :
      nextColumns q W i = columnSum d L i := hcols i hi
  have hraw : wordPrefix (nextColumns q W) 5 = [4,18,5,4,12] := by
    change [nextColumns q W 0,nextColumns q W 1,nextColumns q W 2,
      nextColumns q W 3,nextColumns q W 4] = [4,18,5,4,12]
    rw [hagree 0 (by omega),hagree 1 (by omega),hagree 2 (by omega),
      hagree 3 (by omega),hagree 4 (by omega)]
    exact hp
  obtain ⟨hW6,_hz,hprefix⟩ := prefix_4185412_inverse q W hadm hN hraw
  have hwidths : NeighborFiveRankCertificate.rankTree.All
      (fun w _r => w.length = 5 ∧ EarlierFiveAncestryCuts.shortWidthConflict w = true) := by
    simpa only [EarlierFiveAncestryCuts.shortWidthConflict,
      NeighborFiveRankCertificate.shortWidthConflict] using NeighborFiveRankCertificate.checked_widths
  have hlookup : lookup NeighborFiveRankCertificate.rankTree (wordPrefix q 5) = some 1 := by
    rw [hprefix]
    exact accepted_rank_one
  have htime := EarlierFiveAncestryCuts.numeric_time_le_rank
    NeighborFiveRankCertificate.rankTree NeighborFiveRankCertificate.checked_rows hwidths
    n hn (t-1) e W 1 he (by omega) hlookup
  omega

theorem nongrowing_source (q : Nat → Nat) (L r : Nat)
    (hr : r = 4 ∨ r = 5) (ha : Admissible L q)
    (hN : 5 ≤ nextWidth q L)
    (hp : wordPrefix (nextColumns q L) 5 = [9,16,11,9,r])
    (hz : carry q L = 0) :
    6 ≤ L ∧ wordPrefix q 5 = [4,18,5,4,12] := by
  have hwide := growth_target_width (nextColumns q L) (nextWidth q L) r hr
    (NormalizationBridge.admissible_next q L ha) hN hp
  have hmax := next_width_le_succ q L
  have hL : 6 ≤ L := by omega
  change [nextColumns q L 0,nextColumns q L 1,nextColumns q L 2,
    nextColumns q L 3,nextColumns q L 4] = [9,16,11,9,r] at hp
  obtain ⟨h0,h1,h2,h3,h4⟩ := coordinates_five (nextColumns q L) 9 16 11 9 r hp
  have hidx1 : L-1-1 = L-2 := by omega
  have hidx2 : L-1-2 = L-3 := by omega
  have hidx3 : L-1-3 = L-4 := by omega
  have hidx4 : L-1-4 = L-5 := by omega
  have cell0 : NGCell 9 0 0 (q 0) (carry q 1) (carry q (L-1)) := by
    simpa only [Nat.sub_zero,Nat.zero_add,show carry q 0 = 0 by rfl,hz,h0]
      using actual_ng_cell q L 0 ha ha.1 hz
  obtain ⟨hq0,hc1,hb1⟩ := ng_9_0_0 (q 0) (carry q 1) (carry q (L-1)) cell0
  have cell1 : NGCell 16 0 1 (q 1) (carry q 2) (carry q (L-2)) := by
    simpa only [hidx1,h1,hc1,hb1]
      using actual_ng_cell q L 1 ha (by omega) hz
  obtain ⟨hq1,hc2,hb2⟩ := ng_16_0_1 (q 1) (carry q 2) (carry q (L-2)) cell1
  have cell2 : NGCell 11 1 0 (q 2) (carry q 3) (carry q (L-3)) := by
    simpa only [hidx2,h2,hc2,hb2]
      using actual_ng_cell q L 2 ha (by omega) hz
  obtain ⟨hq2,hc3,hb3⟩ := ng_11_1_0 (q 2) (carry q 3) (carry q (L-3)) cell2
  have cell3 : NGCell 9 0 0 (q 3) (carry q 4) (carry q (L-4)) := by
    simpa only [hidx3,h3,hc3,hb3]
      using actual_ng_cell q L 3 ha (by omega) hz
  obtain ⟨hq3,hc4,hb4⟩ := ng_9_0_0 (q 3) (carry q 4) (carry q (L-4)) cell3
  have cell4 : NGCell r 0 1 (q 4) (carry q 5) (carry q (L-5)) := by
    simpa only [hidx4,h4,hc4,hb4]
      using actual_ng_cell q L 4 ha (by omega) hz
  obtain ⟨hq4,_hc5⟩ := ng_four_five_0_1 r (q 4) (carry q 5) (carry q (L-5)) hr cell4
  refine ⟨hL,?_⟩
  change [q 0,q 1,q 2,q 3,q 4] = [4,18,5,4,12]
  simp only [hq0,hq1,hq2,hq3,hq4]

theorem numeric_after_four_growth
    (n t : Nat) (hn : 0 < n) (ht : 4 ≤ t)
    (e d : Nat → Nat) (W L r : Nat) (hr : r = 4 ∨ r = 5)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L) (hL : 5 ≤ L)
    (hp : wordPrefix (columnSum d L) 5 = [9,16,11,9,r]) :
    6 ≤ W ∧ columnSum e W 0 = 18 ∧
      carry (columnSum e W) W = 1 ∧ L = W+1 := by
  have hL7 := growth_target_width (columnSum d L) L r hr
    (NormalizationBridge.canonical_admissible (orbit n t) d L hd) hL hp
  have hshift : t-1+1 = t := by omega
  have hstep : step (orbit n (t-1)) = orbit n t := by
    change orbit n (t-1+1) = orbit n t
    rw [hshift]
  have hdStep : Canonical (step (orbit n (t-1))) d L := by
    rw [hstep]
    exact hd
  obtain ⟨hnext,hcols⟩ := next_agrees (orbit n (t-1)) e d W L he hdStep
  let q := columnSum e W
  have hadm : Admissible W q :=
    NormalizationBridge.canonical_admissible (orbit n (t-1)) e W he
  have hnextq : nextWidth q W = L := hnext
  have hW6 : 6 ≤ W := by
    have hmax := next_width_le_succ q W
    omega
  have hagree (i : Nat) (hi : i < L) :
      nextColumns q W i = columnSum d L i := hcols i hi
  have hraw : wordPrefix (nextColumns q W) 5 = [9,16,11,9,r] := by
    change [nextColumns q W 0,nextColumns q W 1,nextColumns q W 2,
      nextColumns q W 3,nextColumns q W 4] = [9,16,11,9,r]
    rw [hagree 0 (by omega),hagree 1 (by omega),hagree 2 (by omega),
      hagree 3 (by omega),hagree 4 (by omega)]
    exact hp
  have hg : carry q W = 1 := by
    have hb := carry_bounded q W hadm.2.2.1 W (Nat.le_refl W)
    by_cases hz : carry q W = 0
    · have hN : 5 ≤ nextWidth q W := by rw [hnextq]; exact hL
      obtain ⟨_hW,hcut⟩ := nongrowing_source q W r hr hadm hN hraw hz
      exact False.elim (numeric_after_three_no_cut_prefix
        n (t-1) hn (by omega) e W he (by omega) hcut)
    · omega
  have h0 : nextColumns q W 0 = 9 := by
    have hc := congrArg (fun xs : List Nat => xs[0]!) hraw
    simpa [wordPrefix] using hc
  obtain ⟨hq0,_hc1⟩ := grow_outer_nine (q 0) (carry q 1) (carry q (W-1))
    (by simpa only [h0] using actual_outer_cell q W hadm hg)
  have hwidth : nextWidth q W = W+1 := by simp [nextWidth,hg]
  exact ⟨hW6,hq0,hg,hnextq.symm.trans hwidth⟩

theorem actual196_growth
    (t : Nat) (e d : Nat → Nat) (W L r : Nat) (hr : r = 4 ∨ r = 5)
    (he : Canonical (orbit 196 (t-1)) e W)
    (hd : Canonical (orbit 196 t) d L) (hL : 5 ≤ L)
    (hp : wordPrefix (columnSum d L) 5 = [9,16,11,9,r]) :
    6 ≤ W ∧ columnSum e W 0 = 18 ∧
      carry (columnSum e W) W = 1 ∧ L = W+1 := by
  have hL7 := growth_target_width (columnSum d L) L r hr
    (NormalizationBridge.canonical_admissible (orbit 196 t) d L hd) hL hp
  obtain ⟨f,N,hf,_hlower,hupper⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  obtain ⟨hwidth,_hcolumns⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (orbit 196 t) f d N L hf hd
  have ht : 4 ≤ t := by omega
  exact numeric_after_four_growth 196 t (by decide) ht e d W L r hr he hd hL hp

#print axioms prefix_4185412_inverse
#print axioms numeric_after_three_no_cut_prefix
#print axioms nongrowing_source
#print axioms numeric_after_four_growth
#print axioms actual196_growth

end P196.Direct196Nongrowth.Prefix916119FourFiveGrowth
