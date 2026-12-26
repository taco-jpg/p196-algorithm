import P196.Orbit196.NongrowthWindows.Predecessors.Prefix1715SamePredecessor
import P196.Orbit196.NongrowthWindows.Predecessors.Prefix10690Ancestry

/-!
Incoming-only fifth-coordinate propagation, including the r=9 boundary.
The scalar-cell definitions, physical extraction/width helpers and fixed
first-three-cell lemmas are copied from accepted Prefix10690Ancestry source
31a094327e6f273e8fdd18658eb0c354c996fe8d087be50dbfbcb703f39552dc.
Its public 53410 and 2111114 inverse endpoints are reused unchanged.
No inverse census, ordinary-orbit enumeration or future classification is added.
-/
namespace P196.Direct196Nongrowth.TenFifthSamePredecessors
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open P196.Direct196Nongrowth.OuterOneSupport
open P196.Direct196Nongrowth.Prefix10690Ancestry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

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

private theorem grow_outer_10 (x u b : Nat) (h : OuterCell 10 x u b) :
    x = 9 ∧ u = 0 ∧ b = 1 := by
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

private theorem not_support_five_fifteen (h : Support 5 15) : False := by
  unfold Support at h
  omega

private theorem ng_1_0_1 (x u v : Nat)
    (h : NGCell 1 0 1 x u v) : x = 10 ∧ u = 1 ∧ v = 1 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

private theorem grow_fourth_one_small (x u b v : Nat)
    (h : GCell 1 2 0 0 x u b v) : False := by
  obtain ⟨hx,hu,hb,hv,hl,hh,he⟩ := h
  by_cases hu0 : u = 0
  · omega
  · have hu1 : u = 1 := bit_one u hu hu0
    have hx10 : 10 ≤ x := by omega
    omega

private theorem grow_fourth_one_large (x u b v : Nat)
    (h : GCell 1 11 1 1 x u b v) :
    x = 9 ∧ u = 1 ∧ b = 0 ∧ v = 0 := by
  obtain ⟨hx,hu,hb,hv,hl,hh,he⟩ := h
  have hu1 : u = 1 := by omega
  by_cases hb0 : b = 0
  · have hx9 : x = 9 := by omega
    exact ⟨hx9,hu1,hb0,by omega⟩
  · have hb1 : b = 1 := bit_one b hb hb0
    have hlarge : 10 ≤ x+v := by omega
    omega

private theorem grow_fifth_ge_nine (out x u v : Nat)
    (h : GCell out 9 1 0 x u 0 v) : 9 ≤ out := by
  obtain ⟨hx,hu,hb,hv,hl,hh,he⟩ := h
  have hsmall : x+v < 10 := by omega
  by_cases hu0 : u = 0
  · omega
  · have hu1 : u = 1 := bit_one u hu hu0
    have hx9 : x = 9 := by omega
    omega

private theorem current_fifth (r x u b v : Nat)
    (hr0 : 6 ≤ r) (hr1 : r ≤ 9) (hx9 : 9 ≤ x)
    (h : GCell r 1 0 0 x u b v) :
    x = r+8 ∧ u = 1 ∧ b = 1 := by
  obtain ⟨hx,hu,hb,hv,hl,hh,he⟩ := h
  have hu1 : u = 1 := by
    by_cases hu0 : u = 0
    · have hx9' : x = 9 := by omega
      omega
    · exact bit_one u hu hu0
  have hx10 : 10 ≤ x := by omega
  have hb1 : b = 1 := by
    by_cases hb0 : b = 0
    · have hsmall : x+v < 10 := by omega
      omega
    · exact bit_one b hb hb0
  exact ⟨by omega,hu1,hb1⟩

private theorem grandparent_fifth (r x u v : Nat)
    (hr0 : 6 ≤ r)
    (h : GCell (r+8) 9 1 0 x u 0 v) :
    x = r-2 ∧ u = 0 := by
  obtain ⟨hx,hu,hb,hv,hl,hh,he⟩ := h
  have hsmall : x+v < 10 := by omega
  have hu0 : u = 0 := by
    by_cases hu0 : u = 0
    · exact hu0
    · have hu1 : u = 1 := bit_one u hu hu0
      have hx9 : x = 9 := by omega
      omega
  exact ⟨by omega,hu0⟩

private def Grown10691 (q : Nat → Nat) (L : Nat) : Prop :=
  6 ≤ L ∧ carry q L = 1 ∧
  q 0 = 9 ∧ q 1 = 16 ∧ q 2 = 11 ∧ q 3 = 9 ∧
  carry q 1 = 0 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧ carry q 4 = 1 ∧
  carry q (L-1) = 1 ∧ carry q (L-2) = 1 ∧
  carry q (L-3) = 0 ∧ carry q (L-4) = 0

private theorem source_10691_cases (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hp : PrefixFour (nextColumns q L) (nextWidth q L) 10 6 9 1) :
    (carry q L = 0 ∧ PrefixFour q L 5 3 4 10) ∨ Grown10691 q L := by
  have hwide := four_prefix_width (nextColumns q L) (nextWidth q L)
    10 6 9 1 (NormalizationBridge.admissible_next q L ha) hp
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
  · left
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
    have cell3 : NGCell 1 0 1 (q 3) (carry q 4) (carry q (L-4)) := by
      simpa only [hidx3, h3, r2.2.1, r2.2.2]
        using actual_ng_cell q L 3 ha hi3 hz
    have r3 := ng_1_0_1 (q 3) (carry q 4) (carry q (L-4)) cell3
    exact ⟨hz,hfour,r0.1,r1.1,r2.1,r3.1⟩
  · right
    have hg := bit_one (carry q L) hb hz
    obtain ⟨hq0,hc1,hb1⟩ := grow_outer_10 (q 0) (carry q 1) (carry q (L-1))
      (by simpa only [h0] using actual_outer_cell q L ha hg)
    have cell1 : GCell 6 9 0 1 (q 1) (carry q 2) 1 (carry q (L-2)) := by
      simpa only [hidx1,hsum1,hg,h1,hq0,hc1,hb1]
        using actual_g_cell q L 1 ha (by decide) hi1 hg
    obtain ⟨hq1,hc2⟩ := grow_second_6 (q 1) (carry q 2) (carry q (L-2)) cell1
    have cell2 : GCell 9 16 1 1 (q 2) (carry q 3) (carry q (L-2)) (carry q (L-3)) := by
      simpa only [hidx2,hsum2,h2,hq1,hc2,hb1]
        using actual_g_cell q L 2 ha (by decide) hi2 hg
    rcases grow_third_9 (q 2) (carry q 3) (carry q (L-2)) (carry q (L-3)) cell2 with
        ⟨hq2,hc3,hb2⟩ | ⟨hq2,hc3,hb2⟩
    · have cell3 : GCell 1 2 0 0 (q 3) (carry q 4) (carry q (L-3)) (carry q (L-4)) := by
        simpa only [hidx3,hsum3,h3,hq2,hc3,hb2]
          using actual_g_cell q L 3 ha (by decide) hi3 hg
      exact False.elim (grow_fourth_one_small (q 3) (carry q 4)
        (carry q (L-3)) (carry q (L-4)) cell3)
    · have cell3 : GCell 1 11 1 1 (q 3) (carry q 4) (carry q (L-3)) (carry q (L-4)) := by
        simpa only [hidx3,hsum3,h3,hq2,hc3,hb2]
          using actual_g_cell q L 3 ha (by decide) hi3 hg
      obtain ⟨hq3,hc4,hb3,hb4⟩ := grow_fourth_one_large (q 3) (carry q 4)
        (carry q (L-3)) (carry q (L-4)) cell3
      exact ⟨hL,hg,hq0,hq1,hq2,hq3,hc1,hc2,hc3,hc4,hb1,hb2,hb3,hb4⟩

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

private theorem numeric_three_no_53410
    (n : Nat) (hn : 0 < n) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n 3) d L) :
    ¬ PrefixFour (columnSum d L) L 5 3 4 10 := by
  intro hp
  obtain ⟨e0,W0,hcan0⟩ := canonical_exists n hn
  obtain ⟨e1,W1,hcan1⟩ := canonical_exists (orbit n 1) (orbit_positive n hn 1)
  obtain ⟨e2,W2,hcan2⟩ := canonical_exists (orbit n 2) (orbit_positive n hn 2)
  have h2 := canonical_pullback 5 3 4 10 2 11 11 14 prefix_53410_inverse
    (orbit n 2) e2 d W2 L hcan2 hd hp
  have h1 := canonical_pullback 2 11 11 14 1 5 15 16 prefix_2111114_inverse
    (orbit n 1) e1 e2 W1 W2 hcan1 hcan2 h2
  obtain ⟨hW,hzero,hfirst,hsecond,_hfourth⟩ := h1
  have hsupport := canonical_output_support n e0 e1 W0 W1
    hcan0 hcan1 (by omega) hzero
  rw [hfirst,hsecond] at hsupport
  exact not_support_five_fifteen hsupport

private theorem numeric_after_three_no_53410
    (n t : Nat) (hn : 0 < n) (ht : 3 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L) :
    ¬ PrefixFour (columnSum d L) L 5 3 4 10 := by
  have hs : t-3+3 = t := by omega
  have he := LychrelCertificates.orbit_add n (t-3) 3
  rw [hs] at he
  have hcan : Canonical (orbit (orbit n (t-3)) 3) d L := by
    rw [← he]
    exact hd
  exact numeric_three_no_53410 (orbit n (t-3))
    (orbit_positive n hn _) d L hcan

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

private theorem coordinates_five (q : Nat → Nat) (a b c d e : Nat)
    (h : [q 0,q 1,q 2,q 3,q 4] = [a,b,c,d,e]) :
    q 0 = a ∧ q 1 = b ∧ q 2 = c ∧ q 3 = d ∧ q 4 = e := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa using congrArg (fun xs : List Nat => xs[0]!) h
  · simpa using congrArg (fun xs : List Nat => xs[1]!) h
  · simpa using congrArg (fun xs : List Nat => xs[2]!) h
  · simpa using congrArg (fun xs : List Nat => xs[3]!) h
  · simpa using congrArg (fun xs : List Nat => xs[4]!) h

/-- The two SAME supplied incoming rows and their physical carry cuts. -/
def FifthHistory (a e : Nat → Nat) (V W L r : Nat) : Prop :=
  6 ≤ V ∧ 7 ≤ W ∧ W = V+1 ∧ L = W+1 ∧
  [columnSum e W 0,columnSum e W 1,columnSum e W 2,
    columnSum e W 3,columnSum e W 4] = [10,6,9,1,r+8] ∧
  [columnSum a V 0,columnSum a V 1,columnSum a V 2,
    columnSum a V 3,columnSum a V 4] = [9,16,11,9,r-2] ∧
  carry (columnSum a V) V = 1 ∧ carry (columnSum e W) W = 1 ∧
  carry (columnSum a V) 1 = 0 ∧ carry (columnSum a V) 2 = 1 ∧
  carry (columnSum a V) 3 = 1 ∧ carry (columnSum a V) 4 = 1 ∧
  carry (columnSum a V) 5 = 0 ∧
  carry (columnSum a V) (V-1) = 1 ∧ carry (columnSum a V) (V-2) = 1 ∧
  carry (columnSum a V) (V-3) = 0 ∧ carry (columnSum a V) (V-4) = 0 ∧
  carry (columnSum e W) 1 = 1 ∧ carry (columnSum e W) 2 = 0 ∧
  carry (columnSum e W) 3 = 0 ∧ carry (columnSum e W) 4 = 0 ∧
  carry (columnSum e W) 5 = 1 ∧
  carry (columnSum e W) (W-1) = 0 ∧ carry (columnSum e W) (W-2) = 0 ∧
  carry (columnSum e W) (W-3) = 0 ∧ carry (columnSum e W) (W-4) = 1

/-- Incoming-only two-step propagation for fourth10 and fifth6 through9. -/
theorem numeric_after_five
    (n t : Nat) (hn : 0 < n) (ht : 5 ≤ t)
    (a e d : Nat → Nat) (V W L r : Nat)
    (ha : Canonical (orbit n (t-2)) a V)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L)
    (hL : 6 ≤ L) (hr0 : 6 ≤ r) (hr1 : r ≤ 9)
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4] = [1,7,15,10,r]) :
    FifthHistory a e V W L r := by
  obtain ⟨hD0,hD1,hD2,hD3,hD4⟩ :=
    coordinates_five (columnSum d L) 1 7 15 10 r hcurrent
  have hageA : 3 ≤ t-2 := by omega
  have hshiftE : t-1+1 = t := by omega
  have hshiftA : t-2+1 = t-1 := by omega
  have hstepE : step (orbit n (t-1)) = orbit n t := by
    change orbit n (t-1+1) = orbit n t
    rw [hshiftE]
  have hstepA : step (orbit n (t-2)) = orbit n (t-1) := by
    change orbit n (t-2+1) = orbit n (t-1)
    rw [hshiftA]
  have hdStep : Canonical (step (orbit n (t-1))) d L := by
    rw [hstepE]
    exact hd
  have heStep : Canonical (step (orbit n (t-2))) e W := by
    rw [hstepA]
    exact he
  let qe := columnSum e W
  let qa := columnSum a V
  have haE : Admissible W qe :=
    NormalizationBridge.canonical_admissible (orbit n (t-1)) e W he
  have haA : Admissible V qa :=
    NormalizationBridge.canonical_admissible (orbit n (t-2)) a V ha
  obtain ⟨hnextE,hagreeE⟩ := next_agrees (orbit n (t-1)) e d W L he hdStep
  obtain ⟨hnextA,hagreeA⟩ := next_agrees (orbit n (t-2)) a e V W ha heStep
  have hinc : Prefix1715SamePredecessor.Incoming qe W L 10 := by
    simpa only [hD3] using Prefix1715SamePredecessor.numeric_after_five
      n t hn ht e d W L he hd (by omega) hD0 hD1 hD2 (by omega)
  obtain ⟨hW4,hLW,hgE,hqE0,hqE1,hqE2,hqE3add,
    hEc1,hEc2,hEc3,hEc4,hEb1,hEb2,hEb3⟩ := hinc
  have hqE3 : qe 3 = 1 := by omega
  have hEprefix : PrefixFour qe W 10 6 9 1 := ⟨hW4,hqE0,hqE1,hqE2,hqE3⟩
  have hW7 : 7 ≤ W := four_prefix_width qe W 10 6 9 1 haE hEprefix
    (by decide) (by decide) (by decide)
  have hiE4 : 4 < W := by omega
  have hiD4 : 4 < L := by omega
  have hidxE4 : W-1-4 = W-5 := by omega
  have hsumE4 : W-4+1 = W-3 := by omega
  have hraw : PrefixFour (nextColumns qa V) (nextWidth qa V) 10 6 9 1 := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · change 4 ≤ nextWidth (columnSum a V) V
      rw [hnextA]
      exact hW4
    · exact (hagreeA 0 (by omega)).trans hqE0
    · exact (hagreeA 1 (by omega)).trans hqE1
    · exact (hagreeA 2 (by omega)).trans hqE2
    · exact (hagreeA 3 (by omega)).trans hqE3
  have hgrown : Grown10691 qa V := by
    rcases source_10691_cases qa V haA hraw with hng | hg
    · exact False.elim
        (numeric_after_three_no_53410 n (t-2) hn hageA a V ha hng.2)
    · exact hg
  obtain ⟨hV6,hgA,hqA0,hqA1,hqA2,hqA3,
    hAc1,hAc2,hAc3,hAc4,hAb1,hAb2,hAb3,hAb4⟩ := hgrown
  have hgwidth : nextWidth qa V = V+1 := by simp [nextWidth,hgA]
  have hWV : W = V+1 := hnextA.symm.trans hgwidth
  have hiA4 : 4 < V := by omega
  have hidxA4 : V-1-4 = V-5 := by omega
  have hsumA4 : V-4+1 = V-3 := by omega
  have hA4 : nextColumns qa V 4 = qe 4 := hagreeA 4 hiE4
  have hE4 : nextColumns qe W 4 = r := (hagreeE 4 hiD4).trans hD4
  have cellA4 : GCell (qe 4) 9 1 0 (qa 4) (carry qa 5) 0 (carry qa (V-5)) := by
    simpa only [hidxA4,hsumA4,hA4,hqA3,hAc4,hAb3,hAb4]
      using actual_g_cell qa V 4 haA (by decide) hiA4 hgA
  have hqe4ge9 := grow_fifth_ge_nine (qe 4) (qa 4) (carry qa 5)
    (carry qa (V-5)) cellA4
  have cellE4 : GCell r 1 0 0 (qe 4) (carry qe 5)
      (carry qe (W-4)) (carry qe (W-5)) := by
    simpa only [hidxE4,hsumE4,hE4,hqE3,hEc4,hEb3]
      using actual_g_cell qe W 4 haE (by decide) hiE4 hgE
  obtain ⟨hqE4,hEc5,hEb4⟩ := current_fifth r (qe 4) (carry qe 5)
    (carry qe (W-4)) (carry qe (W-5)) hr0 hr1 hqe4ge9 cellE4
  obtain ⟨hqA4,hAc5⟩ := grandparent_fifth r (qa 4) (carry qa 5)
    (carry qa (V-5)) hr0 (by simpa only [hqE4] using cellA4)
  have hpre : [qe 0,qe 1,qe 2,qe 3,qe 4] = [10,6,9,1,r+8] := by
    rw [hqE0,hqE1,hqE2,hqE3,hqE4]
  have hgrand : [qa 0,qa 1,qa 2,qa 3,qa 4] = [9,16,11,9,r-2] := by
    rw [hqA0,hqA1,hqA2,hqA3,hqA4]
  exact ⟨hV6,hW7,hWV,hLW,hpre,hgrand,hgA,hgE,
    hAc1,hAc2,hAc3,hAc4,hAc5,hAb1,hAb2,hAb3,hAb4,
    hEc1,hEc2,hEc3,hEc4,hEc5,hEb1,hEb2,hEb3,hEb4⟩

/-- The selected witnesses occur at the two exact predecessor times. -/
theorem numeric_after_five_exists
    (n t : Nat) (hn : 0 < n) (ht : 5 ≤ t)
    (d : Nat → Nat) (L r : Nat)
    (hd : Canonical (orbit n t) d L)
    (hL : 6 ≤ L) (hr0 : 6 ≤ r) (hr1 : r ≤ 9)
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4] = [1,7,15,10,r]) :
    ∃ (a e : Nat → Nat) (V W : Nat),
      Canonical (orbit n (t-2)) a V ∧ Canonical (orbit n (t-1)) e W ∧
      FifthHistory a e V W L r := by
  obtain ⟨a,V,ha⟩ := canonical_exists (orbit n (t-2)) (orbit_positive n hn (t-2))
  obtain ⟨e,W,he⟩ := canonical_exists (orbit n (t-1)) (orbit_positive n hn (t-1))
  exact ⟨a,e,V,W,ha,he,numeric_after_five n t hn ht a e d V W L r
    ha he hd hL hr0 hr1 hcurrent⟩

/-- The accepted actual196 width bound removes the positive-orbit age premise. -/
theorem actual196_history
    (t : Nat) (a e d : Nat → Nat) (V W L r : Nat)
    (ha : Canonical (orbit 196 (t-2)) a V)
    (he : Canonical (orbit 196 (t-1)) e W)
    (hd : Canonical (orbit 196 t) d L)
    (hL : 6 ≤ L) (hr0 : 6 ≤ r) (hr1 : r ≤ 9)
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4] = [1,7,15,10,r]) :
    FifthHistory a e V W L r := by
  obtain ⟨f,N,hf,_hlower,hupper⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  obtain ⟨hwidth,_hcolumns⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (orbit 196 t) f d N L hf hd
  have ht : 5 ≤ t := by omega
  exact numeric_after_five 196 t (by decide) ht a e d V W L r
    ha he hd hL hr0 hr1 hcurrent

#print axioms numeric_after_five
#print axioms numeric_after_five_exists
#print axioms actual196_history
end P196.Direct196Nongrowth.TenFifthSamePredecessors
