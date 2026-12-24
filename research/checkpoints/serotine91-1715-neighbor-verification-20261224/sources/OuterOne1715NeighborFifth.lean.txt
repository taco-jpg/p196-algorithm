import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction
import P196.Direct196Nongrowth.Prefix17159AfterFive

/-! Incoming fifth-coordinate bounds for actual successor prefixes(1,7,15,w),
10≤w≤14. One common source, its recursive carries, and finite widths
remain explicit. Source-only checkpoint pending strict verification. -/
namespace P196.Direct196Nongrowth.OuterOne1715NeighborFifth
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private def OuterCell (out x u b : Nat) : Prop :=
  x ≤ 18 ∧ u ≤ 1 ∧ b ≤ 1 ∧
  u = x/10 ∧ 1 = (x+b)/10 ∧ out + 10*u = x+1

private def GCell (out prev l back x u b v : Nat) : Prop :=
  x ≤ 18 ∧ u ≤ 1 ∧ b ≤ 1 ∧ v ≤ 1 ∧
  u = (x+l)/10 ∧ b = (x+v)/10 ∧
  out + 10*(u+back) = x+prev+l+b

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

private theorem outer1 (x u b : Nat) (h : OuterCell 1 x u b) :
    x = 10 ∧ u = 1 := by
  rcases h with ⟨hx, hu, hb, huq, hbq, he⟩
  by_cases hu0 : u = 0
  · omega
  · have hu1 : u = 1 := by omega
    exact ⟨by omega, hu1⟩

private theorem second7 (x u b v : Nat) (h : GCell 7 10 1 1 x u b v) :
    (x = 6 ∧ u = 0 ∧ b = 0) ∨ (x = 15 ∧ u = 1 ∧ b = 1) := by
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

private theorem third6 (x u b v : Nat) (h : GCell 15 6 0 0 x u b v) :
    (x = 9 ∧ u = 0 ∧ b = 0 ∧ v = 0) ∨
      (x = 18 ∧ u = 1 ∧ b = 1) := by
  rcases h with ⟨hx, hu, hb, hv, huq, hbq, he⟩
  by_cases hb0 : b = 0
  · left
    have hsmall : x + v < 10 := by omega
    have hu0 : u = 0 := by omega
    exact ⟨by omega, hu0, hb0, by omega⟩
  · right
    have hb1 : b = 1 := by omega
    have hlarge : 10 ≤ x + v := by omega
    have hu1 : u = 1 := by omega
    exact ⟨by omega, hu1, hb1⟩

private theorem third15 (x u b v : Nat) (h : GCell 15 15 1 1 x u b v) :
    x = 18 ∧ u = 1 ∧ b = 1 := by
  rcases h with ⟨hx, hu, hb, hv, huq, hbq, he⟩
  by_cases hb0 : b = 0
  · omega
  · have hb1 : b = 1 := by omega
    have hlarge : 10 ≤ x + v := by omega
    have hu1 : u = 1 := by omega
    exact ⟨by omega, hu1, hb1⟩

private theorem fourth9 (w x u v : Nat) (_hlo : 10 ≤ w) (_hhi : w ≤ 14)
    (h : GCell w 9 0 0 x u 0 v) :
    x + 9 = w ∧ u = 0 := by
  rcases h with ⟨hx, hu, hb, hv, huq, hbq, he⟩
  have hsmall : x + v < 10 := by omega
  have hu0 : u = 0 := by omega
  exact ⟨by omega, hu0⟩

private theorem fourth18 (w x u b v : Nat) (hlo : 10 ≤ w) (hhi : w ≤ 14)
    (h : GCell w 18 1 1 x u b v) :
    (x + 9 = w ∧ u = 0) ∨ (x = w ∧ u = 1) := by
  rcases h with ⟨hx, hu, hb, hv, huq, hbq, he⟩
  by_cases hb0 : b = 0
  · left
    have hsmall : x + v < 10 := by omega
    have hu0 : u = 0 := by omega
    exact ⟨by omega, hu0⟩
  · right
    have hb1 : b = 1 := by omega
    have hlarge : 10 ≤ x + v := by omega
    have hu1 : u = 1 := by omega
    exact ⟨by omega, hu1⟩

private theorem delay_bounds (w x v : Nat) (hlo : 10 ≤ w) (hhi : w ≤ 14)
    (hv : v ≤ 1) (h : x + 9 = w ∨ x = w) :
    w ≤ (x + v) % 10 + 10 ∧ (x + v) % 10 ≤ w - 8 := by
  rcases h with h | h
  · have hsmall : x + v < 10 := by omega
    rw [Nat.mod_eq_of_lt hsmall]
    constructor <;> omega
  · have hdiv : (x + v) / 10 = 1 := by omega
    have hsum := Nat.mod_add_div (x + v) 10
    rw [hdiv] at hsum
    constructor <;> omega


private theorem neighbor_target_width (p : Nat → Nat) (N w : Nat)
    (ha : Admissible N p) (hN : 4 ≤ N)
    (h0 : p 0 = 1) (h1 : p 1 = 7) (h2 : p 2 = 15) (h3 : p 3 = w)
    (hwlo : 10 ≤ w) (hwhi : w ≤ 14) : 7 ≤ N := by
  by_cases hwide : 7 ≤ N
  · exact hwide
  · have hcases : N = 4 ∨ N = 5 ∨ N = 6 := by omega
    rcases hcases with hfour | hfive | hsix
    · have hs := ha.2.2.2.1 0 (by omega)
      have he : p 0 = p 3 := by simpa only [hfour] using hs
      omega
    · have hs := ha.2.2.2.1 1 (by omega)
      have he : p 1 = p 3 := by simpa only [hfive] using hs
      omega
    · have hs := ha.2.2.2.1 2 (by omega)
      have he : p 2 = p 3 := by simpa only [hsix] using hs
      omega

private theorem neighbor_source_width (q : Nat → Nat) (L w : Nat)
    (ha : Admissible L q) (hL : 6 ≤ L)
    (hwlo : 10 ≤ w) (hwhi : w ≤ 14)
    (hq2 : q 2 = 9 ∨ q 2 = 18)
    (hq3 : q 3 + 9 = w ∨ q 3 = w) : 7 ≤ L := by
  by_cases hwide : 7 ≤ L
  · exact hwide
  · have hwidth : L = 6 := by omega
    have hs := ha.2.2.2.1 2 (by omega)
    have he : q 2 = q 3 := by simpa only [hwidth] using hs
    rcases hq2 with hsmall | hlarge <;>
      rcases hq3 with hleft | hright <;> omega

private theorem add_delay_bounds (w a delay out : Nat)
    (hwlo : 10 ≤ w) (ha : a ≤ 9)
    (hlo : w ≤ delay + 10) (hhi : delay ≤ w - 8)
    (he : out = a + delay) :
    w ≤ out + 10 ∧ out ≤ w + 1 := by
  omega

/-- A genuine successor with fourth coefficient between10 and14 retains
one actual predecessor throughout. Its fifth bounds use the actual
delayed high digit. -/
theorem output_prefix_1715_neighbor_fifth_bounds
    (q : Nat → Nat) (L w : Nat)
    (ha : Admissible L q) (hN : 4 ≤ nextWidth q L)
    (h0 : nextColumns q L 0 = 1) (h1 : nextColumns q L 1 = 7)
    (h2 : nextColumns q L 2 = 15) (h3 : nextColumns q L 3 = w)
    (hwlo : 10 ≤ w) (hwhi : w ≤ 14) :
    carry q L = 1 ∧ 7 ≤ L ∧ q 0 = 10 ∧
      ((q 1 = 6 ∧ carry q 2 = 0 ∧ carry q (L-1) = 0) ∨
       (q 1 = 15 ∧ carry q 2 = 1 ∧ carry q (L-1) = 1)) ∧
      ((q 2 = 9 ∧ carry q 3 = 0 ∧ carry q (L-2) = 0 ∧
          carry q (L-3) = 0) ∨
       (q 2 = 18 ∧ carry q 3 = 1 ∧ carry q (L-2) = 1)) ∧
      ((q 3 + 9 = w ∧ carry q 4 = 0) ∨
       (q 3 = w ∧ carry q 4 = 1)) ∧
      w ≤ nextColumns q L 4 + 10 ∧ nextColumns q L 4 ≤ w + 1 := by
  have hwide := neighbor_target_width (nextColumns q L) (nextWidth q L) w
    (NormalizationBridge.admissible_next q L ha) hN h0 h1 h2 h3 hwlo hwhi
  have hL := input_six L (nextWidth q L) hwide (next_width_le_succ q L)
  have hi1 : 1 < L := Nat.lt_of_lt_of_le (by decide : 1 < 6) hL
  have hi2 : 2 < L := Nat.lt_of_lt_of_le (by decide : 2 < 6) hL
  have hi3 : 3 < L := Nat.lt_of_lt_of_le (by decide : 3 < 6) hL
  have hi4 : 4 < L := Nat.lt_of_lt_of_le (by decide : 4 < 6) hL
  obtain ⟨hidx1,hidx2,hidx3,hsum1,hsum2,hsum3⟩ := mirror_indices L hL
  have hb := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  have hg : carry q L = 1 := by
    by_cases hz : carry q L = 0
    · have houter := DecimalPrefixObstruction.no_overflow_outer_ge_two q L ha hz
      omega
    · omega
  obtain ⟨hq0,hc1⟩ := outer1 (q 0) (carry q 1) (carry q (L-1))
    (by simpa only [h0] using actual_outer_cell q L ha hg)
  have cell1 : GCell 7 10 1 1 (q 1) (carry q 2)
      (carry q (L-1)) (carry q (L-2)) := by
    simpa only [hidx1,hsum1,hg,h1,hq0,hc1]
      using actual_g_cell q L 1 ha (by decide) hi1 hg
  have hsecond := second7 (q 1) (carry q 2) (carry q (L-1))
    (carry q (L-2)) cell1

  have hthird :
      (q 2 = 9 ∧ carry q 3 = 0 ∧ carry q (L-2) = 0 ∧
          carry q (L-3) = 0) ∨
      (q 2 = 18 ∧ carry q 3 = 1 ∧ carry q (L-2) = 1) := by
    rcases hsecond with ⟨hq1,hc2,hb1⟩ | ⟨hq1,hc2,hb1⟩
    · have cell2 : GCell 15 6 0 0 (q 2) (carry q 3)
          (carry q (L-2)) (carry q (L-3)) := by
        simpa only [hidx2,hsum2,h2,hq1,hc2,hb1]
          using actual_g_cell q L 2 ha (by decide) hi2 hg
      exact third6 (q 2) (carry q 3) (carry q (L-2)) (carry q (L-3)) cell2
    · have cell2 : GCell 15 15 1 1 (q 2) (carry q 3)
          (carry q (L-2)) (carry q (L-3)) := by
        simpa only [hidx2,hsum2,h2,hq1,hc2,hb1]
          using actual_g_cell q L 2 ha (by decide) hi2 hg
      exact Or.inr (third15 (q 2) (carry q 3) (carry q (L-2))
        (carry q (L-3)) cell2)
  have hfourth :
      (q 3 + 9 = w ∧ carry q 4 = 0) ∨
      (q 3 = w ∧ carry q 4 = 1) := by
    rcases hthird with ⟨hq2,hc3,hb2,hb3⟩ | ⟨hq2,hc3,hb2⟩
    · have cell3 : GCell w 9 0 0 (q 3) (carry q 4) 0
          (carry q (L-4)) := by
        simpa only [hidx3,hsum3,h3,hq2,hc3,hb2,hb3]
          using actual_g_cell q L 3 ha (by decide) hi3 hg
      exact Or.inl (fourth9 w (q 3) (carry q 4) (carry q (L-4))
        hwlo hwhi cell3)
    · have cell3 : GCell w 18 1 1 (q 3) (carry q 4)
          (carry q (L-3)) (carry q (L-4)) := by
        simpa only [hidx3,hsum3,h3,hq2,hc3,hb2]
          using actual_g_cell q L 3 ha (by decide) hi3 hg
      exact fourth18 w (q 3) (carry q 4) (carry q (L-3))
        (carry q (L-4)) hwlo hwhi cell3
  have hq2 : q 2 = 9 ∨ q 2 = 18 := hthird.elim
    (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hq3 : q 3 + 9 = w ∨ q 3 = w := hfourth.elim
    (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hL7 := neighbor_source_width q L w ha hL hwlo hwhi hq2 hq3
  have hb4 := carry_bounded q L ha.2.2.1 (L-4) (Nat.sub_le L 4)
  have hd := delay_bounds w (q 3) (carry q (L-4)) hwlo hwhi hb4 hq3
  have hdelay := folded_delay_update q L 3 hi3 ha.2.2.2.1
  rw [hidx3] at hdelay
  change extended q L (L-4) = (q 3 + carry q (L-4)) % 10 at hdelay
  have hdelbounds : w ≤ extended q L (L-4) + 10 ∧
      extended q L (L-4) ≤ w-8 := by
    simpa only [hdelay] using hd
  have hmod : (q 4 + carry q 4) % 10 ≤ 9 :=
    Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 10))
  have hfifth := add_delay_bounds w ((q 4 + carry q 4) % 10)
    (extended q L (L-4)) (nextColumns q L 4) hwlo hmod
    hdelbounds.1 hdelbounds.2 (folded_emission_overflow q L 4 hi4 hg)
  exact ⟨hg,hL7,hq0,hsecond,hthird,hfourth,hfifth.1,hfifth.2⟩

theorem canonical_prefix_1715_neighbor_fifth_bounds
    (n : Nat) (d e : Nat → Nat) (W N w : Nat)
    (hsource : Canonical n d W) (htarget : Canonical (step n) e N)
    (hN : 4 ≤ N) (h0 : columnSum e N 0 = 1) (h1 : columnSum e N 1 = 7)
    (h2 : columnSum e N 2 = 15) (h3 : columnSum e N 3 = w)
    (hwlo : 10 ≤ w) (hwhi : w ≤ 14) :
    8 ≤ N ∧ w ≤ columnSum e N 4 + 10 ∧ columnSum e N 4 ≤ w + 1 := by
  let q := columnSum d W
  have ha : Admissible W q :=
    NormalizationBridge.canonical_admissible n d W hsource
  obtain ⟨f,hf,hrep⟩ := representation_next n d q W hsource (fun _ _ => rfl)
  obtain ⟨hw,hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step n) f e (nextWidth q W) N hf htarget
  have hagree (i : Nat) (hi : i < N) :
      nextColumns q W i = columnSum e N i :=
    (hrep i (by omega)).symm.trans (hcols i (by omega))
  have hz : nextColumns q W 0 = 1 := by rw [hagree 0 (by omega),h0]
  have hone : nextColumns q W 1 = 7 := by rw [hagree 1 (by omega),h1]
  have htwo : nextColumns q W 2 = 15 := by rw [hagree 2 (by omega),h2]
  have hthree : nextColumns q W 3 = w := by rw [hagree 3 (by omega),h3]
  obtain ⟨hg,hW,_,_,_,_,hlo,hhi⟩ :=
    output_prefix_1715_neighbor_fifth_bounds q W w ha (by omega)
      hz hone htwo hthree hwlo hwhi
  have hwidth : nextWidth q W = W+1 := by simp [nextWidth,hg]
  have hwide : 8 ≤ N := by omega
  refine ⟨hwide,?_,?_⟩
  · rw [← hagree 4 (by omega)]
    exact hlo
  · rw [← hagree 4 (by omega)]
    exact hhi

theorem numeric_after_one_prefix_1715_neighbor_fifth_bounds
    (n t w : Nat) (hn : 0 < n) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 1) (h1 : columnSum d L 1 = 7)
    (h2 : columnSum d L 2 = 15) (h3 : columnSum d L 3 = w)
    (hwlo : 10 ≤ w) (hwhi : w ≤ 14) :
    8 ≤ L ∧ w ≤ columnSum d L 4 + 10 ∧ columnSum d L 4 ≤ w + 1 := by
  have hs : t-1+1 = t := by omega
  have he := LychrelCertificates.orbit_add n (t-1) 1
  rw [hs] at he
  obtain ⟨e,W,hsource⟩ := canonical_exists (orbit n (t-1)) (orbit_positive n hn _)
  have htarget : Canonical (step (orbit n (t-1))) d L := by
    change Canonical (orbit (orbit n (t-1)) 1) d L
    rw [← he]
    exact hd
  exact canonical_prefix_1715_neighbor_fifth_bounds (orbit n (t-1)) e d W L w
    hsource htarget hL h0 h1 h2 h3 hwlo hwhi

theorem actual196_prefix_1715_neighbor_fifth_bounds
    (t w : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 1) (h1 : columnSum d L 1 = 7)
    (h2 : columnSum d L 2 = 15) (h3 : columnSum d L 3 = w)
    (hwlo : 10 ≤ w) (hwhi : w ≤ 14) :
    8 ≤ L ∧ w ≤ columnSum d L 4 + 10 ∧ columnSum d L 4 ≤ w + 1 := by
  by_cases ht : 1 ≤ t
  · exact numeric_after_one_prefix_1715_neighbor_fifth_bounds
      196 t w (by decide) ht d L hd hL h0 h1 h2 h3 hwlo hwhi
  · have hearly :=
      P196.Direct196Nongrowth.Prefix17159AfterFive.actual196_before_five_outer_ne_one
        t (by omega) d L hd
    exact False.elim (hearly h0)

#print axioms output_prefix_1715_neighbor_fifth_bounds
#print axioms canonical_prefix_1715_neighbor_fifth_bounds
#print axioms numeric_after_one_prefix_1715_neighbor_fifth_bounds
#print axioms actual196_prefix_1715_neighbor_fifth_bounds
end P196.Direct196Nongrowth.OuterOne1715NeighborFifth
