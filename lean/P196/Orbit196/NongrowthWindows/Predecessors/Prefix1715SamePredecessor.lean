import P196.Orbit196.NongrowthWindows.Predecessors.Prefix10618Ancestry
import P196.Orbit196.NongrowthWindows.Predecessors.Prefix17159AfterFive

/-!
Same-predecessor incoming interface for positive ordinary orbit rows with
paired head1,7,15 and fourth at most17.
The Prefix10618Ancestry import is a CONTINGENT, UNACCEPTED dependency at
source checkpoint43b7dc9af8be449896476268ae61091a299979cd.
No theorem in this file is accepted until both that import and this target
have passed the strict native gate.
The private actual carry cells and first-three scalar proofs below are copied
unchanged from accepted OuterOne1715NeighborFifth source3a0fae84b42dbfe63d06c5f6de5140f4a1e1b6bf,
acceptance2f402971356d9424b434a575d1e7cc8346254d50.
-/
namespace P196.Direct196Nongrowth.Prefix1715SamePredecessor
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The same physical predecessor word, its width and its actual carry ports. -/
def Incoming (q : Nat → Nat) (W N w : Nat) : Prop :=
  4 ≤ W ∧ N = W+1 ∧ carry q W = 1 ∧
  q 0 = 10 ∧ q 1 = 6 ∧ q 2 = 9 ∧ q 3 + 9 = w ∧
  carry q 1 = 1 ∧ carry q 2 = 0 ∧ carry q 3 = 0 ∧ carry q 4 = 0 ∧
  carry q (W-1) = 0 ∧ carry q (W-2) = 0 ∧ carry q (W-3) = 0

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

private theorem fourth_nine (out x u v : Nat)
    (h : GCell out 9 0 0 x u 0 v) : x + 9 = out ∧ u = 0 := by
  rcases h with ⟨hx, hu, hb, hv, huq, hbq, he⟩
  have hsmall : x + v < 10 := by omega
  have hu0 : u = 0 := by omega
  exact ⟨by omega, hu0⟩

private theorem fourth_eighteen (out u b v : Nat)
    (h : GCell out 18 1 1 18 u b v) : out = 18 := by
  rcases h with ⟨hx, hu, hb, hv, huq, hbq, he⟩
  have hu1 : u = 1 := by omega
  have hb1 : b = 1 := by omega
  omega

private theorem source_coordinates
    (q : Nat → Nat) (W : Nat) (ha : Admissible W q) (hW : 4 ≤ W)
    (h0 : nextColumns q W 0 = 1) (h1 : nextColumns q W 1 = 7)
    (h2 : nextColumns q W 2 = 15) (hfourth : nextColumns q W 3 ≤ 17)
    (hno : ¬ Prefix q W 10 15 18)
    (hforce : q 0 = 10 → q 1 = 6 → q 2 = 18 → q 3 = 18) :
    Incoming q W (nextWidth q W) (nextColumns q W 3) := by
  have hW3 : 3 ≤ W := by omega
  have hi1 : 1 < W := by omega
  have hi2 : 2 < W := by omega
  have hi3 : 3 < W := by omega
  have hidx1 : W-1-1 = W-2 := by omega
  have hidx2 : W-1-2 = W-3 := by omega
  have hidx3 : W-1-3 = W-4 := by omega
  have hsum1 : W-1+1 = W := by omega
  have hsum2 : W-2+1 = W-1 := by omega
  have hsum3 : W-3+1 = W-2 := by omega
  have hb := carry_bounded q W ha.2.2.1 W (Nat.le_refl W)
  have hg : carry q W = 1 := by
    by_cases hz : carry q W = 0
    · have houter := DecimalPrefixObstruction.no_overflow_outer_ge_two q W ha hz
      omega
    · omega
  have hwidth : nextWidth q W = W+1 := by simp [nextWidth, hg]
  obtain ⟨hq0,hc1⟩ := outer1 (q 0) (carry q 1) (carry q (W-1))
    (by simpa only [h0] using actual_outer_cell q W ha hg)
  have cell1 : GCell 7 10 1 1 (q 1) (carry q 2)
      (carry q (W-1)) (carry q (W-2)) := by
    simpa only [hidx1,hsum1,hg,h1,hq0,hc1]
      using actual_g_cell q W 1 ha (by decide) hi1 hg
  have hsecond := second7 (q 1) (carry q 2) (carry q (W-1))
    (carry q (W-2)) cell1
  rcases hsecond with ⟨hq1,hc2,hb1⟩ | ⟨hq1,hc2,hb1⟩
  · have cell2 : GCell 15 6 0 0 (q 2) (carry q 3)
        (carry q (W-2)) (carry q (W-3)) := by
      simpa only [hidx2,hsum2,h2,hq1,hc2,hb1]
        using actual_g_cell q W 2 ha (by decide) hi2 hg
    rcases third6 (q 2) (carry q 3) (carry q (W-2)) (carry q (W-3)) cell2 with
        ⟨hq2,hc3,hb2,hb3⟩ | ⟨hq2,hc3,hb2⟩
    · have cell3 : GCell (nextColumns q W 3) 9 0 0 (q 3) (carry q 4) 0
          (carry q (W-4)) := by
        simpa only [hidx3,hsum3,hq2,hc3,hb2,hb3]
          using actual_g_cell q W 3 ha (by decide) hi3 hg
      obtain ⟨hfour,hc4⟩ := fourth_nine (nextColumns q W 3) (q 3)
        (carry q 4) (carry q (W-4)) cell3
      exact ⟨hW,hwidth,hg,hq0,hq1,hq2,hfour,hc1,hc2,hc3,hc4,hb1,hb2,hb3⟩
    · have hq3 := hforce hq0 hq1 hq2
      have cell3 : GCell (nextColumns q W 3) 18 1 1 18 (carry q 4)
          (carry q (W-3)) (carry q (W-4)) := by
        simpa only [hidx3,hsum3,hq2,hc3,hb2,hq3]
          using actual_g_cell q W 3 ha (by decide) hi3 hg
      have heighteen := fourth_eighteen (nextColumns q W 3) (carry q 4)
        (carry q (W-3)) (carry q (W-4)) cell3
      have hbad : 18 ≤ 17 := heighteen ▸ hfourth
      exact False.elim ((by decide : ¬ (18 ≤ 17)) hbad)
  · have cell2 : GCell 15 15 1 1 (q 2) (carry q 3)
        (carry q (W-2)) (carry q (W-3)) := by
      simpa only [hidx2,hsum2,h2,hq1,hc2,hb1]
        using actual_g_cell q W 2 ha (by decide) hi2 hg
    obtain ⟨hq2,_hc3,_hb2⟩ := third15 (q 2) (carry q 3)
      (carry q (W-2)) (carry q (W-3)) cell2
    exact False.elim (hno ⟨hW3,hq0,hq1,hq2⟩)

/-- A late positive orbit row with head1,7,15 has this same canonical predecessor. -/
theorem numeric_after_five
    (n t : Nat) (hn : 0 < n) (ht : 5 ≤ t)
    (e d : Nat → Nat) (W L : Nat)
    (hs : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 1) (h1 : columnSum d L 1 = 7)
    (h2 : columnSum d L 2 = 15) (h3 : columnSum d L 3 ≤ 17) :
    Incoming (columnSum e W) W L (columnSum d L 3) := by
  have hshift : t-1+1 = t := by omega
  have hstep : step (orbit n (t-1)) = orbit n t := by
    change orbit n (t-1+1) = orbit n t
    rw [hshift]
  have htarget : Canonical (step (orbit n (t-1))) d L := by
    rw [hstep]
    exact hd
  let q := columnSum e W
  have ha : Admissible W q :=
    NormalizationBridge.canonical_admissible (orbit n (t-1)) e W hs
  obtain ⟨f,hf,hrep⟩ := representation_next (orbit n (t-1)) e q W hs (fun _ _ => rfl)
  obtain ⟨hw,hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step (orbit n (t-1))) f d (nextWidth q W) L hf htarget
  have hagree (i : Nat) (hi : i < L) :
      nextColumns q W i = columnSum d L i :=
    (hrep i (by omega)).symm.trans (hcols i (by omega))
  have h0' : nextColumns q W 0 = 1 := (hagree 0 (by omega)).trans h0
  have h1' : nextColumns q W 1 = 7 := (hagree 1 (by omega)).trans h1
  have h2' : nextColumns q W 2 = 15 := (hagree 2 (by omega)).trans h2
  have hthree : Prefix (nextColumns q W) (nextWidth q W) 1 7 15 :=
    ⟨by omega,h0',h1',h2'⟩
  have hW4 := input_width_ge_four q W 1 7 15 ha hthree (by decide) (by decide)
  have hfourth : nextColumns q W 3 ≤ 17 := by
    rw [hagree 3 (by omega)]
    exact h3
  have hno : ¬ Prefix q W 10 15 18 :=
    P196.Direct196Nongrowth.Prefix17159RemainingAncestry.numeric_after_one_no_101518
      n (t-1) hn (by omega) e W hs
  have hforce (hq0 : q 0 = 10) (hq1 : q 1 = 6) (hq2 : q 2 = 18) : q 3 = 18 :=
    P196.Direct196Nongrowth.Prefix10618Ancestry.numeric_after_four
      n (t-1) hn (by omega) e W hs hW4 hq0 hq1 hq2
  have hraw := source_coordinates q W ha hW4 h0' h1' h2' hfourth hno hforce
  rw [hw, hagree 3 (by omega)] at hraw
  exact hraw

/-- The predecessor witness is the actual orbit row at time t−1. -/
theorem numeric_after_five_exists
    (n t : Nat) (hn : 0 < n) (ht : 5 ≤ t)
    (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 1) (h1 : columnSum d L 1 = 7)
    (h2 : columnSum d L 2 = 15) (h3 : columnSum d L 3 ≤ 17) :
    ∃ (e : Nat → Nat) (W : Nat), Canonical (orbit n (t-1)) e W ∧
      Incoming (columnSum e W) W L (columnSum d L 3) := by
  obtain ⟨e,W,hs⟩ := canonical_exists (orbit n (t-1)) (orbit_positive n hn (t-1))
  exact ⟨e,W,hs,numeric_after_five n t hn ht e d W L hs hd hL h0 h1 h2 h3⟩

/-- Accepted early-time facts remove the time restriction for the actual196 orbit. -/
theorem actual196_same_predecessor
    (t : Nat) (e d : Nat → Nat) (W L : Nat)
    (hs : Canonical (orbit 196 (t-1)) e W)
    (hd : Canonical (orbit 196 t) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 1) (h1 : columnSum d L 1 = 7)
    (h2 : columnSum d L 2 = 15) (h3 : columnSum d L 3 ≤ 17) :
    Incoming (columnSum e W) W L (columnSum d L 3) := by
  by_cases ht : 5 ≤ t
  · exact numeric_after_five 196 t (by decide) ht e d W L hs hd hL h0 h1 h2 h3
  · exact False.elim
      ((P196.Direct196Nongrowth.Prefix17159AfterFive.actual196_before_five_outer_ne_one
        t (by omega) d L hd) h0)

#print axioms numeric_after_five
#print axioms numeric_after_five_exists
#print axioms actual196_same_predecessor

end P196.Direct196Nongrowth.Prefix1715SamePredecessor
