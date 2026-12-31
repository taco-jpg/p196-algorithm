import P196.Direct196Nongrowth.TwoEntryPostReturnCarryCore

/-! SOURCE_ONLY_UNCOMPILED. A uniform exact carry transfer through three
SAME nongrowing ancestors and the retained growing q->h->p->g maps.
Every cut is an actual carry of a retained whole word. This establishes
necessary return constraints, not a branch exclusion or an orbit occurrence. -/
namespace Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
set_option autoImplicit false
set_option Elab.async false

def WeightedCut (a u v : Nat → Nat) (i : Nat) : Nat :=
  4 * carry a i + 2 * carry u i + carry v i

def ThreeNongrowingHistory (W : Nat) (a u v q : Nat → Nat) : Prop :=
  Admissible W a ∧ Admissible W u ∧ Admissible W v ∧ Admissible W q ∧
  carry a W = 0 ∧ carry u W = 0 ∧ carry v W = 0 ∧
  (∀ i, i < W → nextColumns a W i = u i) ∧
  (∀ i, i < W → nextColumns u W i = v i) ∧
  (∀ i, i < W → nextColumns v W i = q i)

def UpstreamColumnBalance
    (W : Nat) (a u v q : Nat → Nat) (i : Nat) : Prop :=
  q i + 10 * (WeightedCut a u v (i + 1) + WeightedCut a u v (W - i)) =
    8 * a i + WeightedCut a u v i + WeightedCut a u v (W - 1 - i)

def AncestralIn
    (W P : Nat) (a u v q h p : Nat → Nat) (i : Nat) : Nat :=
  4 * (WeightedCut a u v i + WeightedCut a u v (W - 1 - i) +
    WeightedCut a u v (i - 1) + WeightedCut a u v (W - i)) +
  4 * (carry q i + carry q (W - i)) +
  2 * (carry h i + carry h (P - 1 - i)) +
  carry p i + carry p (P - 1 - i)

def AncestralOut
    (W P : Nat) (a u v q h p : Nat → Nat) (i : Nat) : Nat :=
  4 * (WeightedCut a u v (i + 1) + WeightedCut a u v (W - i) +
    WeightedCut a u v i + WeightedCut a u v (W - i + 1)) +
  4 * (carry q (i + 1) + carry q (W - i + 1)) +
  2 * (carry h (i + 1) + carry h (P - i)) +
  carry p (i + 1) + carry p (P - i)

def AncestralColumnBalance
    (W P : Nat) (a u v q h p g : Nat → Nat) (i : Nat) : Prop :=
  UpstreamColumnBalance W a u v q i ∧
  UpstreamColumnBalance W a u v q (i - 1) ∧
  AllIncomingBalance W P q h p g i ∧
  AncestralIn W P a u v q h p i ≤ 126 ∧
  AncestralOut W P a u v q h p i ≤ 126 ∧
  g i + 10 * AncestralOut W P a u v q h p i =
    32 * (a i + a (i - 1)) + AncestralIn W P a u v q h p i

def AdjacentAncestralBalance
    (W P : Nat) (a u v q h p g : Nat → Nat) (i : Nat) : Prop :=
  AncestralColumnBalance W P a u v q h p g i ∧
  AncestralColumnBalance W P a u v q h p g (i + 1) ∧
  32 * a (i + 1) + AncestralIn W P a u v q h p (i + 1) +
      10 * AncestralOut W P a u v q h p i + g i =
    32 * a (i - 1) + AncestralIn W P a u v q h p i +
      10 * AncestralOut W P a u v q h p (i + 1) + g (i + 1)

def AncestralReturnData
    (W P : Nat) (a u v q h p g : Nat → Nat) (j r : Nat) : Prop :=
  FirstGReturn P g j r ∧ FirstReturnColumn P g r ∧
  (∀ i, j < i → i < r →
    ZeroCarryCorridorCell P g i ∧ AllIncomingBalance W P q h p g i) ∧
  ((r < W ∧ AllIncomingBalance W P q h p g r) ∨
    (r = W ∧ h r = h 0 ∧ p r = p 0 ∧ g r = g 0 ∧
      h r + 10 * carry q 1 = q 0 + 1)) ∧
  (FirstGReturn P g j r ∧ FirstReturnColumn P g r ∧
    (r = W ∨
      (r + 1 < P ∧ NextReturnCell P g r ∧
        (15 ≤ g r → g (r + 1) = 9 →
          g r = 18 ∧ UpperNineAt P g (r + 1) ∧
          nextColumns g P (r + 1) = 9 ∧ EighteenNinePFamily P p r) ∧
        ((r + 1 < W ∧ AdjacentQJoin W P q h p g r ∧
            AllIncomingBalance W P q h p g r ∧
            AllIncomingBalance W P q h p g (r + 1)) ∨
          (r + 1 = W ∧ h (r + 1) = h 0 ∧ p (r + 1) = p 0 ∧
            g (r + 1) = g 0 ∧
            h (r + 1) + 10 * carry q 1 = q 0 + 1))))) ∧
  ThreeNongrowingHistory W a u v q ∧
  (∀ i, i ≤ W → WeightedCut a u v i ≤ 7) ∧
  (∀ i, i < W → UpstreamColumnBalance W a u v q i) ∧
  (∀ i, 0 < i → i < W → AncestralColumnBalance W P a u v q h p g i) ∧
  (∀ i, 0 < i → i + 1 < W → AdjacentAncestralBalance W P a u v q h p g i) ∧
  (r + 1 < W → 15 ≤ g r → g (r + 1) = 9 →
    g r = 18 ∧
    32 * a (r + 1) + AncestralIn W P a u v q h p (r + 1) +
        10 * AncestralOut W P a u v q h p r + 9 =
      32 * a (r - 1) + AncestralIn W P a u v q h p r +
        10 * AncestralOut W P a u v q h p (r + 1))

theorem weighted_cut_bound
    (W : Nat) (a u v q : Nat → Nat) (i : Nat)
    (history : ThreeNongrowingHistory W a u v q) (hi : i ≤ W) :
    WeightedCut a u v i ≤ 7 := by
  have ba := carry_bounded a W history.1.2.2.1 i hi
  have bu := carry_bounded u W history.2.1.2.2.1 i hi
  have bv := carry_bounded v W history.2.2.1.2.2.1 i hi
  dsimp only [WeightedCut]
  omega

theorem upstream_column_balance
    (W : Nat) (a u v q : Nat → Nat) (i : Nat)
    (history : ThreeNongrowingHistory W a u v q) (hi : i < W) :
    UpstreamColumnBalance W a u v q i := by
  rcases history with ⟨ha, hu, hv, _hq, ea, eu, ev, au, uv, vq⟩
  have A := next_column_no_overflow a W i hi ha.2.2.2.1 ea
  have U := next_column_no_overflow u W i hi hu.2.2.2.1 eu
  have V := next_column_no_overflow v W i hi hv.2.2.2.1 ev
  rw [au i hi] at A
  rw [uv i hi] at U
  rw [vq i hi] at V
  dsimp only [UpstreamColumnBalance, WeightedCut]
  omega

theorem ancestral_column_balance
    (W P : Nat) (a u v q h p g : Nat → Nat) (i : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (history : ThreeNongrowingHistory W a u v q)
    (hi0 : 0 < i) (hi : i < W) :
    AncestralColumnBalance W P a u v q h p g i := by
  have width := ctx.1
  have current := upstream_column_balance W a u v q i history hi
  have prior := upstream_column_balance W a u v q (i - 1) history (by omega)
  have incoming := all_incoming_balance W P q h p g i ctx hi0 hi
  have k0 := weighted_cut_bound W a u v q i history (by omega)
  have k1 := weighted_cut_bound W a u v q (W - 1 - i) history (by omega)
  have k2 := weighted_cut_bound W a u v q (i - 1) history (by omega)
  have k3 := weighted_cut_bound W a u v q (W - i) history (by omega)
  have k4 := weighted_cut_bound W a u v q (i + 1) history (by omega)
  have k5 := weighted_cut_bound W a u v q (W - i + 1) history (by omega)
  have qbits (n : Nat) (hn : n ≤ W) : carry q n ≤ 1 :=
    carry_bounded q W ctx.2.1.2.2.1 n hn
  have hbits (n : Nat) (hn : n ≤ P) : carry h n ≤ 1 :=
    carry_bounded h P ctx.2.2.2.2.1.2.2.1 n hn
  have pbits (n : Nat) (hn : n ≤ P) : carry p n ≤ 1 :=
    carry_bounded p P ctx.2.2.2.2.2.1.2.2.1 n hn
  have q0 := qbits i (by omega)
  have q1 := qbits (W - i) (by omega)
  have q2 := qbits (i + 1) (by omega)
  have q3 := qbits (W - i + 1) (by omega)
  have h0 := hbits i (by omega)
  have h1 := hbits (P - 1 - i) (by omega)
  have h2 := hbits (i + 1) (by omega)
  have h3 := hbits (P - i) (by omega)
  have p0 := pbits i (by omega)
  have p1 := pbits (P - 1 - i) (by omega)
  have p2 := pbits (i + 1) (by omega)
  have p3 := pbits (P - i) (by omega)
  have boundIn : AncestralIn W P a u v q h p i ≤ 126 := by
    dsimp only [AncestralIn]
    omega
  have boundOut : AncestralOut W P a u v q h p i ≤ 126 := by
    dsimp only [AncestralOut]
    omega
  refine ⟨current, prior, incoming, boundIn, boundOut, ?_⟩
  have ieq := incoming.2.2
  have ceq := current
  have peq := prior
  dsimp only [UpstreamColumnBalance] at ceq peq
  have index0 : i - 1 + 1 = i := by omega
  have index1 : W - (i - 1) = W - i + 1 := by omega
  have index2 : W - 1 - (i - 1) = W - i := by omega
  simp only [index0, index1, index2] at peq
  dsimp only [AncestralIn, AncestralOut]
  omega

theorem adjacent_ancestral_balance
    (W P : Nat) (a u v q h p g : Nat → Nat) (i : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (history : ThreeNongrowingHistory W a u v q)
    (hi0 : 0 < i) (hi : i + 1 < W) :
    AdjacentAncestralBalance W P a u v q h p g i := by
  have current := ancestral_column_balance W P a u v q h p g i
    ctx history hi0 (by omega)
  have following := ancestral_column_balance W P a u v q h p g (i + 1)
    ctx history (by omega) hi
  have eq0 := current.2.2.2.2.2
  have eq1 := following.2.2.2.2.2
  have index : i + 1 - 1 = i := by omega
  simp only [index] at eq1
  exact ⟨current, following, by omega⟩

theorem same_ancestral_return
    (W P : Nat) (a u v q h p g : Nat → Nat) (j : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (history : ThreeNongrowingHistory W a u v q)
    (hj : j < P) (exited : GrowingCoupledLowExit W P q h p g j) :
    GrowingCoupledLowExit W P q h p g j ∧
      ∃ r, AncestralReturnData W P a u v q h p g j r := by
  obtain ⟨retained, r, first, column, corridor, boundary⟩ :=
    same_first_return W P q h p g j ctx hj exited
  have post := same_post_return W P q h p g j r ctx first
  refine ⟨retained, r, first, column, corridor, boundary, post, history,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact weighted_cut_bound W a u v q i history hi
  · intro i hi
    exact upstream_column_balance W a u v q i history hi
  · intro i hi0 hi
    exact ancestral_column_balance W P a u v q h p g i ctx history hi0 hi
  · intro i hi0 hi
    exact adjacent_ancestral_balance W P a u v q h p g i ctx history hi0 hi
  · intro interior high nine
    have hr0 : 0 < r := by have := first.1; omega
    have width := ctx.1
    have old := ctx.2.2.2.2
    rcases old with ⟨_hah, _hap, hag, _hh, _hp, hout, _hhp, _hpg, guard⟩
    have cell := next_return_cell P g j r hag hout guard first (by omega)
    have forced := next_nine_after_high_return P g r cell high nine
    have joined := adjacent_ancestral_balance W P a u v q h p g r
      ctx history hr0 interior
    have eq := joined.2.2
    rw [forced.1, nine] at eq
    exact ⟨forced.1, by omega⟩

#print axioms WeightedCut
#print axioms ThreeNongrowingHistory
#print axioms UpstreamColumnBalance
#print axioms AncestralIn
#print axioms AncestralOut
#print axioms AncestralColumnBalance
#print axioms AdjacentAncestralBalance
#print axioms AncestralReturnData
#print axioms weighted_cut_bound
#print axioms upstream_column_balance
#print axioms ancestral_column_balance
#print axioms adjacent_ancestral_balance
#print axioms same_ancestral_return
end Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
