import P196.Actual196NongrowthAdjacency.ZeroGapCarryCompletion
import P196.Foundations.IncomingCarry

/-!
Exact coefficient criterion for the zero-gap forward family.

The supplied complete admissible source begins (9,9,10,9).
Its successor begins (10,9,0,0) exactly at the width-five exception,
or when its first non-nine interior coefficient is at most eight.

Existing IncomingCarry neutral-block propagation and actual-interval
transport are applied directly. The first interior reset is selected by
Std's verified finite List.findIdx API; no new generic carry lemma is added.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapInteriorMarker

open DecimalDigits FoldedDecimal Lychrel196
open OverflowCarryNormalization CarryHistory

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def InteriorLowMarker (q : Nat → Nat) (L : Nat) : Prop :=
  ∃ j, 4 ≤ j ∧ j < L-4 ∧ q j ≤ 8 ∧
    ∀ i, 4 ≤ i → i < j → q i = 9

/-- Reflection identifies a neutral trailing interval after the first
interior non-nine. Existing block APIs transport its actual carry. -/
private theorem first_interior_reset (q : Nat → Nat) (L j : Nat)
    (ha : Admissible L q)
    (hjlo : 4 ≤ j) (hjhi : j < L-4)
    (hne : q j ≠ 9)
    (hpre : ∀ i, 4 ≤ i → i < j → q i = 9) :
    carry q (L-4) = q j / 10 := by
  let r := L-1-j
  have hr : r < L-4 := by
    dsimp [r]
    omega
  have hqr : q r = q j :=
    (ha.2.2.2.1 j (by omega)).symm
  have hc := carry_bounded q L ha.2.2.1 r (by omega)
  have hqj := ha.2.2.1 j (by omega)
  have hreset : carry q (r+1) = q j / 10 := by
    change (q r + carry q r) / 10 = q j / 10
    rw [hqr]
    omega
  have htail : ∀ i, r < i → i < L-4 → q i = 9 := by
    intro i hri hi
    rw [ha.2.2.2.1 i (by omega)]
    apply hpre
    · omega
    · dsimp [r] at hri
      omega
  have hcnext := carry_bounded q L ha.2.2.1 (r+1) (by omega)
  have hn :=
    IncomingCarry.carryIn_nines
      (fun i => q ((r+1)+i)) (carry q (r+1))
      ((L-4)-(r+1)) hcnext
      (fun i hi => htail ((r+1)+i) (by omega) (by omega))
  rw [IncomingCarry.carryIn_actual_interval
    q (r+1) ((L-4)-(r+1))] at hn
  rw [show (r+1)+((L-4)-(r+1)) = L-4 by omega] at hn
  exact hn.trans hreset

/-- The empty or all-nine interior retains the actual entering carry one. -/
private theorem neutral_interior_carry_one
    (q : Nat → Nat) (L : Nat) (hL : 8 ≤ L)
    (h0 : q 0 = 9) (h1 : q 1 = 9)
    (h2 : q 2 = 10) (h3 : q 3 = 9)
    (hall : ∀ i, 4 ≤ i → i < L-4 → q i = 9) :
    carry q (L-4) = 1 := by
  have hc4 : carry q 4 = 1 := by
    simp [carry, h0, h1, h2, h3]
  have hn :=
    IncomingCarry.carryIn_nines
      (fun i => q (4+i)) (carry q 4) (L-8) (by omega)
      (fun i hi => hall (4+i) (by omega) (by omega))
  rw [IncomingCarry.carryIn_actual_interval q 4 (L-8)] at hn
  rw [show 4+(L-8) = L-4 by omega, hc4] at hn
  exact hn

/-- At every width at least eight, the zero-gap output is equivalent
to an outward-located low marker after an arbitrary neutral collar. -/
theorem long_zero_gap_iff_marker
    (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 8 ≤ L)
    (h0 : q 0 = 9) (h1 : q 1 = 9)
    (h2 : q 2 = 10) (h3 : q 3 = 9) :
    (4 ≤ nextWidth q L ∧
      nextColumns q L 0 = 10 ∧ nextColumns q L 1 = 9 ∧
      nextColumns q L 2 = 0 ∧ nextColumns q L 3 = 0) ↔
    InteriorLowMarker q L := by
  rw [ZeroGapCarryCompletion.source_prefix_zero_gap_iff
    q L ha (by omega) h0 h1 h2 h3]
  constructor
  · intro hb
    let p : Nat → Bool := fun i => decide (q (4+i) ≠ 9)
    let j := (List.range (L-8)).findIdx p
    have hpre : ∀ i, i < j → q (4+i) = 9 := by
      intro i hi
      have hs := List.not_of_lt_findIdx
        (p := p) (xs := List.range (L-8)) (i := i) hi
      simpa [p] using hs
    have hj : j < L-8 := by
      by_cases hlt : j < L-8
      · exact hlt
      · have hall : ∀ i, 4 ≤ i → i < L-4 → q i = 9 := by
          intro i hilo hihi
          have h := hpre (i-4) (by omega)
          simpa only [show 4+(i-4) = i by omega] using h
        have hc := neutral_interior_carry_one
          q L hL h0 h1 h2 h3 hall
        omega
    have hjList : j < (List.range (L-8)).length := by
      simpa only [List.length_range] using hj
    have hjn : q (4+j) ≠ 9 := by
      have hs := List.findIdx_getElem
        (p := p) (xs := List.range (L-8)) (w := hjList)
      simpa [p, j] using hs
    have hprefix :
        ∀ i, 4 ≤ i → i < 4+j → q i = 9 := by
      intro i hilo hihi
      have h := hpre (i-4) (by omega)
      simpa only [show 4+(i-4) = i by omega] using h
    have hc := first_interior_reset
      q L (4+j) ha (by omega) (by omega) hjn hprefix
    have hbound := ha.2.2.1 (4+j) (by omega)
    have hsmall : q (4+j) ≤ 8 := by omega
    exact ⟨4+j, by omega, by omega, hsmall, hprefix⟩
  · rintro ⟨j, hjlo, hjhi, hsmall, hpre⟩
    have hc := first_interior_reset
      q L j ha hjlo hjhi (by omega) hpre
    omega

/-- Complete finite-width criterion, including the sharp width-five case.
Widths four and six fail symmetry; width seven fails midpoint parity. -/
theorem zero_gap_iff_short_or_marker
    (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 4 ≤ L)
    (h0 : q 0 = 9) (h1 : q 1 = 9)
    (h2 : q 2 = 10) (h3 : q 3 = 9) :
    (4 ≤ nextWidth q L ∧
      nextColumns q L 0 = 10 ∧ nextColumns q L 1 = 9 ∧
      nextColumns q L 2 = 0 ∧ nextColumns q L 3 = 0) ↔
    L = 5 ∨ InteriorLowMarker q L := by
  by_cases h5 : L = 5
  · have hc1 : carry q 1 = 0 := by
      simp [carry, h0]
    have hin : carry q (L-4) = 0 := by
      simpa [h5] using hc1
    have hz :=
      (ZeroGapCarryCompletion.source_prefix_zero_gap_iff
        q L ha hL h0 h1 h2 h3).mpr hin
    constructor
    · intro _
      exact Or.inl h5
    · intro _
      exact hz
  · have h4 : L ≠ 4 := by
      intro hw
      have hs := ha.2.2.2.1 1 (by omega)
      have he : q 1 = q 2 := by
        simpa only [hw] using hs
      omega
    have h6 : L ≠ 6 := by
      intro hw
      have hs := ha.2.2.2.1 2 (by omega)
      have he : q 2 = q 3 := by
        simpa only [hw] using hs
      omega
    have h7 : L ≠ 7 := by
      intro hw
      have hc := ha.2.2.2.2 3 (by omega) (by omega)
      rw [h3] at hc
      omega
    have h8 : 8 ≤ L := by omega
    rw [long_zero_gap_iff_marker q L ha h8 h0 h1 h2 h3]
    constructor
    · intro hm
      exact Or.inr hm
    · intro h
      rcases h with he | hm
      · exact False.elim (h5 he)
      · exact hm

#print axioms long_zero_gap_iff_marker
#print axioms zero_gap_iff_short_or_marker

end P196.Actual196NongrowthAdjacency.ZeroGapInteriorMarker
