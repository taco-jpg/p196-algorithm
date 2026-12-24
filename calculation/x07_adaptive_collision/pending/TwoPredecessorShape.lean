import P196.X07AdaptiveZeros.TwoPredecessorOverflow

/-!
Pending research source.  Exact shape of the overflow branch two ordinary
additions before a regular target.  The carry chain is reused from
TwoPredecessorOverflow; no second induction over its neutral prefix is made.

The imported helper `regular_prefix_overflow_chain` is being extracted from
the frozen positivity proof without changing its existing endpoint statements.
This file must not be registered as verified before that dependency and this
source have both passed the ordinary build and official kernel replay.
-/
namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn

/-- The two central coefficients of the overflow predecessor are eighteen.
The alternative eight allowed by one emission is rejected by the actual
central carry, which is shared by both sides of the symmetric word. -/
theorem regular_prefix_overflow_centre (q : Nat → Nat) (L s : Nat)
    (ha : Admissible L q) (hs : 2≤s) (hL : L=2*s+2)
    (hg : carry q L=1) (hcentre : nextColumns q L s=8)
    (hchain : ∀ i, i<s →
      q i=9 ∧ carry q (i+1)=0 ∧ carry q (L-i)=1) :
    q s=18 ∧ q (s+1)=18 := by
  obtain ⟨hprev,hloPrev,hhiPrev⟩ := hchain (s-1) (by omega)
  have hlo : carry q s=0 := by
    simpa only [show s-1+1=s by omega] using hloPrev
  have hhi : carry q (L-s+1)=1 := by
    simpa only [show L-(s-1)=L-s+1 by omega] using hhiPrev
  have ht := (folded_carry_transition q L (s-1) (by omega)
    ha.2.2.2.1).2
  have hb := carry_bounded q L ha.2.2.1 (L-1-(s-1)) (by omega)
  rw [hprev,hhiPrev] at ht
  rw [show L-1-(s-1)=L-s by omega] at ht hb
  have hinner : carry q (L-s)=1 := by omega
  have he := next_column_overflow_interior q L s (by omega) (by omega)
    ha.2.2.2.1 hg
  rw [hcentre,hprev,hlo,hinner,hhi] at he
  have hm := ha.2.2.2.1 s (by omega)
  rw [show L-1-s=s+1 by omega] at hm
  have hc : carry q (s+2)=(q (s+1)+carry q (s+1))/10 := rfl
  have hbit := carry_bounded q L ha.2.2.1 (s+1) (by omega)
  have hq := ha.2.2.1 s (by omega)
  rw [show L-s=s+2 by omega] at hinner
  rw [←hm] at hc
  have h18 : q s=18 := by omega
  exact ⟨h18,hm ▸ h18⟩

/-- Complete parameterized paired-word shape: s nines, two eighteens,
then s nines.  The equation is asserted only on the physical source width. -/
theorem source_regular_prefix_overflow_shape (q : Nat → Nat) (L s : Nat)
    (ha : Admissible L q) (hs : 2≤s) (hL : L=2*s+2)
    (hg : carry q L=1) (hzero : nextColumns q L 0=10)
    (hnines : ∀ i, 1≤i → i<s → nextColumns q L i=9)
    (hcentre : nextColumns q L s=8) :
    ∀ i, i<L → q i=(if i=s ∨ i=s+1 then 18 else 9) := by
  have hchain := regular_prefix_overflow_chain q L s ha hs hL hg hzero hnines
  obtain ⟨hmid,hmidNext⟩ := regular_prefix_overflow_centre q L s ha hs hL
    hg hcentre hchain
  intro i hi
  by_cases hcentral : i=s ∨ i=s+1
  · rw [if_pos hcentral]
    rcases hcentral with rfl|rfl
    · exact hmid
    · exact hmidNext
  · rw [if_neg hcentral]
    by_cases hlow : i<s
    · exact (hchain i hlow).1
    · rw [ha.2.2.2.1 i hi]
      exact (hchain (L-1-i) (by omega)).1

/-- Every true overflow two-step predecessor has the complete shape above.
This concerns paired columns; individual ordinary digits need not be unique. -/
theorem regular_two_predecessor_model_shape_overflow
    (n L s : Nat) (d q : Nat → Nat)
    (hc : DecimalDigits.Canonical n d L)
    (hrep : ∀ i, i<L → DecimalDigits.columnSum d L i=q i)
    (hs : 2≤s) (hg : carry q L=1)
    (he : Lychrel196.step (Lychrel196.step n)=val 10 (W 10 s)) :
    L=2*s+2 ∧ ∀ i, i<L → q i=(if i=s ∨ i=s+1 then 18 else 9) := by
  have ha := NormalizationBridge.admissible_congr L (DecimalDigits.columnSum d L) q
    (NormalizationBridge.canonical_admissible n d L hc) hrep
  obtain ⟨e,hcNext,hrepNext⟩ := representation_next n d q L hc hrep
  obtain ⟨hwidth,hshape⟩ := regular_predecessor_model_shape (Lychrel196.step n)
    (nextWidth q L) s e (nextColumns q L) hcNext hrepNext hs he
  have hnextWidth : nextWidth q L=L+1 := by simp [nextWidth,hg]
  have hL : L=2*s+2 := by omega
  obtain ⟨hzero,hnines,hcentre⟩ := regular_predecessor_word_low_prefix s hs
  have hz : nextColumns q L 0=10 := (hshape 0 (by omega)).trans hzero
  have hn : ∀ i, 1≤i → i<s → nextColumns q L i=9 := by
    intro i hlo hhi
    exact (hshape i (by omega)).trans (hnines i hlo hhi)
  have hm : nextColumns q L s=8 := (hshape s (by omega)).trans hcentre
  exact ⟨hL,source_regular_prefix_overflow_shape q L s ha hs hL hg hz hn hm⟩

#print axioms regular_prefix_overflow_centre
#print axioms source_regular_prefix_overflow_shape
#print axioms regular_two_predecessor_model_shape_overflow
end X07AdaptiveZeros
