import P196.X07AdaptiveZeros.TwoPredecessorOverflow
import P196.N152CarrySeparation.NeutralRunInverse

/-!
Pending research source.  The nongrowth two-step inverse of a regular target
is described using the already established NeutralRunInverse.Route grammar.
The new work binds its states to actual complete-word carries and fixes the
regular-family prefix and centre.  No second neutral transducer is defined.

These are necessary shapes for true ordinary predecessors.  This file does
not claim that every grammar route has an arbitrary physical exterior or that
the resulting class is closed under another backward ordinary step.
-/
namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn

namespace RegularInverseLanguage
open N152CarrySeparation.NeutralRunInverse

/-- A literal interval of actual source coefficients, retaining its offset. -/
def interval (q : Nat → Nat) (lo : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => q lo :: interval q (lo+1) n

/-- The existing neutral grammar applies to an actual nongrowth interval.
Both endpoint states are computed from the same complete carry stream. -/
theorem actual_neutral_interval_route (q : Nat → Nat) (L lo n : Nat)
    (ha : Admissible L q) (hg : carry q L=0) (hbound : lo+n≤L)
    (hnext : ∀ i, lo≤i → i<lo+n → nextColumns q L i=9) :
    Route (state (carry q lo) (carry q (L-lo))) (interval q lo n)
      (state (carry q (lo+n)) (carry q (L-(lo+n)))) := by
  induction n generalizing lo with
  | zero =>
      simpa only [interval,Nat.add_zero] using
        Route.nil (state (carry q lo) (carry q (L-lo)))
  | succ n ih =>
      have hi : lo<L := by omega
      have ht := folded_carry_transition q L lo hi ha.2.2.2.1
      have hb := ha.2.2.1 lo hi
      have hl := carry_bounded q L ha.2.2.1 lo (by omega)
      have hh := carry_bounded q L ha.2.2.1 (L-1-lo) (by omega)
      have hem := folded_emission_no_overflow q L lo hi ha.2.2.2.1 hg
      have he : (q lo+carry q lo)%10+(q lo+carry q (L-1-lo))%10=9 :=
        hem.symm.trans (hnext lo (Nat.le_refl _) (by omega))
      have hc := (neutral_cell (q lo) (carry q lo) (carry q (L-1-lo))
        hb hl hh).mp he
      dsimp only at hc
      rw [←ht.1,←ht.2,show L-1-lo=L-(lo+1) by omega] at hc
      have hr := ih (lo+1) (by omega) (by
        intro i hlo hhi
        exact hnext i (by omega) (by omega))
      rw [show lo+1+n=lo+(n+1) by omega] at hr
      change Route (state (carry q lo) (carry q (L-lo)))
        (q lo :: interval q (lo+1) n)
        (state (carry q (lo+(n+1))) (carry q (L-(lo+(n+1)))))
      rcases hc with ⟨hq,hh,hs⟩|⟨hq,hs⟩
      · rw [hs] at hr
        rw [hq]
        exact Route.hold hh hr
      · rw [hs] at hr
        rw [hq]
        exact Route.move hr

/-- The outer inverse already checked in TwoPredecessor fixes the entry
state of the whole neutral interval, not merely its first coefficient. -/
theorem regular_no_overflow_boundary (q : Nat → Nat) (L s : Nat)
    (ha : Admissible L q) (hs : 2≤s) (hL : L=2*s+3)
    (hg : carry q L=0) (hzero : nextColumns q L 0=10)
    (hone : nextColumns q L 1=9) :
    q 0=5 ∧ q 1=4 ∧ carry q 2=0 ∧ carry q (L-2)=1 := by
  have ht := outer_two_actual_transition q L ha (by omega)
  have hp : outerTwoNext (q 0) (q 1) (carry q (L-2))=(10,9) := by
    rw [ht.1,hzero,hone]
  have hb := carry_bounded q L ha.2.2.1 (L-2) (by omega)
  rcases outer_two_penultimate_inverse (q 0) (q 1) (carry q (L-2))
    ha.2.1 (ha.2.2.1 0 (by omega)) (ha.2.2.1 1 (by omega)) hb hp with h|h
  · refine ⟨h.1,h.2.1,?_,h.2.2.1⟩
    change (q 1+(q 0+0)/10)/10=0
    rw [h.1,h.2.1]
    rfl
  · have hh : carry q L=1 := ht.2.symm.trans h.2.2.2
    omega

/-- Target coefficients eight and eighteen fix the final neutral state.
The central parity condition belongs to the physical source admissibility. -/
theorem regular_no_overflow_centre (q : Nat → Nat) (L s : Nat)
    (ha : Admissible L q) (hs : 2≤s) (hL : L=2*s+3)
    (hg : carry q L=0) (hnear : nextColumns q L s=8)
    (hmid : nextColumns q L (s+1)=18) :
    (carry q s=0 ∧ carry q (L-s)=1 ∧ q s=14 ∧ q (s+1)=8) ∨
    (carry q s=1 ∧ carry q (L-s)=1 ∧ q s=13 ∧ q (s+1)=18) := by
  have hm := next_column_no_overflow q L (s+1) (by omega)
    ha.2.2.2.1 hg
  rw [hmid,show L-(s+1)=s+2 by omega,
    show L-1-(s+1)=s+1 by omega] at hm
  have hpar := ha.2.2.2.2 (s+1) (by omega) (by omega)
  have hb1 := carry_bounded q L ha.2.2.1 (s+1) (by omega)
  have hb2 := carry_bounded q L ha.2.2.1 (s+2) (by omega)
  have hqm := ha.2.2.1 (s+1) (by omega)
  have hlow : carry q (s+1)=1 := by omega
  have hn := next_column_no_overflow q L s (by omega) ha.2.2.2.1 hg
  rw [hnear,hlow,show L-1-s=s+2 by omega] at hn
  have hbl := carry_bounded q L ha.2.2.1 s (by omega)
  have hbr := carry_bounded q L ha.2.2.1 (L-s) (by omega)
  have hqs := ha.2.2.1 s (by omega)
  have hc : carry q (s+1)=(q s+carry q s)/10 := rfl
  have hh := (folded_carry_transition q L s (by omega) ha.2.2.2.1).2
  rw [show L-1-s=s+2 by omega] at hh
  have hcases : carry q s=0 ∨ carry q s=1 := by omega
  rcases hcases with hc0|hc1
  · left
    exact ⟨hc0,by omega,by omega,by omega⟩
  · right
    exact ⟨hc1,by omega,by omega,by omega⟩

theorem regular_predecessor_word_middle (s : Nat) (hs : 2≤s) :
    digitAt (regularPredecessorWord s) (s+1)=18 := by
  rw [regular_predecessor_word_shape]
  rw [digitAt_append_right [10,9] _ (s+1) (by simp; omega)]
  simp only [List.length_cons,List.length_nil,Nat.reduceAdd]
  rw [digitAt_append_right (List.replicate (s-2) 9) _ (s+1-2) (by simp; omega)]
  simp only [List.length_replicate]
  rw [show s+1-2-(s-2)=1 by omega]
  rfl

/-- Parameter-uniform necessary grammar for every nongrowth two-step
ordinary predecessor.  Reflection supplies the remainder of the old word.
Routes end only at 01 or 11, with the corresponding exact central patch. -/
theorem regular_two_predecessor_model_language_no_overflow
    (n L s : Nat) (d q : Nat → Nat)
    (hc : DecimalDigits.Canonical n d L)
    (hrep : ∀ i, i<L → DecimalDigits.columnSum d L i=q i)
    (hs : 2≤s) (hg : carry q L=0)
    (he : Lychrel196.step (Lychrel196.step n)=val 10 (W 10 s)) :
    L=2*s+3 ∧ q 0=5 ∧ q 1=4 ∧
      ((Route 1 (interval q 2 (s-2)) 1 ∧ q s=14 ∧ q (s+1)=8) ∨
       (Route 1 (interval q 2 (s-2)) 2 ∧ q s=13 ∧ q (s+1)=18)) := by
  have ha := NormalizationBridge.admissible_congr L (DecimalDigits.columnSum d L) q
    (NormalizationBridge.canonical_admissible n d L hc) hrep
  obtain ⟨e,hcNext,hrepNext⟩ := representation_next n d q L hc hrep
  obtain ⟨hwidth,hshape⟩ := regular_predecessor_model_shape (Lychrel196.step n)
    (nextWidth q L) s e (nextColumns q L) hcNext hrepNext hs he
  have hnextWidth : nextWidth q L=L := by simp [nextWidth,hg]
  rw [hnextWidth] at hwidth hshape
  obtain ⟨hzero,hnines,hnear⟩ := regular_predecessor_word_low_prefix s hs
  have hz : nextColumns q L 0=10 := (hshape 0 (by omega)).trans hzero
  have hn : ∀ i, 1≤i → i<s → nextColumns q L i=9 := by
    intro i hlo hhi
    exact (hshape i (by omega)).trans (hnines i hlo hhi)
  have hs8 : nextColumns q L s=8 := (hshape s (by omega)).trans hnear
  have hm18 : nextColumns q L (s+1)=18 :=
    (hshape (s+1) (by omega)).trans (regular_predecessor_word_middle s hs)
  obtain ⟨hq0,hq1,hc2,hcR⟩ := regular_no_overflow_boundary q L s ha hs hwidth
    hg hz (hn 1 (by omega) (by omega))
  have hr := actual_neutral_interval_route q L 2 (s-2) ha hg (by omega) (by
    intro i hlo hhi
    exact hn i (by omega) (by omega))
  rw [show 2+(s-2)=s by omega,hc2,hcR] at hr
  change Route 1 (interval q 2 (s-2)) (state (carry q s) (carry q (L-s))) at hr
  refine ⟨hwidth,hq0,hq1,?_⟩
  rcases regular_no_overflow_centre q L s ha hs hwidth hg hs8 hm18 with h|h
  · left
    rw [h.1,h.2.1] at hr
    exact ⟨hr,h.2.2.1,h.2.2.2⟩
  · right
    rw [h.1,h.2.1] at hr
    exact ⟨hr,h.2.2.1,h.2.2.2⟩

#print axioms actual_neutral_interval_route
#print axioms regular_no_overflow_boundary
#print axioms regular_no_overflow_centre
#print axioms regular_predecessor_word_middle
#print axioms regular_two_predecessor_model_language_no_overflow
end RegularInverseLanguage
end X07AdaptiveZeros
