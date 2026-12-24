import P196.X07AdaptiveZeros.CriticalFrontHistory
import P196.X07AdaptiveZeros.FrontFourSingleton

/-!
The two-image critical-front exclusion for every nonempty output gap.
Wide source gaps reuse CriticalFrontHistory. A surviving source gap of
length at most one must have length one, nongrowth, and both zero entry
carries; the accepted singleton maps then leave only the isolated13
inverse branch. No consumed or empty-gap tuple identity is asserted.
-/
namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal PaperBandBudgets
open OverflowCarryNormalization CarryHistory
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn
open FrontFourCycle

set_option autoImplicit false
set_option maxHeartbeats 2000000

private theorem small_gap_live_zero_entries (q : Nat → Nat) (L lo hi : Nat)
    (hsmall : hi≤lo+1)
    (hlive : (gapStep q L (lo,hi)).1<(gapStep q L (lo,hi)).2) :
    hi=lo+1 ∧ carry q L=0 ∧ carry q lo=0 ∧ carry q (L-hi)=0 := by
  by_cases hg : carry q L=0
  · simp only [gapStep,hg,if_true] at hlive
    exact ⟨by omega,hg,by omega,by omega⟩
  · simp only [gapStep,hg,if_false] at hlive
    omega

/-- Transport the existing image restriction through finite-width
coefficient equality, with one extra cell covering a preceding overflow. -/
private theorem history_image_no_island
    (q0 q : Nat → Nat) (M L i : Nat)
    (ha0 : Admissible M q0) (hwidth : L=nextWidth q0 M)
    (he : ∀ j, j<L → q j=nextColumns q0 M j)
    (hi : 3≤i) (hiL : i+3<L)
    (hz0 : q (i-2)=0) (hz1 : q (i-1)=0)
    (hz3 : q (i+1)=0) (hz4 : q (i+2)=0) : q i≠13 := by
  have hwidth' : L≤M+1 := by
    rw [hwidth]
    unfold nextWidth
    split <;> omega
  intro h13
  exact next_columns_no_isolated_thirteen q0 M i ha0 hi (by omega)
    ((he (i-2) (by omega)).symm.trans hz0)
    ((he (i-1) (by omega)).symm.trans hz1)
    ((he (i+1) (by omega)).symm.trans hz3)
    ((he (i+2) (by omega)).symm.trans hz4)
    ((he i (by omega)).symm.trans h13)

/-- A live output gap suffices, including when its preceding gap was a
singleton. The complete earlier image and all spatial margins remain. -/
theorem two_image_left_live_critical_front_excluded
    (q0 q : Nat → Nat) (M L lo hi : Nat)
    (ha0 : Admissible M q0) (ha : Admissible L q)
    (hwidth : L=nextWidth q0 M)
    (he : ∀ j, j<L → q j=nextColumns q0 M j)
    (hlo : 5≤lo) (hhi : hi+4<L)
    (hz : Band q lo hi 0) (houter : nextColumns q L 0=12)
    (hlive : (gapStep q L (lo,hi)).1<(gapStep q L (lo,hi)).2) :
    (nextColumns q L ((gapStep q L (lo,hi)).1-1),
      nextColumns q L ((gapStep q L (lo,hi)).1-2),
      nextColumns q L ((gapStep q L (lo,hi)).1-3),
      nextColumns q L ((gapStep q L (lo,hi)).1-4))≠(1,6,1,0) := by
  by_cases hspan : lo+2≤hi
  · exact two_image_left_critical_front_excluded q0 q M L lo hi
      ha0 ha hwidth he hlo hhi hspan hz houter
  · intro hfront
    obtain ⟨hsize,hg,hentryL,hentryR⟩ :=
      small_gap_live_zero_entries q L lo hi (by omega) hlive
    have hphysical := left_front_four_zero_entry q L lo hi ha
      (by omega) (by omega) (by omega) hz hg hentryL
    rw [hg] at hphysical
    have hinverse := critical_front_nongrowth_predecessor
      (q (lo-1)) (q (lo-2)) (q (lo-3)) (q (lo-4)) (carry q (lo-4))
      (ha.2.2.1 _ (by omega)) (ha.2.2.1 _ (by omega))
      (ha.2.2.1 _ (by omega)) (ha.2.2.1 _ (by omega))
      (carry_bounded q L ha.2.2.1 _ (by omega))
      (hphysical.symm.trans hfront)
    rcases hinverse with ⟨hp,hf,ht⟩ | ⟨hp,hf,ht,hv⟩
    · have hc := RunAncestry.carry_pred q lo (by omega)
      rw [hentryL,hp] at hc
      omega
    · apply history_image_no_island q0 q M L (lo-2) ha0 hwidth he
        (by omega) (by omega)
      · simpa only [show lo-2-2=lo-4 by omega] using hv
      · simpa only [show lo-2-1=lo-3 by omega] using ht
      · simpa only [show lo-2+1=lo-1 by omega] using hp
      · simpa only [show lo-2+2=lo by omega] using
          hz lo (by omega) (by omega)
      · exact hf

/-- The same live-gap extension at the right tracked boundary. -/
theorem two_image_right_live_critical_front_excluded
    (q0 q : Nat → Nat) (M L lo hi : Nat)
    (ha0 : Admissible M q0) (ha : Admissible L q)
    (hwidth : L=nextWidth q0 M)
    (he : ∀ j, j<L → q j=nextColumns q0 M j)
    (hlo : 5≤lo) (hhi : hi+4<L)
    (hz : Band q lo hi 0) (houter : nextColumns q L 0=12)
    (hlive : (gapStep q L (lo,hi)).1<(gapStep q L (lo,hi)).2) :
    (nextColumns q L (gapStep q L (lo,hi)).2,
      nextColumns q L ((gapStep q L (lo,hi)).2+1),
      nextColumns q L ((gapStep q L (lo,hi)).2+2),
      nextColumns q L ((gapStep q L (lo,hi)).2+3))≠(1,6,1,0) := by
  by_cases hspan : lo+2≤hi
  · exact two_image_right_critical_front_excluded q0 q M L lo hi
      ha0 ha hwidth he hlo hhi hspan hz houter
  · intro hfront
    obtain ⟨hsize,hg,hentryL,hentryR⟩ :=
      small_gap_live_zero_entries q L lo hi (by omega) hlive
    have hphysical := right_front_four_zero_entry q L lo hi ha
      (by omega) (by omega) (by omega) hz hg hentryR
    rw [hg] at hphysical
    have hinverse := critical_front_nongrowth_predecessor
      (q hi) (q (hi+1)) (q (hi+2)) (q (hi+3)) (carry q (L-hi-4))
      (ha.2.2.1 _ (by omega)) (ha.2.2.1 _ (by omega))
      (ha.2.2.1 _ (by omega)) (ha.2.2.1 _ (by omega))
      (carry_bounded q L ha.2.2.1 _ (by omega))
      (hphysical.symm.trans hfront)
    rcases hinverse with ⟨hp,hf,ht⟩ | ⟨hp,hf,ht,hv⟩
    · have hc := right_entry_carry q L hi ha (by omega)
      rw [hentryR,hp] at hc
      omega
    · apply history_image_no_island q0 q M L (hi+1) ha0 hwidth he
        (by omega) (by omega)
      · simpa only [show hi+1-2=hi-1 by omega] using
          hz (hi-1) (by omega) (by omega)
      · simpa only [show hi+1-1=hi by omega] using hp
      · simpa only [show hi+1+1=hi+2 by omega] using ht
      · simpa only [show hi+1+2=hi+3 by omega] using hv
      · exact hf

/-- The actual regular gap at time h+2 only needs to be nonempty; no
separate span assumption about its preceding gap is supplied. -/
theorem regular_left_live_critical_front_excluded_after_two
    (r h : Nat) (hr : 20≤r)
    (hlive : (regularGap r (h+2)).1<(regularGap r (h+2)).2)
    (houter : (iterPairs (regularColumns r) (phaseWord 16 r).length (h+2)).2 0=12) :
    ((iterPairs (regularColumns r) (phaseWord 16 r).length (h+2)).2
        ((regularGap r (h+2)).1-1),
      (iterPairs (regularColumns r) (phaseWord 16 r).length (h+2)).2
        ((regularGap r (h+2)).1-2),
      (iterPairs (regularColumns r) (phaseWord 16 r).length (h+2)).2
        ((regularGap r (h+2)).1-3),
      (iterPairs (regularColumns r) (phaseWord 16 r).length (h+2)).2
        ((regularGap r (h+2)).1-4))≠(1,6,1,0) := by
  have hlen := phase16_length r (by omega)
  have hlo := gapBounds_lower (regularColumns r) (phaseWord 16 r).length 8 r (h+1)
  have hhi := gapBounds_upper (regularColumns r) (phaseWord 16 r).length 8 r (h+1)
  have hw := PaperBandBudgets.iter_width (regularColumns r)
    (phaseWord 16 r).length (h+1) (regular_admissible r)
  have hz := zero_gap_trajectory (regularColumns r) (phaseWord 16 r).length
    8 r (h+1) (regular_admissible r) (by omega)
    (fun i hi hj => phase16_zero_columns r i hr hi hj)
  exact two_image_left_live_critical_front_excluded
    (iterPairs (regularColumns r) (phaseWord 16 r).length h).2
    (iterPairs (regularColumns r) (phaseWord 16 r).length (h+1)).2
    (iterPairs (regularColumns r) (phaseWord 16 r).length h).1
    (iterPairs (regularColumns r) (phaseWord 16 r).length (h+1)).1
    (regularGap r (h+1)).1 (regularGap r (h+1)).2
    (iterPairs_admissible _ _ h (regular_admissible r))
    (iterPairs_admissible _ _ (h+1) (regular_admissible r))
    rfl (fun _ _ => rfl)
    (by change 5≤(gapBounds (regularColumns r) (phaseWord 16 r).length 8 r (h+1)).1; omega)
    (by change (gapBounds (regularColumns r) (phaseWord 16 r).length 8 r (h+1)).2+4<
      (iterPairs (regularColumns r) (phaseWord 16 r).length (h+1)).1; omega)
    hz houter hlive

theorem regular_right_live_critical_front_excluded_after_two
    (r h : Nat) (hr : 20≤r)
    (hlive : (regularGap r (h+2)).1<(regularGap r (h+2)).2)
    (houter : (iterPairs (regularColumns r) (phaseWord 16 r).length (h+2)).2 0=12) :
    ((iterPairs (regularColumns r) (phaseWord 16 r).length (h+2)).2
        (regularGap r (h+2)).2,
      (iterPairs (regularColumns r) (phaseWord 16 r).length (h+2)).2
        ((regularGap r (h+2)).2+1),
      (iterPairs (regularColumns r) (phaseWord 16 r).length (h+2)).2
        ((regularGap r (h+2)).2+2),
      (iterPairs (regularColumns r) (phaseWord 16 r).length (h+2)).2
        ((regularGap r (h+2)).2+3))≠(1,6,1,0) := by
  have hlen := phase16_length r (by omega)
  have hlo := gapBounds_lower (regularColumns r) (phaseWord 16 r).length 8 r (h+1)
  have hhi := gapBounds_upper (regularColumns r) (phaseWord 16 r).length 8 r (h+1)
  have hw := PaperBandBudgets.iter_width (regularColumns r)
    (phaseWord 16 r).length (h+1) (regular_admissible r)
  have hz := zero_gap_trajectory (regularColumns r) (phaseWord 16 r).length
    8 r (h+1) (regular_admissible r) (by omega)
    (fun i hi hj => phase16_zero_columns r i hr hi hj)
  exact two_image_right_live_critical_front_excluded
    (iterPairs (regularColumns r) (phaseWord 16 r).length h).2
    (iterPairs (regularColumns r) (phaseWord 16 r).length (h+1)).2
    (iterPairs (regularColumns r) (phaseWord 16 r).length h).1
    (iterPairs (regularColumns r) (phaseWord 16 r).length (h+1)).1
    (regularGap r (h+1)).1 (regularGap r (h+1)).2
    (iterPairs_admissible _ _ h (regular_admissible r))
    (iterPairs_admissible _ _ (h+1) (regular_admissible r))
    rfl (fun _ _ => rfl)
    (by change 5≤(gapBounds (regularColumns r) (phaseWord 16 r).length 8 r (h+1)).1; omega)
    (by change (gapBounds (regularColumns r) (phaseWord 16 r).length 8 r (h+1)).2+4<
      (iterPairs (regularColumns r) (phaseWord 16 r).length (h+1)).1; omega)
    hz houter hlive

#print axioms two_image_left_live_critical_front_excluded
#print axioms two_image_right_live_critical_front_excluded
#print axioms regular_left_live_critical_front_excluded_after_two
#print axioms regular_right_live_critical_front_excluded_after_two
end X07AdaptiveZeros
