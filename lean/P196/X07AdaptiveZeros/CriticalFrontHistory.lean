import P196.X07AdaptiveZeros.IsolatedThirteenImage
import P196.X07AdaptiveZeros.FrontFourActual

/-!
The scale-barrier frontier (1,6,1,0) at outer column12 is excluded when
its preceding zero-band state is itself an actual image. The proof
retains both complete rows, their actual widths, and the tracked gap.
No fourth outer-prefix value or independently selected inlet is used.
-/

namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal PaperBandBudgets
open OverflowCarryNormalization CarryHistory
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn
open FrontFourCycle

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- Inverting this one finite frontier exposes an isolated13 in its source.
The two alternatives are the erasing and nonerasing source boundaries. -/
theorem critical_front_nongrowth_predecessor (p f t v u : Nat)
    (hp : p≤18) (hf : f≤18) (ht : t≤18) (hv : v≤18) (hu : u≤1)
    (he : frontFourStep 0 p f t v u=(1,6,1,0)) :
    (p=13 ∧ f=0 ∧ t=0) ∨ (p=0 ∧ f=13 ∧ t=0 ∧ v=0) := by
  have heBit : (v+u)/10≤1 := by omega
  have hcBit : (t+(v+u)/10)/10≤1 := by omega
  have hdBit : (f+(t+(v+u)/10)/10)/10≤1 := by omega
  have hbBit : (p+(f+(t+(v+u)/10)/10)/10)/10≤1 := by omega
  have hnear := congrArg (fun z : Nat×Nat×Nat×Nat => z.1) he
  have hfar := congrArg (fun z : Nat×Nat×Nat×Nat => z.2.1) he
  have hthird := congrArg (fun z : Nat×Nat×Nat×Nat => z.2.2.1) he
  have hfourth := congrArg (fun z : Nat×Nat×Nat×Nat => z.2.2.2) he
  by_cases hb : (p+(f+(t+(v+u)/10)/10)/10)/10=1
  · have hA : (p+(f+(t+(v+u)/10)/10)/10)%10+p%10=6 := by
      simpa [frontFourStep,frontTripleStep,frontPairStep,frontThirdStep,
        frontFourthStep,hb] using hfar
    have hp13 : p=13 := by omega
    have hd0 : (f+(t+(v+u)/10)/10)/10=0 := by omega
    have hC : (f+(t+(v+u)/10)/10)%10+(f+p/10)%10=1 := by
      simpa [frontFourStep,frontTripleStep,frontPairStep,frontThirdStep,
        frontFourthStep,hb] using hthird
    have hf0 : f=0 := by omega
    have hc0 : (t+(v+u)/10)/10=0 := by omega
    have hD : (t+(v+u)/10)%10+(t+(f+p/10)/10)%10=0 := by
      simpa [frontFourStep,frontTripleStep,frontPairStep,frontThirdStep,
        frontFourthStep,hb] using hfourth
    have ht0 : t=0 := by omega
    exact Or.inl ⟨hp13,hf0,ht0⟩
  · have hb0 : (p+(f+(t+(v+u)/10)/10)/10)/10=0 := by omega
    have hA : (p+(f+(t+(v+u)/10)/10)/10)%10+p%10=1 := by
      simpa [frontFourStep,frontTripleStep,frontPairStep,frontThirdStep,
        frontFourthStep,hb] using hnear
    have hp0 : p=0 := by omega
    have hd1 : (f+(t+(v+u)/10)/10)/10=1 := by omega
    have hC : (f+(t+(v+u)/10)/10)%10+(f+p/10)%10=6 := by
      simpa [frontFourStep,frontTripleStep,frontPairStep,frontThirdStep,
        frontFourthStep,hb] using hfar
    have hf13 : f=13 := by omega
    have hc0 : (t+(v+u)/10)/10=0 := by omega
    have hD : (t+(v+u)/10)%10+(t+(f+p/10)/10)%10=1 := by
      simpa [frontFourStep,frontTripleStep,frontPairStep,frontThirdStep,
        frontFourthStep,hb] using hthird
    have ht0 : t=0 := by omega
    have he0 : (v+u)/10=0 := by omega
    have hV : (v+u)%10+(v+(t+(f+p/10)/10)/10)%10=0 := by
      simpa [frontFourStep,frontTripleStep,frontPairStep,frontThirdStep,
        frontFourthStep,hb] using hfourth
    have hv0 : v=0 := by omega
    exact Or.inr ⟨hp0,hf13,ht0,hv0⟩

private theorem image_outer_twelve_forces_nongrowth (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (houter : nextColumns q L 0=12) :
    carry q L=0 := by
  have hc := carry_bounded q L ha.2.2.1 L (Nat.le_refl _)
  by_cases hg : carry q L=0
  · exact hg
  · have hg1 : carry q L=1 := by omega
    have he := next_column_overflow_outer q L ha.1 hg1
    have hf : carry q 1=q 0/10 := by simp [carry]
    rw [houter,hf] at he
    omega

private theorem prior_image_no_island (q0 q : Nat → Nat) (M L i : Nat)
    (ha0 : Admissible M q0) (hwidth : L≤M+1)
    (he : ∀ j, j<L → q j=nextColumns q0 M j)
    (hi : 3≤i) (hiL : i+3<L)
    (hz0 : q (i-2)=0) (hz1 : q (i-1)=0)
    (hz3 : q (i+1)=0) (hz4 : q (i+2)=0) : q i≠13 := by
  intro h13
  exact next_columns_no_isolated_thirteen q0 M i ha0 hi (by omega)
    ((he (i-2) (by omega)).symm.trans hz0)
    ((he (i-1) (by omega)).symm.trans hz1)
    ((he (i+1) (by omega)).symm.trans hz3)
    ((he (i+2) (by omega)).symm.trans hz4)
    ((he i (by omega)).symm.trans h13)

/-- The preceding source is an actual image, not an arbitrary admissible
word. The conclusion concerns the left window after its next actual step. -/
theorem two_image_left_critical_front_excluded
    (q0 q : Nat → Nat) (M L lo hi : Nat)
    (ha0 : Admissible M q0) (ha : Admissible L q)
    (hwidth : L=nextWidth q0 M)
    (he : ∀ j, j<L → q j=nextColumns q0 M j)
    (hlo : 5≤lo) (hhi : hi+4<L) (hspan : lo+2≤hi)
    (hz : Band q lo hi 0) (houter : nextColumns q L 0=12) :
    (nextColumns q L ((gapStep q L (lo,hi)).1-1),
      nextColumns q L ((gapStep q L (lo,hi)).1-2),
      nextColumns q L ((gapStep q L (lo,hi)).1-3),
      nextColumns q L ((gapStep q L (lo,hi)).1-4))≠(1,6,1,0) := by
  intro hfront
  have hg := image_outer_twelve_forces_nongrowth q L ha houter
  have hphysical := left_front_four_transition q L lo hi ha
    (by omega) (by omega) hspan hz
  rw [hg] at hphysical
  have hinverse := critical_front_nongrowth_predecessor
    (q (lo-1)) (q (lo-2)) (q (lo-3)) (q (lo-4)) (carry q (lo-4))
    (ha.2.2.1 _ (by omega)) (ha.2.2.1 _ (by omega))
    (ha.2.2.1 _ (by omega)) (ha.2.2.1 _ (by omega))
    (carry_bounded q L ha.2.2.1 _ (by omega))
    (hphysical.symm.trans hfront)
  have hwidth' : L≤M+1 := by
    rw [hwidth]
    unfold nextWidth
    split <;> omega
  rcases hinverse with ⟨hp,hf,ht⟩ | ⟨hp,hf,ht,hv⟩
  · apply prior_image_no_island q0 q M L (lo-1) ha0 hwidth' he
      (by omega) (by omega)
    · simpa only [show lo-1-2=lo-3 by omega] using ht
    · simpa only [show lo-1-1=lo-2 by omega] using hf
    · simpa only [show lo-1+1=lo by omega] using hz lo (by omega) (by omega)
    · simpa only [show lo-1+2=lo+1 by omega] using hz (lo+1) (by omega) (by omega)
    · exact hp
  · apply prior_image_no_island q0 q M L (lo-2) ha0 hwidth' he
      (by omega) (by omega)
    · simpa only [show lo-2-2=lo-4 by omega] using hv
    · simpa only [show lo-2-1=lo-3 by omega] using ht
    · simpa only [show lo-2+1=lo-1 by omega] using hp
    · simpa only [show lo-2+2=lo by omega] using hz lo (by omega) (by omega)
    · exact hf

/-- The same actual-history exclusion at the right tracked boundary. -/
theorem two_image_right_critical_front_excluded
    (q0 q : Nat → Nat) (M L lo hi : Nat)
    (ha0 : Admissible M q0) (ha : Admissible L q)
    (hwidth : L=nextWidth q0 M)
    (he : ∀ j, j<L → q j=nextColumns q0 M j)
    (hlo : 5≤lo) (hhi : hi+4<L) (hspan : lo+2≤hi)
    (hz : Band q lo hi 0) (houter : nextColumns q L 0=12) :
    (nextColumns q L (gapStep q L (lo,hi)).2,
      nextColumns q L ((gapStep q L (lo,hi)).2+1),
      nextColumns q L ((gapStep q L (lo,hi)).2+2),
      nextColumns q L ((gapStep q L (lo,hi)).2+3))≠(1,6,1,0) := by
  intro hfront
  have hg := image_outer_twelve_forces_nongrowth q L ha houter
  have hphysical := right_front_four_transition q L lo hi ha
    (by omega) (by omega) hspan hz
  rw [hg] at hphysical
  have hinverse := critical_front_nongrowth_predecessor
    (q hi) (q (hi+1)) (q (hi+2)) (q (hi+3)) (carry q (L-hi-4))
    (ha.2.2.1 _ (by omega)) (ha.2.2.1 _ (by omega))
    (ha.2.2.1 _ (by omega)) (ha.2.2.1 _ (by omega))
    (carry_bounded q L ha.2.2.1 _ (by omega))
    (hphysical.symm.trans hfront)
  have hwidth' : L≤M+1 := by
    rw [hwidth]
    unfold nextWidth
    split <;> omega
  rcases hinverse with ⟨hp,hf,ht⟩ | ⟨hp,hf,ht,hv⟩
  · exact prior_image_no_island q0 q M L hi ha0 hwidth' he
      (by omega) (by omega)
      (hz (hi-2) (by omega) (by omega))
      (hz (hi-1) (by omega) (by omega)) hf ht hp
  · apply prior_image_no_island q0 q M L (hi+1) ha0 hwidth' he
      (by omega) (by omega)
    · simpa only [show hi+1-2=hi-1 by omega] using
        hz (hi-1) (by omega) (by omega)
    · simpa only [show hi+1-1=hi by omega] using hp
    · simpa only [show hi+1+1=hi+2 by omega] using ht
    · simpa only [show hi+1+2=hi+3 by omega] using hv
    · exact hf

/-- Actual regular-family consumer. The source gap at time h+1 retains
span at least two; time h+2 then cannot have the critical left window
together with outer column12. -/
theorem regular_left_critical_front_excluded_after_two
    (r h : Nat) (hr : 20≤r)
    (hspan : (regularGap r (h+1)).1+2≤(regularGap r (h+1)).2)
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
  exact two_image_left_critical_front_excluded
    (iterPairs (regularColumns r) (phaseWord 16 r).length h).2
    (iterPairs (regularColumns r) (phaseWord 16 r).length (h+1)).2
    (iterPairs (regularColumns r) (phaseWord 16 r).length h).1
    (iterPairs (regularColumns r) (phaseWord 16 r).length (h+1)).1
    (regularGap r (h+1)).1 (regularGap r (h+1)).2
    (iterPairs_admissible _ _ h (regular_admissible r))
    (iterPairs_admissible _ _ (h+1) (regular_admissible r))
    rfl (fun _ _ => rfl) (by change 5≤(gapBounds (regularColumns r) (phaseWord 16 r).length 8 r (h+1)).1; omega)
    (by change (gapBounds (regularColumns r) (phaseWord 16 r).length 8 r (h+1)).2+4<
      (iterPairs (regularColumns r) (phaseWord 16 r).length (h+1)).1; omega) hspan hz houter

/-- The symmetric right-window consumer uses the same actual trajectory
and the same preceding tracked gap. -/
theorem regular_right_critical_front_excluded_after_two
    (r h : Nat) (hr : 20≤r)
    (hspan : (regularGap r (h+1)).1+2≤(regularGap r (h+1)).2)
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
  exact two_image_right_critical_front_excluded
    (iterPairs (regularColumns r) (phaseWord 16 r).length h).2
    (iterPairs (regularColumns r) (phaseWord 16 r).length (h+1)).2
    (iterPairs (regularColumns r) (phaseWord 16 r).length h).1
    (iterPairs (regularColumns r) (phaseWord 16 r).length (h+1)).1
    (regularGap r (h+1)).1 (regularGap r (h+1)).2
    (iterPairs_admissible _ _ h (regular_admissible r))
    (iterPairs_admissible _ _ (h+1) (regular_admissible r))
    rfl (fun _ _ => rfl) (by change 5≤(gapBounds (regularColumns r) (phaseWord 16 r).length 8 r (h+1)).1; omega)
    (by change (gapBounds (regularColumns r) (phaseWord 16 r).length 8 r (h+1)).2+4<
      (iterPairs (regularColumns r) (phaseWord 16 r).length (h+1)).1; omega) hspan hz houter

#print axioms critical_front_nongrowth_predecessor
#print axioms two_image_left_critical_front_excluded
#print axioms two_image_right_critical_front_excluded
#print axioms regular_left_critical_front_excluded_after_two
#print axioms regular_right_critical_front_excluded_after_two
end X07AdaptiveZeros
