import P196.X07AdaptiveZeros.CriticalFrontHistory
import P196.X07AdaptiveZeros.InitialCarry

/-!
All-time regular-family form of the translated-front history cut.
Only existing initial outer values and gap endpoint monotonicity are used
to discharge the clock and preceding-span premises of CriticalFrontHistory.
-/

namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal
open OverflowCarryNormalization CarryHistory
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn

set_option autoImplicit false

private theorem regular_critical_front_previous_span (r h : Nat)
    (hr : 20≤r)
    (hspan : (regularGap r h).1+2≤(regularGap r h).2)
    (houter : (iterPairs (regularColumns r) (phaseWord 16 r).length h).2 0=12) :
    ∃ k, h=k+2 ∧
      (regularGap r (k+1)).1+2≤(regularGap r (k+1)).2 := by
  cases h with
  | zero =>
      have h0 := (regular_front_values r hr).1
      change regularColumns r 0=12 at houter
      omega
  | succ h =>
      cases h with
      | zero =>
          have h1 := (regular_first_outer_transition r hr).2.2
          change nextColumns (regularColumns r) (phaseWord 16 r).length 0=12 at houter
          omega
      | succ k =>
          have hl := gapStep_lower
            (iterPairs (regularColumns r) (phaseWord 16 r).length (k+1)).2
            (iterPairs (regularColumns r) (phaseWord 16 r).length (k+1)).1
            (regularGap r (k+1))
          have hu := gapStep_upper
            (iterPairs (regularColumns r) (phaseWord 16 r).length (k+1)).2
            (iterPairs (regularColumns r) (phaseWord 16 r).length (k+1)).1
            (regularGap r (k+1))
          change (regularGap r (k+1)).1≤(regularGap r (k+2)).1 at hl
          change (regularGap r (k+2)).2≤(regularGap r (k+1)).2 at hu
          change (regularGap r (k+2)).1+2≤(regularGap r (k+2)).2 at hspan
          exact ⟨k,rfl,by omega⟩

/-- At every phase16-relative time, a regular actual state with outer12
and tracked zero span at least two avoids the critical left frontier.
No additional time or history hypothesis remains. -/
theorem regular_left_critical_front_excluded (r h : Nat) (hr : 20≤r)
    (hspan : (regularGap r h).1+2≤(regularGap r h).2)
    (houter : (iterPairs (regularColumns r) (phaseWord 16 r).length h).2 0=12) :
    ((iterPairs (regularColumns r) (phaseWord 16 r).length h).2
        ((regularGap r h).1-1),
      (iterPairs (regularColumns r) (phaseWord 16 r).length h).2
        ((regularGap r h).1-2),
      (iterPairs (regularColumns r) (phaseWord 16 r).length h).2
        ((regularGap r h).1-3),
      (iterPairs (regularColumns r) (phaseWord 16 r).length h).2
        ((regularGap r h).1-4))≠(1,6,1,0) := by
  obtain ⟨k,hk,hprevious⟩ := regular_critical_front_previous_span r h hr hspan houter
  rw [hk] at houter ⊢
  exact regular_left_critical_front_excluded_after_two r k hr hprevious houter

/-- The corresponding all-time actual right-front exclusion. -/
theorem regular_right_critical_front_excluded (r h : Nat) (hr : 20≤r)
    (hspan : (regularGap r h).1+2≤(regularGap r h).2)
    (houter : (iterPairs (regularColumns r) (phaseWord 16 r).length h).2 0=12) :
    ((iterPairs (regularColumns r) (phaseWord 16 r).length h).2
        (regularGap r h).2,
      (iterPairs (regularColumns r) (phaseWord 16 r).length h).2
        ((regularGap r h).2+1),
      (iterPairs (regularColumns r) (phaseWord 16 r).length h).2
        ((regularGap r h).2+2),
      (iterPairs (regularColumns r) (phaseWord 16 r).length h).2
        ((regularGap r h).2+3))≠(1,6,1,0) := by
  obtain ⟨k,hk,hprevious⟩ := regular_critical_front_previous_span r h hr hspan houter
  rw [hk] at houter ⊢
  exact regular_right_critical_front_excluded_after_two r k hr hprevious houter

#print axioms regular_left_critical_front_excluded
#print axioms regular_right_critical_front_excluded
end X07AdaptiveZeros
