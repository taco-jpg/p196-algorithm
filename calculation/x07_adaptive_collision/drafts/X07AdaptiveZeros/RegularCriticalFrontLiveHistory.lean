import P196.X07AdaptiveZeros.CriticalFrontLiveHistory
import P196.X07AdaptiveZeros.InitialCarry

/-!
All-time regular-family form of the live translated-front history cut.
Only the current gap is required to be nonempty. Existing initial outer
values discharge the first two times; the actual live-history cut handles
all later times, including a surviving singleton.
-/

namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal
open OverflowCarryNormalization CarryHistory
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn

set_option autoImplicit false

private theorem regular_outer_twelve_has_two_steps (r h : Nat)
    (hr : 20≤r)
    (houter : (iterPairs (regularColumns r) (phaseWord 16 r).length h).2 0=12) :
    ∃ k, h=k+2 := by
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
      | succ k => exact ⟨k,rfl⟩

/-- At every phase16-relative time, a regular actual state with outer12
and a nonempty tracked zero gap avoids the critical left frontier.
No additional time, preceding-span, or history hypothesis remains. -/
theorem regular_left_live_critical_front_excluded (r h : Nat) (hr : 20≤r)
    (hlive : (regularGap r h).1<(regularGap r h).2)
    (houter : (iterPairs (regularColumns r) (phaseWord 16 r).length h).2 0=12) :
    ((iterPairs (regularColumns r) (phaseWord 16 r).length h).2
        ((regularGap r h).1-1),
      (iterPairs (regularColumns r) (phaseWord 16 r).length h).2
        ((regularGap r h).1-2),
      (iterPairs (regularColumns r) (phaseWord 16 r).length h).2
        ((regularGap r h).1-3),
      (iterPairs (regularColumns r) (phaseWord 16 r).length h).2
        ((regularGap r h).1-4))≠(1,6,1,0) := by
  obtain ⟨k,hk⟩ := regular_outer_twelve_has_two_steps r h hr houter
  rw [hk] at hlive houter ⊢
  exact regular_left_live_critical_front_excluded_after_two r k hr hlive houter

/-- The corresponding all-time actual right-front exclusion. -/
theorem regular_right_live_critical_front_excluded (r h : Nat) (hr : 20≤r)
    (hlive : (regularGap r h).1<(regularGap r h).2)
    (houter : (iterPairs (regularColumns r) (phaseWord 16 r).length h).2 0=12) :
    ((iterPairs (regularColumns r) (phaseWord 16 r).length h).2
        (regularGap r h).2,
      (iterPairs (regularColumns r) (phaseWord 16 r).length h).2
        ((regularGap r h).2+1),
      (iterPairs (regularColumns r) (phaseWord 16 r).length h).2
        ((regularGap r h).2+2),
      (iterPairs (regularColumns r) (phaseWord 16 r).length h).2
        ((regularGap r h).2+3))≠(1,6,1,0) := by
  obtain ⟨k,hk⟩ := regular_outer_twelve_has_two_steps r h hr houter
  rw [hk] at hlive houter ⊢
  exact regular_right_live_critical_front_excluded_after_two r k hr hlive houter

#print axioms regular_left_live_critical_front_excluded
#print axioms regular_right_live_critical_front_excluded
end X07AdaptiveZeros
