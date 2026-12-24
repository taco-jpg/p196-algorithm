import P196.PeriodicCapReturn.LeftRetainedClock
import P196.PeriodicCapReturn.LeftWidthSix
import P196.PeriodicCapReturn.RootDomain

/-! A fixed finite necessary domain for every original spatial-three LEFT
cap. The root width lower bound is reused from the width-five exclusion;
it is not a separate hypothesis. No graph computation is performed here. -/
namespace PeriodicCapReturn.LeftRetainedPrefix
open PeriodicCapGluing N76LiteralBridge
set_option autoImplicit false
set_option Elab.async false

/-- The original width theorem supplies the omitted sixth coefficient. -/
theorem five_prefix_cycle684 (s : Nat) (P : Nat → List Nat)
    (h : LeftCaps 684 (fun t=>N228SpatialThreeBulk.tile t s) P) :
    Cycle 684 5 (fun t=>tableFrame (t%76)) (capPrefixes 5 P) := by
  apply spatial_table_cycle684 5 s P _ h
  exact LeftWidthSix.returning_left_width_ge_six684 s P h 0 (by decide)

/-- The head restriction is the accepted physical first-four-edge result.
All other retained coefficients remain arbitrary values at most18. -/
def RootedFiveCycle684 (p : Nat → List Nat) : Prop :=
  Cycle 684 5 (fun t=>tableFrame (t%76)) p ∧
    ((p 0).headD 0=8 ∨ (p 0).headD 0=17 ∨ (p 0).headD 0=18)

theorem rooted_five_cycle684 (s : Nat) (P : Nat → List Nat)
    (h : LeftCaps 684 (fun t=>N228SpatialThreeBulk.tile t s) P) :
    RootedFiveCycle684 (capPrefixes 5 P) := by
  refine ⟨five_prefix_cycle684 s P h,?_⟩
  have hw := LeftWidthSix.returning_left_width_ge_six684 s P h 0 (by decide)
  cases hP : P 0 with
  | nil => simp only [hP,List.length_nil] at hw; omega
  | cons a A =>
    have hh := RootDomain.root_head684 s a P A hP h
    simpa only [capPrefixes,hP,List.take_succ_cons,List.headD_cons] using hh

/-- An exact exclusion certificate for this one shared finite domain would
exclude original LEFT caps at every spatial cut, with no extra width premise.
The premise is deliberately explicit; this source supplies no such certificate. -/
theorem rooted_cycle_exclusion_implies_no_left_caps
    (hne : ¬ ∃ p : Nat → List Nat, RootedFiveCycle684 p)
    (s : Nat) (P : Nat → List Nat) :
    ¬ LeftCaps 684 (fun t=>N228SpatialThreeBulk.tile t s) P := by
  intro h
  exact hne ⟨capPrefixes 5 P,rooted_five_cycle684 s P h⟩

#print axioms five_prefix_cycle684
#print axioms rooted_five_cycle684
#print axioms rooted_cycle_exclusion_implies_no_left_caps
end PeriodicCapReturn.LeftRetainedPrefix
