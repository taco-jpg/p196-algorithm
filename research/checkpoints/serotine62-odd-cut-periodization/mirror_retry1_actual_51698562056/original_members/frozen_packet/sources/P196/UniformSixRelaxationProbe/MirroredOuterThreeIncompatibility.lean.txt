import P196.UniformCapLeftTailDynamics.TripleCountermodel
import Lean.Elab.Tactic.Omega

/-!
Source only: no compiler or checker has been invoked for this file.
The unchanged ThreeTailStep relation cannot follow the displayed two
mirrored outer-three edges under alternating absolute parity and m=false.
The coefficients are explicit premises; this file does not construct an
actual196 window or exclude an actual196 residual branch.
-/
namespace UniformSixRelaxationProbe.MirroredOuterThreeIncompatibility

open UniformCapLeftTailTriples (ThreeTailStep)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem carry_bound (w k : Nat) (hw : w ≤ 18) (hk : k ≤ 1) :
    (w+k)/10 ≤ 1 := by
  omega

private theorem one_seven_value (u a : Nat) (hu : u ≤ 18) (ha : a ≤ 1) :
    (1+(7+a)/10)%10 + (7+(1+u/10)/10)%10 = 8 := by
  omega

private theorem two_fifteen_value (u a : Nat) (hu : u ≤ 18) (ha : a ≤ 1) :
    (2+(15+a)/10)%10 + (15+(2+u/10)/10)%10 = 8 := by
  omega

private theorem high_one_seven_last_eq_eight
    (u v w inlet w' z' x' : Nat)
    (h : ThreeTailStep true false u v w 7 1 inlet w' z' x') :
    x' = 8 := by
  rcases h with ⟨_hv,_hi,_hw',htwo,_hwu⟩
  rcases htwo with ⟨hu,_hz,_hx,hw,hk,_hz',_hx',_hb,hxu,_hzu⟩
  have ha := carry_bound w ((v+inlet)/10) hw hk
  have heq := hxu rfl
  change x' = (1+(7+(w+(v+inlet)/10)/10)/10)%10 +
    (7+(1+u/10)/10)%10 at heq
  rw [one_seven_value u ((w+(v+inlet)/10)/10) hu ha] at heq
  exact heq

private theorem high_two_fifteen_last_eq_eight
    (u v w inlet w' z' x' : Nat)
    (h : ThreeTailStep true false u v w 15 2 inlet w' z' x') :
    x' = 8 := by
  rcases h with ⟨_hv,_hi,_hw',htwo,_hwu⟩
  rcases htwo with ⟨hu,_hz,_hx,hw,hk,_hz',_hx',_hb,hxu,_hzu⟩
  have ha := carry_bound w ((v+inlet)/10) hw hk
  have heq := hxu rfl
  change x' = (2+(15+(w+(v+inlet)/10)/10)/10)%10 +
    (15+(2+u/10)/10)%10 at heq
  rw [two_fifteen_value u ((w+(v+inlet)/10)/10) hu ha] at heq
  exact heq

private theorem next_even (start : Nat) (h : ¬ start%2=0) :
    (start+1)%2=0 := by
  omega

/-- The middle triple is retained exactly. Arbitrary u0 and u1 include
every six rotation. All source/inlet bounds remain those of the original
relation. This excludes this fixed two-edge map, not an actual196 branch. -/
theorem no_two_consecutive_mirrored_outer_edges
    (start u0 u1 v0 w0 inlet0 w1 v1 inlet1 w2 z2 : Nat)
    (hfirst : ThreeTailStep (decide (start%2=0)) false
      u0 v0 w0 7 1 inlet0 w1 15 2)
    (hsecond : ThreeTailStep (decide ((start+1)%2=0)) false
      u1 v1 w1 15 2 inlet1 w2 z2 5) :
    False := by
  by_cases heven : start%2=0
  · have hbad : (2 : Nat)=8 :=
      high_one_seven_last_eq_eight u0 v0 w0 inlet0 w1 15 2
        (by simpa only [heven,decide_true] using hfirst)
    exact (by decide : (2 : Nat) ≠ 8) hbad
  · have hnext := next_even start heven
    have hbad : (5 : Nat)=8 :=
      high_two_fifteen_last_eq_eight u1 v1 w1 inlet1 w2 z2 5
        (by simpa only [hnext,decide_true] using hsecond)
    exact (by decide : (5 : Nat) ≠ 8) hbad

#print axioms no_two_consecutive_mirrored_outer_edges

end UniformSixRelaxationProbe.MirroredOuterThreeIncompatibility
