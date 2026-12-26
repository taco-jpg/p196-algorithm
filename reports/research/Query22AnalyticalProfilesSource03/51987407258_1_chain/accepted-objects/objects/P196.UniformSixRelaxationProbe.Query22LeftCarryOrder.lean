import P196.UniformSixRelaxationProbe.Query22FifthDepthProfile
import P196.UniformSixRelaxationProbe.Query22FifthPatternTenExclusion

/-! Left fourth-depth carry order on the SAME two observed Query22 laps.
This module composes the universal Fourth/Fifth profiles with the generic
forbidden-pattern supplier. Both laps retain their own actual carry bits.
Source-only: the profile and exclusion imports are native-pending. -/

namespace UniformSixRelaxationProbe.Query22LeftCarryOrder

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

open Query22TwoLapTwentyFourRules

private theorem carry_order_of_profiles_at
    (A L H : Nat → Nat → Nat) (r : Rules A L H)
    (s : Nat) (heven : s % 2 = 0) (horizon : s + 4 ≤ 22)
    (h04 : A s 4 = 0)
    (h14 : A (s + 1) 4 = 10)
    (h24 : A (s + 2) 4 = 0)
    (h34 : A (s + 3) 4 = 6)
    (h05 : A s 5 = 9)
    (h15 : A (s + 1) 5 = 2 + 5 * L (s + 2) 4)
    (h25 : A (s + 2) 5 = 6 + 9 * L (s + 2) 4)
    (h35 : A (s + 3) 5 = 11 + 4 * L (s + 4) 4)
    (h45 : A (s + 4) 5 = 2 + 9 * L (s + 4) 4) :
    L (s + 2) 4 ≤ L (s + 4) 4 := by
  have hp : L (s + 2) 4 ≤ 1 :=
    (r.bounds (s + 2) (by omega) 4).2.1
  by_cases hle : L (s + 2) 4 ≤ L (s + 4) 4
  · exact hle
  · have hp1 : L (s + 2) 4 = 1 := by omega
    have hq0 : L (s + 4) 4 = 0 := by omega
    exact False.elim
      (Query22FifthPatternTenExclusion.fifth_pattern_10_forbidden_at
        A L H r s heven horizon h04 h14 h24 h34 h05
        (by omega) (by omega) (by omega) (by omega))

/-- The left carry pair is ordered independently at offsets 0 and 12. -/
theorem left_carries_ordered
    (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (values : Query22TwoLapFiniteModel.Values A)
    (inlets : Query22TwoLapFiniteModel.Inlets L) :
    L 2 4 ≤ L 4 4 ∧ L 14 4 ≤ L 16 4 := by
  obtain ⟨fourth, _⟩ :=
    Query22FourthDepthNecessity.fourth_depth_forced A L H r values inlets
  obtain ⟨evenProfile, oddProfile⟩ :=
    Query22FifthDepthProfile.fifth_depth_profile A L H r values inlets
  rcases fourth with
    ⟨a0, a1, a2, a3, _, _, _, _, _, _, _, _,
      a12, a13, a14, a15, _, _, _, _, _, _, _⟩
  rcases evenProfile with
    ⟨e0, e2, e4, _, _, _, e12, e14, e16, _, _⟩
  rcases oddProfile with
    ⟨o1, o3, _, _, _, _, o13, o15, _, _⟩
  constructor
  · exact carry_order_of_profiles_at A L H r 0 (by decide) (by decide)
      a0 a1 a2 a3 e0.1 o1.1 e2 o3.1 e4
  · exact carry_order_of_profiles_at A L H r 12 (by decide) (by decide)
      a12 a13 a14 a15 e12.1 o13.1 e14 o15.1 e16

end UniformSixRelaxationProbe.Query22LeftCarryOrder

#print axioms UniformSixRelaxationProbe.Query22LeftCarryOrder.left_carries_ordered
