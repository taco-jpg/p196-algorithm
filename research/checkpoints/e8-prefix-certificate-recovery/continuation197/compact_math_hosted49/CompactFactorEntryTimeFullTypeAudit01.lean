import CompactFactorEntryTime

namespace CompactFactorEntryTimeAudit
set_option autoImplicit false
set_option pp.all true
set_option pp.universes true

example : ∀ (C : List Nat) (q n t : Nat),
    C.length = 66 →
    Lychrel196.orbit
        (Agent120.Neutral.val 10 (P8UniversalPump.template 0 q C)) n =
      Lychrel196.orbit 196 t →
    283 + 80*q ≤ t :=
  @Rec0Rotation.CompactFactorEntryTime.factor32_orbit_join_time

example : ∀ (C : List Nat) (q n t : Nat),
    C.length = 66 → 240 ≤ q →
    Lychrel196.orbit
        (Agent120.Neutral.val 10 (P8UniversalPump.template 0 q C)) n =
      Lychrel196.orbit 196 t →
    19483 ≤ t :=
  @Rec0Rotation.CompactFactorEntryTime.factor32_rendered_join_time

#print Rec0Rotation.CompactFactorEntryTime.factor32_orbit_join_time
#print axioms Rec0Rotation.CompactFactorEntryTime.factor32_orbit_join_time
#print Rec0Rotation.CompactFactorEntryTime.factor32_rendered_join_time
#print axioms Rec0Rotation.CompactFactorEntryTime.factor32_rendered_join_time
end CompactFactorEntryTimeAudit
