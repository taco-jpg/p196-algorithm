import P196.Boundaries.Scalar240.OuterColumns.OuterHead

namespace W20ScalarT240
set_option autoImplicit false
set_option Elab.async false

/-- The nonmoving phase-26 second output has size at most twelve when
the defective first coefficient is twelve. -/
theorem defective_phase26_second_bound (y c b : Nat) (hc : c ≤ 1)
    (hb : b = (y + 1) % 10 + (12 + c) % 10) : b ≤ 12 := by
  omega

/-- The three-edge 26→27→28→29 obstruction after retaining the actual
carry link through the second coefficient.  The source phase-27 second
coefficient is b, its inward carry is c, and the phase-28 second is d. -/
theorem defective_phase26_arithmetic_impossible (b c d : Nat)
    (hb : b ≤ 12) (hc : c ≤ 1)
    (hcarry : (b + c) / 10 = 1)
    (hnext : d = b % 10 + (b + c) % 10)
    (hfinish : (d + 1) % 10 + 9 = 17) : False := by
  omega

#print axioms defective_phase26_second_bound
#print axioms defective_phase26_arithmetic_impossible
end W20ScalarT240
