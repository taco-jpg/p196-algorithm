import P196.NeutralNineBoundaryClock.NineteenLiteral.Domain

/-! One finite kernel certificate for the complete original literal domain. -/
namespace NeutralNineBoundaryClock.NineteenLiteral

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- The single finite kernel decision for the complete literal domain. -/
theorem survivors_eq_nil : survivors = [] := by
  decide +kernel

/-- Direct form of the certificate for the original accepted predicate. -/
theorem follows_228_eq_false (x t : Nat) (hx : x < 19) (ht : t < 76) :
    originalFollows 228 t (x :: List.replicate 19 9) = false :=
  rejects_of_survivors_nil survivors_eq_nil x t hx ht

#print axioms survivors_eq_nil
#print axioms follows_228_eq_false

end NeutralNineBoundaryClock.NineteenLiteral
