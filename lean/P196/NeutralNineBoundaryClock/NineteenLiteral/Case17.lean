import P196.NeutralNineBoundaryClock.NineteenLiteral.Domain

/-! Fixed coefficient17: all76 original phases, unchanged horizon228.
Source-only candidate until strict build, official replay and axiom audit.
This module performs one bounded finite kernel decision independently. -/
namespace NeutralNineBoundaryClock.NineteenLiteral

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- Every original phase rejects this exact nineteen-tail literal row. -/
theorem case17_follows_228_eq_false :
    ∀ t : Fin 76,
      originalFollows 228 t.val (17 :: List.replicate 19 9) = false := by
  decide +kernel

#print axioms case17_follows_228_eq_false

end NeutralNineBoundaryClock.NineteenLiteral
