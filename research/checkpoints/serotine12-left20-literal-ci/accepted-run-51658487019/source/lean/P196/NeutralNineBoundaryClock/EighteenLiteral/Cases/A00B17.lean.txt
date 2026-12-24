import P196.NeutralNineBoundaryClock.NineteenLiteral.Domain

/-! Fixed fresh pair(0,17), second coefficient different from nine.
All76 original phases and horizon228 remain. Source-only until strict
build, official replay and axiom audit. No nineteen-tail case is evaluated. -/
namespace NeutralNineBoundaryClock.EighteenLiteral

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- All76 phases for this exact fresh eighteen-tail literal word. -/
theorem case_a00_b17_follows_228_eq_false :
    ∀ t : Fin 76,
      NeutralNineBoundaryClock.NineteenLiteral.originalFollows 228 t.val
        ([0,17]++List.replicate 18 9) = false := by
  decide +kernel

#print axioms case_a00_b17_follows_228_eq_false

end NeutralNineBoundaryClock.EighteenLiteral
