import P196.NeutralNineBoundaryClock.EighteenCharged.Domain

/-! Pending exact phases58 and59, coefficients4..18, second
coefficient0..18 except9. Only the charge of the original returning cap
filters inputs; the complete original228-edge predicate is unchanged.
No native acceptance has yet occurred for this source. -/
namespace NeutralNineBoundaryClock.EighteenCharged

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem phase_pair_29_rejects : ∀ j : Fin 2, RemainingAt (58+j.val) := by
  decide +kernel

#print axioms phase_pair_29_rejects
end NeutralNineBoundaryClock.EighteenCharged
