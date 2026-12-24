import P196.NeutralNineBoundaryClock.PredecessorTrace.SaturatedTargetConverse

/-! A complete raw-output control for the high-guard premise. This word
passes the local neutral route and the original moving crop equality,
but fails the original exterior prefix guard. It is not a cap witness. -/
namespace NeutralNineBoundaryClock.PredecessorTrace.SaturatedTarget

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76LiteralBridge.AlternatingCharge
open NeutralNineLeftCharge NeutralNineTailBudget

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def omittedGuardSource : List Nat := [18,13,4,4]++List.replicate 16 9
def omittedGuardTarget : List Nat := [7]++List.replicate 19 9

theorem omitted_guard_route :
    Route 3 ([4,4]++List.replicate 16 9) 1 := by
  apply Route.move
  apply Route.move
  exact route_nines 1 16 (Or.inl rfl)

/-- Exact full words, true carry, genuine crop and actual failed guard.
All computations use the original phase-seven frame. -/
theorem omitted_guard_exact_control :
    leftCarry omittedGuardSource 7=0 ∧
    highGuard (tableFrame (7%76))
      (exitCarry (omittedGuardSource++[9,9]).reverse
        (1-leftCarry omittedGuardSource 7))=false ∧
    frameWindow (leftFrameAt 7 (leftCarry omittedGuardSource 7))
      (omittedGuardSource++[9,9])=targetWord 7 omittedGuardTarget := by
  decide +kernel

theorem omitted_guard_not_accepted :
    ¬Accept (leftFrameAt 7 (leftCarry omittedGuardSource 7))
      (omittedGuardSource++[9,9]) (omittedGuardTarget++[9,9]) := by
  intro h
  have hg : highGuard (tableFrame (7%76))
      (exitCarry (omittedGuardSource++[9,9]).reverse
        (1-leftCarry omittedGuardSource 7))=true := by
    simpa only [leftFrameAt,PeriodicCapGluing.leftFrame,highGuard] using h.2.1
  rw [omitted_guard_exact_control.2.1] at hg
  cases hg

#print axioms omitted_guard_route
#print axioms omitted_guard_exact_control
#print axioms omitted_guard_not_accepted
end NeutralNineBoundaryClock.PredecessorTrace.SaturatedTarget
