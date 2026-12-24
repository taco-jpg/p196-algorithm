import P196.Direct196Overflow.SharedFourCycle
import P196.Direct196Overflow.SharedFiveCycle
import P196.Agent124ForwardInvariant.A124W3Final

/-! Fixed saved-walk membership in the existing verified forward invariant.
Only lookupC is evaluated. No forward or backward closure is regenerated.
All supplied entry/cycle rows survive this filter; this does not assert that
the walks lift to any actual decimal orbit. -/
namespace Direct196Overflow.SavedWalkForwardFilter
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def allowed3 (w : List Nat) : Bool :=
  (Agent124.CodeCert.lookupC Agent124.FwdW3.fset
    (SevenColumn.Certificate.wordCode (w.take 3))).isSome

theorem four_entries_allowed :
    ∀ i : Fin 3,
      (SharedFourCycle.target i ::
        (SharedFourCycle.entry i).map Prod.fst).all allowed3=true := by
  decide +kernel

theorem four_cycle_allowed :
    (SharedFourCycle.cycleRoot ::
      SharedFourCycle.cycle.map Prod.fst).all allowed3=true := by
  decide +kernel

theorem five_entries_allowed :
    ∀ i : Fin 4,
      (SharedFiveCycle.target i ::
        (SharedFiveCycle.entry i).map Prod.fst).all allowed3=true := by
  decide +kernel

theorem five_cycle_allowed :
    (SharedFiveCycle.cycleRoot ::
      SharedFiveCycle.cycle.map Prod.fst).all allowed3=true := by
  decide +kernel

#print axioms four_entries_allowed
#print axioms four_cycle_allowed
#print axioms five_entries_allowed
#print axioms five_cycle_allowed
end Direct196Overflow.SavedWalkForwardFilter
