import P196.W20ScalarT240.Terminal73WholeIncomingDefs

/-!
A literal escape from the three-row state exposed by the accepted tenth-column
profile. This is a statement about Column and its shared scalar exits only.
It asserts neither capsB nor a complete original-row realization.
-/
namespace W20ScalarT240.Terminal13TenthColumnEscape
open Terminal73WholeIncoming
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def entryState : State := ⟨1,0,0,0,1,1,9⟩
def middleState : State := ⟨0,0,0,0,1,1,9⟩
def exitState : State := ⟨0,0,0,0,1,1,8⟩

theorem first_column : Column entryState middleState 4 9 18 := by
  unfold Column Bounded entryState middleState
  decide +kernel

theorem second_column : Column middleState exitState 4 8 17 := by
  unfold Column Bounded middleState exitState
  decide +kernel

theorem last_column : Column exitState exitState 4 8 16 := by
  unfold Column Bounded exitState
  decide +kernel

/-- The fixed scalar stock at the allowed base160 fits the final column. -/
theorem scalar_exit :
    scalar (160+13)=4 ∧ scalar (160+14)=8 ∧ scalar (160+15)=16 ∧
    exitState.loA=scalarCarry (160+13) ∧
    exitState.hiA=scalarCarry (160+13) ∧
    exitState.loB=scalarCarry (160+14) ∧
    exitState.hiB=scalarCarry (160+14) ∧
    exitState.loC=scalarCarry (160+15) ∧
    exitState.hiC=scalarCarry (160+15) ∧
    2*scalarDigit (160+13)=scalar (160+14) ∧
    scalarDigit (160+14)+exitState.prevB=scalar (160+15) := by
  decide +kernel

/-- Column plus the shared final low/high equalities does not exclude entry. -/
theorem finite_escape :
    ∃ s t : State,
      Column entryState s 4 9 18 ∧
      Column s t 4 8 17 ∧
      Column t t 4 8 16 ∧
      t.loA=t.hiA ∧ t.loB=t.hiB ∧ t.loC=t.hiC := by
  exact ⟨middleState,exitState,first_column,second_column,last_column,rfl,rfl,rfl⟩

#print axioms first_column
#print axioms second_column
#print axioms last_column
#print axioms scalar_exit
#print axioms finite_escape
end W20ScalarT240.Terminal13TenthColumnEscape
