import P196.FixedTraceK4Cut.Data
import Lean.Elab.Tactic.Omega

namespace N76FixedTraceK4Cut
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def stateB (i state : Nat) : Bool :=
  (!domainB masks i state) ||
    (List.range (parameters i).portCount).all fun e =>
      (List.range 2).all fun beta => pointB (parameters i) masks i state e beta

/-- Nineteen source states with a fixed fourth coefficient. -/
def rowB (i row : Nat) : Bool :=
  (List.range 19).all fun column => stateB i (column+19*row)

theorem rowsB_sound (i : Nat)
    (h : ∀ row : Fin 19, rowB i row.val=true) :
    stageB parameters masks i=true := by
  unfold stageB
  apply List.all_eq_true.mpr
  intro state hstate
  have hs : state<361 := List.mem_range.mp hstate
  let row : Fin 19 := ⟨state/19,by omega⟩
  have hr := h row
  unfold rowB at hr
  have hc := List.all_eq_true.mp hr (state%19)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  simpa only [row,Nat.mod_add_div,stateB] using hc

#print axioms rowsB_sound
end N76FixedTraceK4Cut
