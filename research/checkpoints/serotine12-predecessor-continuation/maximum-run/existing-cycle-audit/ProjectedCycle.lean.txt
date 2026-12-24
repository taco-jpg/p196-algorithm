import P196.NeutralNineBoundaryClock.State

/-! A proposed explicit closed trace in the necessary boundary relation.
This is not a cap witness: no coefficient word or Accept edge is supplied.
The certificate remains pending until compilation and official replay. -/
namespace NeutralNineBoundaryClock.ProjectedCycle

open NeutralNineTailBudget
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def clock (initial t : Nat) : Nat :=
  if ((t+1)/2)%2=0 then initial else 1-initial

def evenDefect (initial t : Nat) : Nat :=
  let c := clock initial t
  if move t+move (t+1)=0 then 4+10*c
  else if c=0 then 7 else 11

def state (initial t : Nat) : BoundaryState :=
  if t%2=0 then
    ⟨1,evenDefect initial t,clock initial t⟩
  else
    ⟨move (t-1),oppositeBand (evenDefect initial (t-1)),clock initial t⟩

/-- Exact228 closure of two explicit necessary-state traces, one for each
initial carry. A cycle here does not imply a physical neutral LEFT cap. -/
theorem projected_cycles : ∀ initial : Fin 2, ∀ t : Fin 228,
    GoodBoundary t.val (state initial.val t.val) ∧
    BoundaryEdge t.val (state initial.val t.val)
      (state initial.val ((t.val+1)%228)) := by
  decide +kernel

#print axioms projected_cycles
end NeutralNineBoundaryClock.ProjectedCycle
