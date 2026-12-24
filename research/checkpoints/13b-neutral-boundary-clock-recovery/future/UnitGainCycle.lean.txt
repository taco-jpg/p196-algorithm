import P196.NeutralNineBoundaryClock.UnitGainState
import P196.NeutralNineBoundaryClock.ProjectedCycle

/-! Explicit exact228 cycles surviving the necessary strict-band and
unit-gain conditions. They provide no coefficient words or Accept edges,
so they are not cap witnesses or counterexamples to the physical result. -/
namespace NeutralNineBoundaryClock.UnitGainCycle

open NeutralNineTailBudget
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def codes : List (List Nat) := [
  [
    5,0,11,6,5,0,11,6,10,5,16,11,10,5,16,11,15,10,21,
    16,15,10,21,21,20,15,26,21,20,15,26,26,25,20,31,26,25,20,
    36,31,30,25,36,31,30,25,41,36,35,30,41,36,35,30,46,41,40,
    35,46,41,40,40,51,46,45,40,51,46,45,45,56,51,50,45,56,51,
    55,50,61,56,55,50,61,56,60,55,66,61,60,55,66,61,65,60,71,
    66,65,60,71,71,70,65,76,71,70,65,76,76,75,70,81,76,75,70,
    86,81,80,75,86,81,80,75,91,86,85,80,91,86,85,80,96,91,90,
    85,97,92,91,91,91,86,85,80,91,86,85,85,96,91,90,85,97,92,
    96,91,91,86,85,80,91,86,90,85,96,91,90,85,97,92,96,91,91,
    86,85,80,91,91,90,85,97,92,92,87,87,87,87,82,82,77,77,72,
    77,72,72,67,67,62,62,57,62,57,57,52,52,47,47,42,47,42,42,
    37,37,32,32,32,32,27,27,22,22,17,17,17,17,12,11,6,6,1
  ],
  [
    9,4,10,5,16,11,10,5,21,16,15,10,21,16,15,10,26,21,20,
    15,26,21,20,20,31,26,25,20,31,26,25,25,36,31,30,25,36,31,
    35,30,41,36,35,30,41,36,40,35,46,41,40,35,46,41,45,40,51,
    46,45,40,51,51,50,45,56,51,50,45,56,56,55,50,61,56,55,50,
    66,61,60,55,66,61,60,55,71,66,65,60,71,66,65,60,76,71,70,
    65,76,71,70,70,81,76,75,70,81,76,75,75,86,81,80,75,86,81,
    85,80,91,86,85,80,91,86,90,85,96,91,90,85,97,92,96,91,91,
    86,85,80,91,91,90,85,96,91,90,85,97,97,96,91,91,86,85,80,
    96,91,90,85,97,92,91,86,91,86,85,80,91,86,85,80,96,91,90,
    85,97,92,91,91,91,86,85,80,92,87,87,87,87,82,82,77,77,72,
    77,72,72,67,67,62,62,57,62,57,57,52,52,47,47,42,47,42,42,
    37,37,32,32,32,32,27,27,22,22,17,17,17,17,12,13,8,8,3
  ]
]

def state (initial t : Nat) : BoundaryState :=
  let phase := t%228
  let id := (codes.getD initial []).getD phase 0
  let c := ProjectedCycle.clock initial phase
  let base := if phase%2=0 then (if c=0 then 4 else 10)
    else (if c=0 then 0 else 14)
  ⟨id/5,base+id%5,c⟩

/-- Both initial carry classes retain an explicit closed walk in this
necessary projection. The final row is checked against the same row0. -/
theorem projected_cycles : ∀ initial : Fin 2, ∀ t : Fin 228,
    RefinedGoodBoundary t.val (state initial.val t.val) ∧
    RefinedBoundaryEdge t.val (state initial.val t.val)
      (state initial.val ((t.val+1)%228)) := by
  decide +kernel

#print axioms projected_cycles
end NeutralNineBoundaryClock.UnitGainCycle
