import P196.Boundaries.Scalar240.Suffixes.PenultRelation

namespace W20ScalarT240
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option Elab.async false

def penultStages : List (List (List Nat)) := [
  [
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  ],
  [
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    [9,10,11,12,13,14,15,16,17,18],
    [5,14],
    [9,10,11,12,13,14,15],
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    [2,3,4,5,6,7,8,9],
    [8,17],
    [9,10,11,12,13,14,15,16,17,18],
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    [9,10,11,12,13,14],
    [2,11],
    [1,2,3,4,5,6,7,8,9]
  ],
  [
    [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    [12,16],
    [5,14],
    [9,10,11,12,13,14,15],
    [0,1,2,3,4,5,6,7,10,11,12],
    [4,8],
    [8,17],
    [9,10,11,12,13,14,15,16,17,18],
    [4,5,6,7,8,13,14,15,16,17,18],
    [10],
    [2],
    [1,2,3,4,5,6,7,8,9]
  ],
  [
    [4,8,13,17],
    [12,16],
    [5,14],
    [9,10,11,12,13,14,15],
    [2,6,11],
    [4,8],
    [8,17],
    [11,12,13,16,17,18],
    [5,14],
    [10],
    [2],
    [2,3,4,5,6,7,8,9]
  ],
  [
    [4,8,13,17],
    [12,16],
    [5,14],
    [10,12,15],
    [2,6,11],
    [4,8],
    [8,17],
    [12,16],
    [5,14],
    [10],
    [2],
    [2,4,6,8]
  ]
]

def penultDomain (stage phase : Nat) : List Nat :=
  (penultStages.getD stage []).getD (phase%12) []

def penultPrune (stage phase : Nat) : List Nat :=
  (penultDomain stage phase).filter fun x =>
    (penultDomain stage ((phase+11)%12)).any (fun y => penultB ((phase+11)%12) y x) &&
    (penultDomain stage ((phase+1)%12)).any (fun y => penultB phase x y)

/-- Four exact incoming/outgoing pruning rounds. This is a finite certificate
for the explicit arithmetic relation, not a claim of12-periodic cap words. -/
theorem penult_prune_checked :
    ∀ k : Fin 4, ∀ p : Fin 12,
      penultDomain (k.val+1) p.val=penultPrune k.val p.val := by
  decide +kernel

theorem penult_initial_checked :
    ∀ p : Fin 12, penultDomain 0 p.val=List.range 19 := by
  decide +kernel

theorem penult_no_nine_checked : ∀ p : Fin 12, 9∉penultDomain 4 p.val := by
  decide +kernel

/-- This relaxed cycle prevents interpreting the necessary projection as
an all-phase scalar-tail peeling theorem. It is not a physical cap witness. -/
def penultRelaxedCycle : List Nat := [4,12,5,10,2,4,8,12,5,10,2,2]

theorem penult_relaxed_cycle_checked :
    ∀ t : Fin 12, penultB t.val (penultRelaxedCycle.getD t.val 0)
      (penultRelaxedCycle.getD ((t.val+1)%12) 0)=true := by
  decide +kernel

theorem penult_relaxed_cycle_not_scalar : penultRelaxedCycle.getD 0 0≠scalar 0 := by
  decide +kernel


theorem penult_phase_nine_checked : penultDomain 4 9=[10] := by rfl
theorem penult_phase_ten_checked : penultDomain 4 10=[2] := by rfl
#print axioms penult_prune_checked
#print axioms penult_initial_checked
#print axioms penult_no_nine_checked
#print axioms penult_relaxed_cycle_checked
end W20ScalarT240
