import P196.Periodic.AffineReturns.AffineRuns.Returns

/-! A control separating original cycle offsets from transient forcing. -/

namespace PaperAffineDynamics

open PaperAffineRuns MovingCorridorFlux

def feedingMatrix (i j : Nat) : Int := if i = 0 ∧ j < 2 then 1 else 0
def feedingOffset (i : Nat) : Int := if i = 1 then 1 else 0

theorem feeding_matrix_conserved :
    Nonnegative 2 feedingMatrix ∧ Conserves 2 (fun _ => 1) feedingMatrix := by
  constructor
  · intro i hi j hj
    unfold feedingMatrix
    split <;> omega
  · intro j hj
    have h : j = 0 ∨ j = 1 := by omega
    rcases h with rfl | rfl <;> decide

theorem transient_feeding_orbit (t : Nat) :
    affineOrbit 2 feedingMatrix feedingOffset feedingOffset t 0 = (t : Int) ∧
      affineOrbit 2 feedingMatrix feedingOffset feedingOffset t 1 = 1 := by
  induction t with
  | zero => decide
  | succ t ih =>
    simp [affineOrbit,affine,dot,prefixSum,feedingMatrix,feedingOffset]
    omega

/-- The cycle at coordinate zero has original offset zero but gains one
per return because its incoming transient coordinate is constantly one. -/
theorem transient_forcing_distinction :
    Nonnegative 2 feedingMatrix ∧ Conserves 2 (fun _ => 1) feedingMatrix ∧
    feedingMatrix 0 0 = 1 ∧ feedingMatrix 0 1 = 1 ∧
    (∀ j, j < 2 → feedingMatrix 1 j = 0) ∧ feedingOffset 0 = 0 ∧
    ∀ t, affineOrbit 2 feedingMatrix feedingOffset feedingOffset t 0 = (t : Int) ∧
      affineOrbit 2 feedingMatrix feedingOffset feedingOffset t 1 = 1 := by
  refine ⟨feeding_matrix_conserved.1,feeding_matrix_conserved.2,by decide,by decide,
    ?_,by decide,transient_feeding_orbit⟩
  intro j hj
  simp [feedingMatrix]

#print axioms feeding_matrix_conserved
#print axioms transient_feeding_orbit
#print axioms transient_forcing_distinction

end PaperAffineDynamics
