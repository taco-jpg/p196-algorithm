import P196.Periodic.Bulk.PhaseCarryCovariance.Model

/-! Exactly392 independent integer representatives suffice: eight beta
coordinates and384 phase/spatial alpha coordinates. Normalization remains
a congruence, so arbitrary representatives of the residue classes are
allowed. The total-function interface has no extra effective variables. -/

namespace PaperPhaseCarryCovariance

open PaperSpatialWeightsMod198 PaperBulkLinearCharges PaperAffineRuns

theorem charge_agreement_392 (x y : Nat → Int)
    (hxy : ∀ i, i < 392 → x i = y i) (t : Nat) (ht : t < 8) (P d : Nat → Int) :
    charge (phaseWeights x) t P d = charge (phaseWeights y) t P d := by
  rw [phase_charge x t ht, phase_charge y t ht]
  apply sum_congr
  intro j hj
  rw [hxy t (by omega), hxy (8 + 48 * t + j) (by omega)]

theorem covariance_agreement_392 (M : Int) (x y : Nat → Int)
    (hxy : ∀ i, i < 392 → x i = y i)
    (h : SingleCovariance M (phaseWeights x)) : SingleCovariance M (phaseWeights y) := by
  intro tag ht a d ha hd e he
  have hb := (validTag_bounds tag ht.1).1
  have hp : phase tag < 8 := by unfold phase; omega
  rw [←charge_agreement_392 x y hxy (nextPhase tag)
    (show nextPhase tag < 8 from Nat.mod_lt _ (by decide)),
    ←charge_agreement_392 x y hxy (phase tag) hp]
  exact h tag ht a d ha hd e he

def extendParameters (x : Fin 392 → Int) (i : Nat) : Int :=
  if h : i < 392 then x ⟨i, h⟩ else 0

def FiniteFeasible (M : Nat) : Prop :=
  ∃ x : Fin 392 → Int, Cong M (x ⟨0, by decide⟩) 1 ∧
    SingleCovariance M (phaseWeights (extendParameters x))

theorem finite_feasibility_iff (M : Nat) : FiniteFeasible M ↔ Feasible M := by
  constructor
  · rintro ⟨x, hx, hc⟩
    refine ⟨extendParameters x, ?_, hc⟩
    simpa only [extendParameters, dif_pos (by decide : 0 < 392)] using hx
  · rintro ⟨x, hx, hc⟩
    let y : Fin 392 → Int := fun i => x i.val
    refine ⟨y, hx, ?_⟩
    apply covariance_agreement_392 M x (extendParameters y) _ hc
    intro i hi
    simp only [extendParameters, dif_pos hi, y]

end PaperPhaseCarryCovariance
