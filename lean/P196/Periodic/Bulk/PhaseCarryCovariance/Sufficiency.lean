import P196.Periodic.Bulk.PhaseCarryCovariance.Model

/-! Every divisor of99 is realized by beta=1 and alpha=0. The source
covariance follows from the general actual-carry telescope; no selected
test equations or finite modulus scan are used for sufficiency. -/

namespace PaperPhaseCarryCovariance

open PaperSpatialWeightsMod198 PaperBulkLinearCharges

def standardParameters (i : Nat) : Int := if i < 8 then 1 else 0

theorem standard_phase_weights : phaseWeights standardParameters = standardWeights := by
  funext i
  by_cases h : i < 384
  · have hb : i / 48 < 8 := by omega
    simp only [phaseWeights, parameterIndex, weightFactor, standardParameters,
      standardWeights, h, hb, if_true, Int.mul_one]
  · have hb : ¬8 + i - 384 < 8 := by omega
    simp only [phaseWeights, parameterIndex, weightFactor, standardParameters,
      standardWeights, h, hb, if_false, Int.mul_zero]

theorem single_covariance_reduce (M N : Int) (w : Nat → Int)
    (hMN : M ∣ N) (h : SingleCovariance N w) : SingleCovariance M w := by
  intro tag ht a d ha hd e he
  exact Int.dvd_trans hMN (h tag ht a d ha hd e he)

theorem standard_parameters_covariance (M : Nat) (hM : M ∣ 99) :
    SingleCovariance M (phaseWeights standardParameters) := by
  rw [standard_phase_weights]
  exact single_covariance_reduce M 99 standardWeights (Int.ofNat_dvd.mpr hM)
    (full_covariance_restrict 99 standardWeights standard_actual_covariance)

theorem feasible_of_divisor (M : Nat) (hM : M ∣ 99) : Feasible M := by
  refine ⟨standardParameters, ?_, standard_parameters_covariance M hM⟩
  exact Cong.refl M 1

end PaperPhaseCarryCovariance
