import P196.CarryArithmetic.SpatialWeightsMod198.Semantics

/-! A finite768-coordinate interface for the source ansatz. Values
outside the eight48-cell pair-weight and carry-weight blocks are unused. -/

namespace PaperSpatialWeightsMod198

open PaperBulkLinearCharges PaperAffineRuns

theorem charge_agreement_768 (x y : Nat → Int)
    (hxy : ∀ i, i < 768 → x i = y i) (t : Nat) (ht : t < 8) (P d : Nat → Int) :
    charge x t P d = charge y t P d := by
  apply sum_congr
  intro j hj
  rw [hxy (48 * t + j) (by omega), hxy (384 + 48 * t + j) (by omega)]

theorem covariance_agreement_768 (M : Int) (x y : Nat → Int)
    (hxy : ∀ i, i < 768 → x i = y i) (hx : ActualCovariance M x) : ActualCovariance M y := by
  intro tag hv a d ha hd e he
  have hb := (validTag_bounds tag hv).1
  have hp : phase tag < 8 := by unfold phase; omega
  rw [←charge_agreement_768 x y hxy (nextPhase tag)
    (show nextPhase tag < 8 from Nat.mod_lt _ (by decide)),
    ←charge_agreement_768 x y hxy (phase tag) hp]
  exact hx tag hv a d ha hd e he

def extendWeights (x : Fin 768 → Int) (i : Nat) : Int :=
  if h : i < 768 then x ⟨i, h⟩ else 0

def FiniteFeasible (M : Nat) : Prop :=
  ∃ x : Fin 768 → Int, Cong M (x ⟨0, by decide⟩) 1 ∧ ActualCovariance M (extendWeights x)

theorem finite_feasibility_iff (M : Nat) : FiniteFeasible M ↔
    ∃ x : Nat → Int, Cong M (x 0) 1 ∧ ActualCovariance M x := by
  constructor
  · rintro ⟨x, hx, hc⟩
    refine ⟨extendWeights x, ?_, hc⟩
    simpa only [extendWeights, dif_pos (by decide : 0 < 768)] using hx
  · rintro ⟨x, hx, hc⟩
    let y : Fin 768 → Int := fun i => x i.val
    refine ⟨y, hx, ?_⟩
    apply covariance_agreement_768 M x (extendWeights y) _ hc
    intro i hi
    simp only [extendWeights, dif_pos hi, y]

end PaperSpatialWeightsMod198
