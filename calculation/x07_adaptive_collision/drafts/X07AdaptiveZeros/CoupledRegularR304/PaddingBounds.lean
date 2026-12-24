import P196.X07AdaptiveZeros.CoupledRegularR304.TraceAssembly
import P196.X07AdaptiveZeros.PhasePotential

/-! The fixed insertion cut lies inside the recorded zero interval at every
source row. This checks only the saved gap/width fields; the accepted trace
and actual zero-gap theorem supply their physical meaning. -/
namespace X07AdaptiveZeros.CoupledRegularR304
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem saved_padding_checks :
    (∀ t : Fin 490, (row t.val).lo≤256 ∧ 258≤(row t.val).hi) ∧
    (∀ t : Fin 491, 618≤(row t.val).width) := by
  decide +kernel

attribute [local irreducible] row model regularGap

theorem row_padding_source_bounds (h : Nat) (hh : h<490) :
    (row h).lo≤256 ∧ 258≤(row h).hi :=
  saved_padding_checks.1 ⟨h,hh⟩

theorem row_padding_width (h : Nat) (hh : h≤490) :
    618≤(row h).width :=
  saved_padding_checks.2 ⟨h,by omega⟩

theorem model_padding_width (h : Nat) (hh : h≤490) :
    618≤(model h).1 := by
  rw [(recorded_model_representation h hh).1]
  exact row_padding_width h hh

theorem model_padding_zeros (h : Nat) (hh : h<490) :
    (model h).2 256=0 ∧ (model h).2 257=0 := by
  have hbound : 304≤(phaseWord 16 304).length := by
    rw [phase16_length 304 (by omega)]
    omega
  have hinit : PaperBandBudgets.Band (regularColumns 304) 8 304 0 := by
    intro i hlo hhi
    exact phase16_zero_columns 304 i (by omega) hlo hhi
  have hz : PaperBandBudgets.Band (model h).2
      (regularGap 304 h).1 (regularGap 304 h).2 0 := by
    simpa only [model,regularGap] using
      zero_gap_trajectory (regularColumns 304) (phaseWord 16 304).length 8 304 h
        (regular_admissible 304) hbound hinit
  rw [recorded_model_gap h (by omega)] at hz
  have hb := row_padding_source_bounds h hh
  exact ⟨hz 256 hb.1 (by simpa only [Row.gap] using (show 256<(row h).hi by omega)),
    hz 257 (by simpa only [Row.gap] using (show (row h).lo≤257 by omega))
      (by simpa only [Row.gap] using (show 257<(row h).hi by omega))⟩

#print axioms row_padding_source_bounds
#print axioms row_padding_width
#print axioms model_padding_width
#print axioms model_padding_zeros
end X07AdaptiveZeros.CoupledRegularR304
