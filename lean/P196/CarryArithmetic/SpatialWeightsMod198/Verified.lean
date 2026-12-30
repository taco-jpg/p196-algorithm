import P196.CarryArithmetic.SpatialWeightsMod198.Semantics
import P196.CarryArithmetic.SpatialWeightsMod198.Phase0
import P196.CarryArithmetic.SpatialWeightsMod198.Phase1
import P196.CarryArithmetic.SpatialWeightsMod198.Phase2
import P196.CarryArithmetic.SpatialWeightsMod198.Phase3
import P196.CarryArithmetic.SpatialWeightsMod198.Phase4
import P196.CarryArithmetic.SpatialWeightsMod198.Phase5
import P196.CarryArithmetic.SpatialWeightsMod198.Phase6
import P196.CarryArithmetic.SpatialWeightsMod198.Phase7

/-! Assembly of all2252 genuine carry problems and the exact source
matrix bridge. Every finite witness is discharged by the phase checks. -/

namespace PaperSpatialWeightsMod198

open PaperBulkLinearCharges

set_option maxRecDepth 100000

theorem all_phases_verified (t : Nat) (ht : t < 8) : phaseOK t (carryTable t) = true := by
  have hh : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact phase0_verified
  · exact phase1_verified
  · exact phase2_verified
  · exact phase3_verified
  · exact phase4_verified
  · exact phase5_verified
  · exact phase6_verified
  · exact phase7_verified

theorem carry_data_verified : CarryDataVerified := by
  intro tag hv
  have hb := (validTag_bounds tag hv).1
  have hp : phase tag < 8 := by unfold phase; omega
  have hs : slot tag < 289 := by unfold slot; omega
  have he : 289 * phase tag + slot tag = tag := by unfold phase slot; omega
  have hh := (List.all_eq_true.mp (all_phases_verified (phase tag) hp))
    (slot tag) (List.mem_range.mpr hs)
  simpa only [he, hv, Bool.not_true, Bool.false_or, witness] using hh

theorem actual_carry_semantics (tag : Nat) (hv : validTag tag = true) :
    CyclicCarry true (input tag) (bit (witness tag).ascending) ∧
    CyclicCarry false (input tag) (oldD tag) ∧
    CyclicCarry true (newRow tag) (bit (witness tag).nextAscending) ∧
    CyclicCarry false (newRow tag) (newD tag) :=
  (witnessOK_semantics tag (witness tag) (carry_data_verified tag hv)).2

theorem actual_input_carries_unique (tag : Nat) (hv : validTag tag = true)
    (up : Bool) (c d : Nat → Int) (hc : CyclicCarry up (input tag) c)
    (hd : CyclicCarry up (input tag) d) : ∀ i, i < 48 → c i = d i := by
  have hh := (witnessOK_semantics tag (witness tag) (carry_data_verified tag hv)).1.1
  exact cyclicCarry_unique up (input tag) c d ⟨0, by decide, hh⟩ hc hd

theorem actual_output_carries_unique (tag : Nat) (hv : validTag tag = true)
    (up : Bool) (c d : Nat → Int) (hc : CyclicCarry up (newRow tag) c)
    (hd : CyclicCarry up (newRow tag) d) : ∀ i, i < 48 → c i = d i := by
  have hh := (witnessOK_semantics tag (witness tag) (carry_data_verified tag hv)).1.2
  exact cyclicCarry_unique up (newRow tag) c d ⟨(witness tag).nextAnchor, hh.1, hh.2⟩ hc hd

theorem actual_covariance_iff (M : Int) (x : Nat → Int) :
    ActualCovariance M x ↔ ComputedCovariance M x :=
  actual_computed_iff carry_data_verified M x

theorem reference_tests_valid : ∀ t, t < 8 → validTag (baseTag t) = true := by
  decide +kernel

theorem actual_matrix_equations (M : Int) (x : Nat → Int) (h : ActualCovariance M x) :
    ∀ tag, validTag tag = true → Cong M (evaluate (equationTerms tag) x) 0 := by
  have hc := (actual_covariance_iff M x).mp h
  intro tag hv
  have hb := (validTag_bounds tag hv).1
  have hp : phase tag < 8 := by unfold phase; omega
  exact source_equation_cong M x tag (hc tag hv)
    (hc (baseTag (phase tag)) (reference_tests_valid (phase tag) hp))

theorem testTags_nodup : testTags.Nodup := by
  exact List.Pairwise.filter _ List.nodup_range

end PaperSpatialWeightsMod198
