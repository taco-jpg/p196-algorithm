import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem base_row_1_0 : baseLineCheck 1 0=true := by
  decide +kernel

private theorem base_row_1_1 : baseLineCheck 1 1=true := by
  decide +kernel

private theorem base_row_1_2 : baseLineCheck 1 2=true := by
  decide +kernel

private theorem base_row_1_3 : baseLineCheck 1 3=true := by
  decide +kernel

private theorem base_row_1_4 : baseLineCheck 1 4=true := by
  decide +kernel

private theorem base_row_1_5 : baseLineCheck 1 5=true := by
  decide +kernel

private theorem base_row_1_6 : baseLineCheck 1 6=true := by
  decide +kernel

private theorem base_row_1_7 : baseLineCheck 1 7=true := by
  decide +kernel

private theorem base_row_1_8 : baseLineCheck 1 8=true := by
  decide +kernel

private theorem base_row_1_9 : baseLineCheck 1 9=true := by
  decide +kernel

private theorem base_row_1_10 : baseLineCheck 1 10=true := by
  decide +kernel

private theorem base_row_1_11 : baseLineCheck 1 11=true := by
  decide +kernel

private theorem base_row_1_12 : baseLineCheck 1 12=true := by
  decide +kernel

private theorem base_row_1_13 : baseLineCheck 1 13=true := by
  decide +kernel

private theorem base_row_1_14 : baseLineCheck 1 14=true := by
  decide +kernel

private theorem base_row_1_15 : baseLineCheck 1 15=true := by
  decide +kernel

private theorem base_row_1_16 : baseLineCheck 1 16=true := by
  decide +kernel

private theorem base_row_1_17 : baseLineCheck 1 17=true := by
  decide +kernel

private theorem base_row_1_18 : baseLineCheck 1 18=true := by
  decide +kernel

theorem base_slice_1 (p f t : Nat) (hp : p≤18) (hf : f≤18) (ht : t≤18) :
    BaseAt 1 p f t := by
  have h : baseLineCheck 1 p=true := by
    have hi : p∈List.range 19 := List.mem_range.mpr (by omega)
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact base_row_1_0
    · exact base_row_1_1
    · exact base_row_1_2
    · exact base_row_1_3
    · exact base_row_1_4
    · exact base_row_1_5
    · exact base_row_1_6
    · exact base_row_1_7
    · exact base_row_1_8
    · exact base_row_1_9
    · exact base_row_1_10
    · exact base_row_1_11
    · exact base_row_1_12
    · exact base_row_1_13
    · exact base_row_1_14
    · exact base_row_1_15
    · exact base_row_1_16
    · exact base_row_1_17
    · exact base_row_1_18
  exact base_line_sound 1 p h f t (by omega) (by omega)

#print axioms base_slice_1
end X07AdaptiveZeros.CoupledRank
