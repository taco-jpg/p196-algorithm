import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem base_row_15_0 : baseLineCheck 15 0=true := by
  decide +kernel

private theorem base_row_15_1 : baseLineCheck 15 1=true := by
  decide +kernel

private theorem base_row_15_2 : baseLineCheck 15 2=true := by
  decide +kernel

private theorem base_row_15_3 : baseLineCheck 15 3=true := by
  decide +kernel

private theorem base_row_15_4 : baseLineCheck 15 4=true := by
  decide +kernel

private theorem base_row_15_5 : baseLineCheck 15 5=true := by
  decide +kernel

private theorem base_row_15_6 : baseLineCheck 15 6=true := by
  decide +kernel

private theorem base_row_15_7 : baseLineCheck 15 7=true := by
  decide +kernel

private theorem base_row_15_8 : baseLineCheck 15 8=true := by
  decide +kernel

private theorem base_row_15_9 : baseLineCheck 15 9=true := by
  decide +kernel

private theorem base_row_15_10 : baseLineCheck 15 10=true := by
  decide +kernel

private theorem base_row_15_11 : baseLineCheck 15 11=true := by
  decide +kernel

private theorem base_row_15_12 : baseLineCheck 15 12=true := by
  decide +kernel

private theorem base_row_15_13 : baseLineCheck 15 13=true := by
  decide +kernel

private theorem base_row_15_14 : baseLineCheck 15 14=true := by
  decide +kernel

private theorem base_row_15_15 : baseLineCheck 15 15=true := by
  decide +kernel

private theorem base_row_15_16 : baseLineCheck 15 16=true := by
  decide +kernel

private theorem base_row_15_17 : baseLineCheck 15 17=true := by
  decide +kernel

private theorem base_row_15_18 : baseLineCheck 15 18=true := by
  decide +kernel

theorem base_slice_15 (p f t : Nat) (hp : p≤18) (hf : f≤18) (ht : t≤18) :
    BaseAt 15 p f t := by
  have h : baseLineCheck 15 p=true := by
    have hi : p∈List.range 19 := List.mem_range.mpr (by omega)
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact base_row_15_0
    · exact base_row_15_1
    · exact base_row_15_2
    · exact base_row_15_3
    · exact base_row_15_4
    · exact base_row_15_5
    · exact base_row_15_6
    · exact base_row_15_7
    · exact base_row_15_8
    · exact base_row_15_9
    · exact base_row_15_10
    · exact base_row_15_11
    · exact base_row_15_12
    · exact base_row_15_13
    · exact base_row_15_14
    · exact base_row_15_15
    · exact base_row_15_16
    · exact base_row_15_17
    · exact base_row_15_18
  exact base_line_sound 15 p h f t (by omega) (by omega)

#print axioms base_slice_15
end X07AdaptiveZeros.CoupledRank
