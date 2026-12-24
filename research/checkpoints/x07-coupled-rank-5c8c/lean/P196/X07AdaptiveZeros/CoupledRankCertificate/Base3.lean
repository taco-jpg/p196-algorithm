import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem base_row_3_0 : baseLineCheck 3 0=true := by
  decide +kernel

private theorem base_row_3_1 : baseLineCheck 3 1=true := by
  decide +kernel

private theorem base_row_3_2 : baseLineCheck 3 2=true := by
  decide +kernel

private theorem base_row_3_3 : baseLineCheck 3 3=true := by
  decide +kernel

private theorem base_row_3_4 : baseLineCheck 3 4=true := by
  decide +kernel

private theorem base_row_3_5 : baseLineCheck 3 5=true := by
  decide +kernel

private theorem base_row_3_6 : baseLineCheck 3 6=true := by
  decide +kernel

private theorem base_row_3_7 : baseLineCheck 3 7=true := by
  decide +kernel

private theorem base_row_3_8 : baseLineCheck 3 8=true := by
  decide +kernel

private theorem base_row_3_9 : baseLineCheck 3 9=true := by
  decide +kernel

private theorem base_row_3_10 : baseLineCheck 3 10=true := by
  decide +kernel

private theorem base_row_3_11 : baseLineCheck 3 11=true := by
  decide +kernel

private theorem base_row_3_12 : baseLineCheck 3 12=true := by
  decide +kernel

private theorem base_row_3_13 : baseLineCheck 3 13=true := by
  decide +kernel

private theorem base_row_3_14 : baseLineCheck 3 14=true := by
  decide +kernel

private theorem base_row_3_15 : baseLineCheck 3 15=true := by
  decide +kernel

private theorem base_row_3_16 : baseLineCheck 3 16=true := by
  decide +kernel

private theorem base_row_3_17 : baseLineCheck 3 17=true := by
  decide +kernel

private theorem base_row_3_18 : baseLineCheck 3 18=true := by
  decide +kernel

theorem base_slice_3 (p f t : Nat) (hp : p≤18) (hf : f≤18) (ht : t≤18) :
    BaseAt 3 p f t := by
  have h : baseLineCheck 3 p=true := by
    have hi : p∈List.range 19 := List.mem_range.mpr (by omega)
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact base_row_3_0
    · exact base_row_3_1
    · exact base_row_3_2
    · exact base_row_3_3
    · exact base_row_3_4
    · exact base_row_3_5
    · exact base_row_3_6
    · exact base_row_3_7
    · exact base_row_3_8
    · exact base_row_3_9
    · exact base_row_3_10
    · exact base_row_3_11
    · exact base_row_3_12
    · exact base_row_3_13
    · exact base_row_3_14
    · exact base_row_3_15
    · exact base_row_3_16
    · exact base_row_3_17
    · exact base_row_3_18
  exact base_line_sound 3 p h f t (by omega) (by omega)

#print axioms base_slice_3
end X07AdaptiveZeros.CoupledRank
