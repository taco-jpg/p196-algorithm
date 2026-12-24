import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem base_row_14_0 : baseLineCheck 14 0=true := by
  decide +kernel

private theorem base_row_14_1 : baseLineCheck 14 1=true := by
  decide +kernel

private theorem base_row_14_2 : baseLineCheck 14 2=true := by
  decide +kernel

private theorem base_row_14_3 : baseLineCheck 14 3=true := by
  decide +kernel

private theorem base_row_14_4 : baseLineCheck 14 4=true := by
  decide +kernel

private theorem base_row_14_5 : baseLineCheck 14 5=true := by
  decide +kernel

private theorem base_row_14_6 : baseLineCheck 14 6=true := by
  decide +kernel

private theorem base_row_14_7 : baseLineCheck 14 7=true := by
  decide +kernel

private theorem base_row_14_8 : baseLineCheck 14 8=true := by
  decide +kernel

private theorem base_row_14_9 : baseLineCheck 14 9=true := by
  decide +kernel

private theorem base_row_14_10 : baseLineCheck 14 10=true := by
  decide +kernel

private theorem base_row_14_11 : baseLineCheck 14 11=true := by
  decide +kernel

private theorem base_row_14_12 : baseLineCheck 14 12=true := by
  decide +kernel

private theorem base_row_14_13 : baseLineCheck 14 13=true := by
  decide +kernel

private theorem base_row_14_14 : baseLineCheck 14 14=true := by
  decide +kernel

private theorem base_row_14_15 : baseLineCheck 14 15=true := by
  decide +kernel

private theorem base_row_14_16 : baseLineCheck 14 16=true := by
  decide +kernel

private theorem base_row_14_17 : baseLineCheck 14 17=true := by
  decide +kernel

private theorem base_row_14_18 : baseLineCheck 14 18=true := by
  decide +kernel

theorem base_slice_14 (p f t : Nat) (hp : p≤18) (hf : f≤18) (ht : t≤18) :
    BaseAt 14 p f t := by
  have h : baseLineCheck 14 p=true := by
    have hi : p∈List.range 19 := List.mem_range.mpr (by omega)
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact base_row_14_0
    · exact base_row_14_1
    · exact base_row_14_2
    · exact base_row_14_3
    · exact base_row_14_4
    · exact base_row_14_5
    · exact base_row_14_6
    · exact base_row_14_7
    · exact base_row_14_8
    · exact base_row_14_9
    · exact base_row_14_10
    · exact base_row_14_11
    · exact base_row_14_12
    · exact base_row_14_13
    · exact base_row_14_14
    · exact base_row_14_15
    · exact base_row_14_16
    · exact base_row_14_17
    · exact base_row_14_18
  exact base_line_sound 14 p h f t (by omega) (by omega)

#print axioms base_slice_14
end X07AdaptiveZeros.CoupledRank
