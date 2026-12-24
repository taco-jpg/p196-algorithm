import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem base_row_8_0 : baseLineCheck 8 0=true := by
  decide +kernel

private theorem base_row_8_1 : baseLineCheck 8 1=true := by
  decide +kernel

private theorem base_row_8_2 : baseLineCheck 8 2=true := by
  decide +kernel

private theorem base_row_8_3 : baseLineCheck 8 3=true := by
  decide +kernel

private theorem base_row_8_4 : baseLineCheck 8 4=true := by
  decide +kernel

private theorem base_row_8_5 : baseLineCheck 8 5=true := by
  decide +kernel

private theorem base_row_8_6 : baseLineCheck 8 6=true := by
  decide +kernel

private theorem base_row_8_7 : baseLineCheck 8 7=true := by
  decide +kernel

private theorem base_row_8_8 : baseLineCheck 8 8=true := by
  decide +kernel

private theorem base_row_8_9 : baseLineCheck 8 9=true := by
  decide +kernel

private theorem base_row_8_10 : baseLineCheck 8 10=true := by
  decide +kernel

private theorem base_row_8_11 : baseLineCheck 8 11=true := by
  decide +kernel

private theorem base_row_8_12 : baseLineCheck 8 12=true := by
  decide +kernel

private theorem base_row_8_13 : baseLineCheck 8 13=true := by
  decide +kernel

private theorem base_row_8_14 : baseLineCheck 8 14=true := by
  decide +kernel

private theorem base_row_8_15 : baseLineCheck 8 15=true := by
  decide +kernel

private theorem base_row_8_16 : baseLineCheck 8 16=true := by
  decide +kernel

private theorem base_row_8_17 : baseLineCheck 8 17=true := by
  decide +kernel

private theorem base_row_8_18 : baseLineCheck 8 18=true := by
  decide +kernel

theorem base_slice_8 (p f t : Nat) (hp : p≤18) (hf : f≤18) (ht : t≤18) :
    BaseAt 8 p f t := by
  have h : baseLineCheck 8 p=true := by
    have hi : p∈List.range 19 := List.mem_range.mpr (by omega)
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact base_row_8_0
    · exact base_row_8_1
    · exact base_row_8_2
    · exact base_row_8_3
    · exact base_row_8_4
    · exact base_row_8_5
    · exact base_row_8_6
    · exact base_row_8_7
    · exact base_row_8_8
    · exact base_row_8_9
    · exact base_row_8_10
    · exact base_row_8_11
    · exact base_row_8_12
    · exact base_row_8_13
    · exact base_row_8_14
    · exact base_row_8_15
    · exact base_row_8_16
    · exact base_row_8_17
    · exact base_row_8_18
  exact base_line_sound 8 p h f t (by omega) (by omega)

#print axioms base_slice_8
end X07AdaptiveZeros.CoupledRank
