import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem base_row_16_0 : baseLineCheck 16 0=true := by
  decide +kernel

private theorem base_row_16_1 : baseLineCheck 16 1=true := by
  decide +kernel

private theorem base_row_16_2 : baseLineCheck 16 2=true := by
  decide +kernel

private theorem base_row_16_3 : baseLineCheck 16 3=true := by
  decide +kernel

private theorem base_row_16_4 : baseLineCheck 16 4=true := by
  decide +kernel

private theorem base_row_16_5 : baseLineCheck 16 5=true := by
  decide +kernel

private theorem base_row_16_6 : baseLineCheck 16 6=true := by
  decide +kernel

private theorem base_row_16_7 : baseLineCheck 16 7=true := by
  decide +kernel

private theorem base_row_16_8 : baseLineCheck 16 8=true := by
  decide +kernel

private theorem base_row_16_9 : baseLineCheck 16 9=true := by
  decide +kernel

private theorem base_row_16_10 : baseLineCheck 16 10=true := by
  decide +kernel

private theorem base_row_16_11 : baseLineCheck 16 11=true := by
  decide +kernel

private theorem base_row_16_12 : baseLineCheck 16 12=true := by
  decide +kernel

private theorem base_row_16_13 : baseLineCheck 16 13=true := by
  decide +kernel

private theorem base_row_16_14 : baseLineCheck 16 14=true := by
  decide +kernel

private theorem base_row_16_15 : baseLineCheck 16 15=true := by
  decide +kernel

private theorem base_row_16_16 : baseLineCheck 16 16=true := by
  decide +kernel

private theorem base_row_16_17 : baseLineCheck 16 17=true := by
  decide +kernel

private theorem base_row_16_18 : baseLineCheck 16 18=true := by
  decide +kernel

theorem base_slice_16 (p f t : Nat) (hp : p≤18) (hf : f≤18) (ht : t≤18) :
    BaseAt 16 p f t := by
  have h : baseLineCheck 16 p=true := by
    have hi : p∈List.range 19 := List.mem_range.mpr (by omega)
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact base_row_16_0
    · exact base_row_16_1
    · exact base_row_16_2
    · exact base_row_16_3
    · exact base_row_16_4
    · exact base_row_16_5
    · exact base_row_16_6
    · exact base_row_16_7
    · exact base_row_16_8
    · exact base_row_16_9
    · exact base_row_16_10
    · exact base_row_16_11
    · exact base_row_16_12
    · exact base_row_16_13
    · exact base_row_16_14
    · exact base_row_16_15
    · exact base_row_16_16
    · exact base_row_16_17
    · exact base_row_16_18
  exact base_line_sound 16 p h f t (by omega) (by omega)

#print axioms base_slice_16
end X07AdaptiveZeros.CoupledRank
