import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem base_row_2_0 : baseLineCheck 2 0=true := by
  decide +kernel

private theorem base_row_2_1 : baseLineCheck 2 1=true := by
  decide +kernel

private theorem base_row_2_2 : baseLineCheck 2 2=true := by
  decide +kernel

private theorem base_row_2_3 : baseLineCheck 2 3=true := by
  decide +kernel

private theorem base_row_2_4 : baseLineCheck 2 4=true := by
  decide +kernel

private theorem base_row_2_5 : baseLineCheck 2 5=true := by
  decide +kernel

private theorem base_row_2_6 : baseLineCheck 2 6=true := by
  decide +kernel

private theorem base_row_2_7 : baseLineCheck 2 7=true := by
  decide +kernel

private theorem base_row_2_8 : baseLineCheck 2 8=true := by
  decide +kernel

private theorem base_row_2_9 : baseLineCheck 2 9=true := by
  decide +kernel

private theorem base_row_2_10 : baseLineCheck 2 10=true := by
  decide +kernel

private theorem base_row_2_11 : baseLineCheck 2 11=true := by
  decide +kernel

private theorem base_row_2_12 : baseLineCheck 2 12=true := by
  decide +kernel

private theorem base_row_2_13 : baseLineCheck 2 13=true := by
  decide +kernel

private theorem base_row_2_14 : baseLineCheck 2 14=true := by
  decide +kernel

private theorem base_row_2_15 : baseLineCheck 2 15=true := by
  decide +kernel

private theorem base_row_2_16 : baseLineCheck 2 16=true := by
  decide +kernel

private theorem base_row_2_17 : baseLineCheck 2 17=true := by
  decide +kernel

private theorem base_row_2_18 : baseLineCheck 2 18=true := by
  decide +kernel

theorem base_slice_2 (p f t : Nat) (hp : p≤18) (hf : f≤18) (ht : t≤18) :
    BaseAt 2 p f t := by
  have h : baseLineCheck 2 p=true := by
    have hi : p∈List.range 19 := List.mem_range.mpr (by omega)
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact base_row_2_0
    · exact base_row_2_1
    · exact base_row_2_2
    · exact base_row_2_3
    · exact base_row_2_4
    · exact base_row_2_5
    · exact base_row_2_6
    · exact base_row_2_7
    · exact base_row_2_8
    · exact base_row_2_9
    · exact base_row_2_10
    · exact base_row_2_11
    · exact base_row_2_12
    · exact base_row_2_13
    · exact base_row_2_14
    · exact base_row_2_15
    · exact base_row_2_16
    · exact base_row_2_17
    · exact base_row_2_18
  exact base_line_sound 2 p h f t (by omega) (by omega)

#print axioms base_slice_2
end X07AdaptiveZeros.CoupledRank
