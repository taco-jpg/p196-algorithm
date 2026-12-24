import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem base_row_5_0 : baseLineCheck 5 0=true := by
  decide +kernel

private theorem base_row_5_1 : baseLineCheck 5 1=true := by
  decide +kernel

private theorem base_row_5_2 : baseLineCheck 5 2=true := by
  decide +kernel

private theorem base_row_5_3 : baseLineCheck 5 3=true := by
  decide +kernel

private theorem base_row_5_4 : baseLineCheck 5 4=true := by
  decide +kernel

private theorem base_row_5_5 : baseLineCheck 5 5=true := by
  decide +kernel

private theorem base_row_5_6 : baseLineCheck 5 6=true := by
  decide +kernel

private theorem base_row_5_7 : baseLineCheck 5 7=true := by
  decide +kernel

private theorem base_row_5_8 : baseLineCheck 5 8=true := by
  decide +kernel

private theorem base_row_5_9 : baseLineCheck 5 9=true := by
  decide +kernel

private theorem base_row_5_10 : baseLineCheck 5 10=true := by
  decide +kernel

private theorem base_row_5_11 : baseLineCheck 5 11=true := by
  decide +kernel

private theorem base_row_5_12 : baseLineCheck 5 12=true := by
  decide +kernel

private theorem base_row_5_13 : baseLineCheck 5 13=true := by
  decide +kernel

private theorem base_row_5_14 : baseLineCheck 5 14=true := by
  decide +kernel

private theorem base_row_5_15 : baseLineCheck 5 15=true := by
  decide +kernel

private theorem base_row_5_16 : baseLineCheck 5 16=true := by
  decide +kernel

private theorem base_row_5_17 : baseLineCheck 5 17=true := by
  decide +kernel

private theorem base_row_5_18 : baseLineCheck 5 18=true := by
  decide +kernel

theorem base_slice_5 (p f t : Nat) (hp : p≤18) (hf : f≤18) (ht : t≤18) :
    BaseAt 5 p f t := by
  have h : baseLineCheck 5 p=true := by
    have hi : p∈List.range 19 := List.mem_range.mpr (by omega)
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact base_row_5_0
    · exact base_row_5_1
    · exact base_row_5_2
    · exact base_row_5_3
    · exact base_row_5_4
    · exact base_row_5_5
    · exact base_row_5_6
    · exact base_row_5_7
    · exact base_row_5_8
    · exact base_row_5_9
    · exact base_row_5_10
    · exact base_row_5_11
    · exact base_row_5_12
    · exact base_row_5_13
    · exact base_row_5_14
    · exact base_row_5_15
    · exact base_row_5_16
    · exact base_row_5_17
    · exact base_row_5_18
  exact base_line_sound 5 p h f t (by omega) (by omega)

#print axioms base_slice_5
end X07AdaptiveZeros.CoupledRank
