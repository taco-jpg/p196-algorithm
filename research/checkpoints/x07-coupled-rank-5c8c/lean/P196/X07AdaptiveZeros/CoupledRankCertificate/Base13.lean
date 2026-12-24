import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem base_row_13_0 : baseLineCheck 13 0=true := by
  decide +kernel

private theorem base_row_13_1 : baseLineCheck 13 1=true := by
  decide +kernel

private theorem base_row_13_2 : baseLineCheck 13 2=true := by
  decide +kernel

private theorem base_row_13_3 : baseLineCheck 13 3=true := by
  decide +kernel

private theorem base_row_13_4 : baseLineCheck 13 4=true := by
  decide +kernel

private theorem base_row_13_5 : baseLineCheck 13 5=true := by
  decide +kernel

private theorem base_row_13_6 : baseLineCheck 13 6=true := by
  decide +kernel

private theorem base_row_13_7 : baseLineCheck 13 7=true := by
  decide +kernel

private theorem base_row_13_8 : baseLineCheck 13 8=true := by
  decide +kernel

private theorem base_row_13_9 : baseLineCheck 13 9=true := by
  decide +kernel

private theorem base_row_13_10 : baseLineCheck 13 10=true := by
  decide +kernel

private theorem base_row_13_11 : baseLineCheck 13 11=true := by
  decide +kernel

private theorem base_row_13_12 : baseLineCheck 13 12=true := by
  decide +kernel

private theorem base_row_13_13 : baseLineCheck 13 13=true := by
  decide +kernel

private theorem base_row_13_14 : baseLineCheck 13 14=true := by
  decide +kernel

private theorem base_row_13_15 : baseLineCheck 13 15=true := by
  decide +kernel

private theorem base_row_13_16 : baseLineCheck 13 16=true := by
  decide +kernel

private theorem base_row_13_17 : baseLineCheck 13 17=true := by
  decide +kernel

private theorem base_row_13_18 : baseLineCheck 13 18=true := by
  decide +kernel

theorem base_slice_13 (p f t : Nat) (hp : p≤18) (hf : f≤18) (ht : t≤18) :
    BaseAt 13 p f t := by
  have h : baseLineCheck 13 p=true := by
    have hi : p∈List.range 19 := List.mem_range.mpr (by omega)
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact base_row_13_0
    · exact base_row_13_1
    · exact base_row_13_2
    · exact base_row_13_3
    · exact base_row_13_4
    · exact base_row_13_5
    · exact base_row_13_6
    · exact base_row_13_7
    · exact base_row_13_8
    · exact base_row_13_9
    · exact base_row_13_10
    · exact base_row_13_11
    · exact base_row_13_12
    · exact base_row_13_13
    · exact base_row_13_14
    · exact base_row_13_15
    · exact base_row_13_16
    · exact base_row_13_17
    · exact base_row_13_18
  exact base_line_sound 13 p h f t (by omega) (by omega)

#print axioms base_slice_13
end X07AdaptiveZeros.CoupledRank
