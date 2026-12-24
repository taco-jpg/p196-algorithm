import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem base_row_18_0 : baseLineCheck 18 0=true := by
  decide +kernel

private theorem base_row_18_1 : baseLineCheck 18 1=true := by
  decide +kernel

private theorem base_row_18_2 : baseLineCheck 18 2=true := by
  decide +kernel

private theorem base_row_18_3 : baseLineCheck 18 3=true := by
  decide +kernel

private theorem base_row_18_4 : baseLineCheck 18 4=true := by
  decide +kernel

private theorem base_row_18_5 : baseLineCheck 18 5=true := by
  decide +kernel

private theorem base_row_18_6 : baseLineCheck 18 6=true := by
  decide +kernel

private theorem base_row_18_7 : baseLineCheck 18 7=true := by
  decide +kernel

private theorem base_row_18_8 : baseLineCheck 18 8=true := by
  decide +kernel

private theorem base_row_18_9 : baseLineCheck 18 9=true := by
  decide +kernel

private theorem base_row_18_10 : baseLineCheck 18 10=true := by
  decide +kernel

private theorem base_row_18_11 : baseLineCheck 18 11=true := by
  decide +kernel

private theorem base_row_18_12 : baseLineCheck 18 12=true := by
  decide +kernel

private theorem base_row_18_13 : baseLineCheck 18 13=true := by
  decide +kernel

private theorem base_row_18_14 : baseLineCheck 18 14=true := by
  decide +kernel

private theorem base_row_18_15 : baseLineCheck 18 15=true := by
  decide +kernel

private theorem base_row_18_16 : baseLineCheck 18 16=true := by
  decide +kernel

private theorem base_row_18_17 : baseLineCheck 18 17=true := by
  decide +kernel

private theorem base_row_18_18 : baseLineCheck 18 18=true := by
  decide +kernel

theorem base_slice_18 (p f t : Nat) (hp : p≤18) (hf : f≤18) (ht : t≤18) :
    BaseAt 18 p f t := by
  have h : baseLineCheck 18 p=true := by
    have hi : p∈List.range 19 := List.mem_range.mpr (by omega)
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact base_row_18_0
    · exact base_row_18_1
    · exact base_row_18_2
    · exact base_row_18_3
    · exact base_row_18_4
    · exact base_row_18_5
    · exact base_row_18_6
    · exact base_row_18_7
    · exact base_row_18_8
    · exact base_row_18_9
    · exact base_row_18_10
    · exact base_row_18_11
    · exact base_row_18_12
    · exact base_row_18_13
    · exact base_row_18_14
    · exact base_row_18_15
    · exact base_row_18_16
    · exact base_row_18_17
    · exact base_row_18_18
  exact base_line_sound 18 p h f t (by omega) (by omega)

#print axioms base_slice_18
end X07AdaptiveZeros.CoupledRank
