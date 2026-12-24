import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem base_row_6_0 : baseLineCheck 6 0=true := by
  decide +kernel

private theorem base_row_6_1 : baseLineCheck 6 1=true := by
  decide +kernel

private theorem base_row_6_2 : baseLineCheck 6 2=true := by
  decide +kernel

private theorem base_row_6_3 : baseLineCheck 6 3=true := by
  decide +kernel

private theorem base_row_6_4 : baseLineCheck 6 4=true := by
  decide +kernel

private theorem base_row_6_5 : baseLineCheck 6 5=true := by
  decide +kernel

private theorem base_row_6_6 : baseLineCheck 6 6=true := by
  decide +kernel

private theorem base_row_6_7 : baseLineCheck 6 7=true := by
  decide +kernel

private theorem base_row_6_8 : baseLineCheck 6 8=true := by
  decide +kernel

private theorem base_row_6_9 : baseLineCheck 6 9=true := by
  decide +kernel

private theorem base_row_6_10 : baseLineCheck 6 10=true := by
  decide +kernel

private theorem base_row_6_11 : baseLineCheck 6 11=true := by
  decide +kernel

private theorem base_row_6_12 : baseLineCheck 6 12=true := by
  decide +kernel

private theorem base_row_6_13 : baseLineCheck 6 13=true := by
  decide +kernel

private theorem base_row_6_14 : baseLineCheck 6 14=true := by
  decide +kernel

private theorem base_row_6_15 : baseLineCheck 6 15=true := by
  decide +kernel

private theorem base_row_6_16 : baseLineCheck 6 16=true := by
  decide +kernel

private theorem base_row_6_17 : baseLineCheck 6 17=true := by
  decide +kernel

private theorem base_row_6_18 : baseLineCheck 6 18=true := by
  decide +kernel

theorem base_slice_6 (p f t : Nat) (hp : p≤18) (hf : f≤18) (ht : t≤18) :
    BaseAt 6 p f t := by
  have h : baseLineCheck 6 p=true := by
    have hi : p∈List.range 19 := List.mem_range.mpr (by omega)
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact base_row_6_0
    · exact base_row_6_1
    · exact base_row_6_2
    · exact base_row_6_3
    · exact base_row_6_4
    · exact base_row_6_5
    · exact base_row_6_6
    · exact base_row_6_7
    · exact base_row_6_8
    · exact base_row_6_9
    · exact base_row_6_10
    · exact base_row_6_11
    · exact base_row_6_12
    · exact base_row_6_13
    · exact base_row_6_14
    · exact base_row_6_15
    · exact base_row_6_16
    · exact base_row_6_17
    · exact base_row_6_18
  exact base_line_sound 6 p h f t (by omega) (by omega)

#print axioms base_slice_6
end X07AdaptiveZeros.CoupledRank
