import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem base_row_10_0 : baseLineCheck 10 0=true := by
  decide +kernel

private theorem base_row_10_1 : baseLineCheck 10 1=true := by
  decide +kernel

private theorem base_row_10_2 : baseLineCheck 10 2=true := by
  decide +kernel

private theorem base_row_10_3 : baseLineCheck 10 3=true := by
  decide +kernel

private theorem base_row_10_4 : baseLineCheck 10 4=true := by
  decide +kernel

private theorem base_row_10_5 : baseLineCheck 10 5=true := by
  decide +kernel

private theorem base_row_10_6 : baseLineCheck 10 6=true := by
  decide +kernel

private theorem base_row_10_7 : baseLineCheck 10 7=true := by
  decide +kernel

private theorem base_row_10_8 : baseLineCheck 10 8=true := by
  decide +kernel

private theorem base_row_10_9 : baseLineCheck 10 9=true := by
  decide +kernel

private theorem base_row_10_10 : baseLineCheck 10 10=true := by
  decide +kernel

private theorem base_row_10_11 : baseLineCheck 10 11=true := by
  decide +kernel

private theorem base_row_10_12 : baseLineCheck 10 12=true := by
  decide +kernel

private theorem base_row_10_13 : baseLineCheck 10 13=true := by
  decide +kernel

private theorem base_row_10_14 : baseLineCheck 10 14=true := by
  decide +kernel

private theorem base_row_10_15 : baseLineCheck 10 15=true := by
  decide +kernel

private theorem base_row_10_16 : baseLineCheck 10 16=true := by
  decide +kernel

private theorem base_row_10_17 : baseLineCheck 10 17=true := by
  decide +kernel

private theorem base_row_10_18 : baseLineCheck 10 18=true := by
  decide +kernel

theorem base_slice_10 (p f t : Nat) (hp : p≤18) (hf : f≤18) (ht : t≤18) :
    BaseAt 10 p f t := by
  have h : baseLineCheck 10 p=true := by
    have hi : p∈List.range 19 := List.mem_range.mpr (by omega)
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact base_row_10_0
    · exact base_row_10_1
    · exact base_row_10_2
    · exact base_row_10_3
    · exact base_row_10_4
    · exact base_row_10_5
    · exact base_row_10_6
    · exact base_row_10_7
    · exact base_row_10_8
    · exact base_row_10_9
    · exact base_row_10_10
    · exact base_row_10_11
    · exact base_row_10_12
    · exact base_row_10_13
    · exact base_row_10_14
    · exact base_row_10_15
    · exact base_row_10_16
    · exact base_row_10_17
    · exact base_row_10_18
  exact base_line_sound 10 p h f t (by omega) (by omega)

#print axioms base_slice_10
end X07AdaptiveZeros.CoupledRank
