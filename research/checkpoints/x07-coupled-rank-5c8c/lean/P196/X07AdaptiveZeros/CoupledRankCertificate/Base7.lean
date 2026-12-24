import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem base_row_7_0 : baseLineCheck 7 0=true := by
  decide +kernel

private theorem base_row_7_1 : baseLineCheck 7 1=true := by
  decide +kernel

private theorem base_row_7_2 : baseLineCheck 7 2=true := by
  decide +kernel

private theorem base_row_7_3 : baseLineCheck 7 3=true := by
  decide +kernel

private theorem base_row_7_4 : baseLineCheck 7 4=true := by
  decide +kernel

private theorem base_row_7_5 : baseLineCheck 7 5=true := by
  decide +kernel

private theorem base_row_7_6 : baseLineCheck 7 6=true := by
  decide +kernel

private theorem base_row_7_7 : baseLineCheck 7 7=true := by
  decide +kernel

private theorem base_row_7_8 : baseLineCheck 7 8=true := by
  decide +kernel

private theorem base_row_7_9 : baseLineCheck 7 9=true := by
  decide +kernel

private theorem base_row_7_10 : baseLineCheck 7 10=true := by
  decide +kernel

private theorem base_row_7_11 : baseLineCheck 7 11=true := by
  decide +kernel

private theorem base_row_7_12 : baseLineCheck 7 12=true := by
  decide +kernel

private theorem base_row_7_13 : baseLineCheck 7 13=true := by
  decide +kernel

private theorem base_row_7_14 : baseLineCheck 7 14=true := by
  decide +kernel

private theorem base_row_7_15 : baseLineCheck 7 15=true := by
  decide +kernel

private theorem base_row_7_16 : baseLineCheck 7 16=true := by
  decide +kernel

private theorem base_row_7_17 : baseLineCheck 7 17=true := by
  decide +kernel

private theorem base_row_7_18 : baseLineCheck 7 18=true := by
  decide +kernel

theorem base_slice_7 (p f t : Nat) (hp : p≤18) (hf : f≤18) (ht : t≤18) :
    BaseAt 7 p f t := by
  have h : baseLineCheck 7 p=true := by
    have hi : p∈List.range 19 := List.mem_range.mpr (by omega)
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact base_row_7_0
    · exact base_row_7_1
    · exact base_row_7_2
    · exact base_row_7_3
    · exact base_row_7_4
    · exact base_row_7_5
    · exact base_row_7_6
    · exact base_row_7_7
    · exact base_row_7_8
    · exact base_row_7_9
    · exact base_row_7_10
    · exact base_row_7_11
    · exact base_row_7_12
    · exact base_row_7_13
    · exact base_row_7_14
    · exact base_row_7_15
    · exact base_row_7_16
    · exact base_row_7_17
    · exact base_row_7_18
  exact base_line_sound 7 p h f t (by omega) (by omega)

#print axioms base_slice_7
end X07AdaptiveZeros.CoupledRank
