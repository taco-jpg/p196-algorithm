import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem base_row_17_0 : baseLineCheck 17 0=true := by
  decide +kernel

private theorem base_row_17_1 : baseLineCheck 17 1=true := by
  decide +kernel

private theorem base_row_17_2 : baseLineCheck 17 2=true := by
  decide +kernel

private theorem base_row_17_3 : baseLineCheck 17 3=true := by
  decide +kernel

private theorem base_row_17_4 : baseLineCheck 17 4=true := by
  decide +kernel

private theorem base_row_17_5 : baseLineCheck 17 5=true := by
  decide +kernel

private theorem base_row_17_6 : baseLineCheck 17 6=true := by
  decide +kernel

private theorem base_row_17_7 : baseLineCheck 17 7=true := by
  decide +kernel

private theorem base_row_17_8 : baseLineCheck 17 8=true := by
  decide +kernel

private theorem base_row_17_9 : baseLineCheck 17 9=true := by
  decide +kernel

private theorem base_row_17_10 : baseLineCheck 17 10=true := by
  decide +kernel

private theorem base_row_17_11 : baseLineCheck 17 11=true := by
  decide +kernel

private theorem base_row_17_12 : baseLineCheck 17 12=true := by
  decide +kernel

private theorem base_row_17_13 : baseLineCheck 17 13=true := by
  decide +kernel

private theorem base_row_17_14 : baseLineCheck 17 14=true := by
  decide +kernel

private theorem base_row_17_15 : baseLineCheck 17 15=true := by
  decide +kernel

private theorem base_row_17_16 : baseLineCheck 17 16=true := by
  decide +kernel

private theorem base_row_17_17 : baseLineCheck 17 17=true := by
  decide +kernel

private theorem base_row_17_18 : baseLineCheck 17 18=true := by
  decide +kernel

theorem base_slice_17 (p f t : Nat) (hp : p≤18) (hf : f≤18) (ht : t≤18) :
    BaseAt 17 p f t := by
  have h : baseLineCheck 17 p=true := by
    have hi : p∈List.range 19 := List.mem_range.mpr (by omega)
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact base_row_17_0
    · exact base_row_17_1
    · exact base_row_17_2
    · exact base_row_17_3
    · exact base_row_17_4
    · exact base_row_17_5
    · exact base_row_17_6
    · exact base_row_17_7
    · exact base_row_17_8
    · exact base_row_17_9
    · exact base_row_17_10
    · exact base_row_17_11
    · exact base_row_17_12
    · exact base_row_17_13
    · exact base_row_17_14
    · exact base_row_17_15
    · exact base_row_17_16
    · exact base_row_17_17
    · exact base_row_17_18
  exact base_line_sound 17 p h f t (by omega) (by omega)

#print axioms base_slice_17
end X07AdaptiveZeros.CoupledRank
