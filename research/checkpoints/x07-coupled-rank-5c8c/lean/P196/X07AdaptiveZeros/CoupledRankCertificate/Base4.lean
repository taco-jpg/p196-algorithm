import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem base_row_4_0 : baseLineCheck 4 0=true := by
  decide +kernel

private theorem base_row_4_1 : baseLineCheck 4 1=true := by
  decide +kernel

private theorem base_row_4_2 : baseLineCheck 4 2=true := by
  decide +kernel

private theorem base_row_4_3 : baseLineCheck 4 3=true := by
  decide +kernel

private theorem base_row_4_4 : baseLineCheck 4 4=true := by
  decide +kernel

private theorem base_row_4_5 : baseLineCheck 4 5=true := by
  decide +kernel

private theorem base_row_4_6 : baseLineCheck 4 6=true := by
  decide +kernel

private theorem base_row_4_7 : baseLineCheck 4 7=true := by
  decide +kernel

private theorem base_row_4_8 : baseLineCheck 4 8=true := by
  decide +kernel

private theorem base_row_4_9 : baseLineCheck 4 9=true := by
  decide +kernel

private theorem base_row_4_10 : baseLineCheck 4 10=true := by
  decide +kernel

private theorem base_row_4_11 : baseLineCheck 4 11=true := by
  decide +kernel

private theorem base_row_4_12 : baseLineCheck 4 12=true := by
  decide +kernel

private theorem base_row_4_13 : baseLineCheck 4 13=true := by
  decide +kernel

private theorem base_row_4_14 : baseLineCheck 4 14=true := by
  decide +kernel

private theorem base_row_4_15 : baseLineCheck 4 15=true := by
  decide +kernel

private theorem base_row_4_16 : baseLineCheck 4 16=true := by
  decide +kernel

private theorem base_row_4_17 : baseLineCheck 4 17=true := by
  decide +kernel

private theorem base_row_4_18 : baseLineCheck 4 18=true := by
  decide +kernel

theorem base_slice_4 (p f t : Nat) (hp : p≤18) (hf : f≤18) (ht : t≤18) :
    BaseAt 4 p f t := by
  have h : baseLineCheck 4 p=true := by
    have hi : p∈List.range 19 := List.mem_range.mpr (by omega)
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact base_row_4_0
    · exact base_row_4_1
    · exact base_row_4_2
    · exact base_row_4_3
    · exact base_row_4_4
    · exact base_row_4_5
    · exact base_row_4_6
    · exact base_row_4_7
    · exact base_row_4_8
    · exact base_row_4_9
    · exact base_row_4_10
    · exact base_row_4_11
    · exact base_row_4_12
    · exact base_row_4_13
    · exact base_row_4_14
    · exact base_row_4_15
    · exact base_row_4_16
    · exact base_row_4_17
    · exact base_row_4_18
  exact base_line_sound 4 p h f t (by omega) (by omega)

#print axioms base_slice_4
end X07AdaptiveZeros.CoupledRank
