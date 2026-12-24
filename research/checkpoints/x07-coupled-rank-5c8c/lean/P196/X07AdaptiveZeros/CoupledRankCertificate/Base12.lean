import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem base_row_12_0 : baseLineCheck 12 0=true := by
  decide +kernel

private theorem base_row_12_1 : baseLineCheck 12 1=true := by
  decide +kernel

private theorem base_row_12_2 : baseLineCheck 12 2=true := by
  decide +kernel

private theorem base_row_12_3 : baseLineCheck 12 3=true := by
  decide +kernel

private theorem base_row_12_4 : baseLineCheck 12 4=true := by
  decide +kernel

private theorem base_row_12_5 : baseLineCheck 12 5=true := by
  decide +kernel

private theorem base_row_12_6 : baseLineCheck 12 6=true := by
  decide +kernel

private theorem base_row_12_7 : baseLineCheck 12 7=true := by
  decide +kernel

private theorem base_row_12_8 : baseLineCheck 12 8=true := by
  decide +kernel

private theorem base_row_12_9 : baseLineCheck 12 9=true := by
  decide +kernel

private theorem base_row_12_10 : baseLineCheck 12 10=true := by
  decide +kernel

private theorem base_row_12_11 : baseLineCheck 12 11=true := by
  decide +kernel

private theorem base_row_12_12 : baseLineCheck 12 12=true := by
  decide +kernel

private theorem base_row_12_13 : baseLineCheck 12 13=true := by
  decide +kernel

private theorem base_row_12_14 : baseLineCheck 12 14=true := by
  decide +kernel

private theorem base_row_12_15 : baseLineCheck 12 15=true := by
  decide +kernel

private theorem base_row_12_16 : baseLineCheck 12 16=true := by
  decide +kernel

private theorem base_row_12_17 : baseLineCheck 12 17=true := by
  decide +kernel

private theorem base_row_12_18 : baseLineCheck 12 18=true := by
  decide +kernel

theorem base_slice_12 (p f t : Nat) (hp : p≤18) (hf : f≤18) (ht : t≤18) :
    BaseAt 12 p f t := by
  have h : baseLineCheck 12 p=true := by
    have hi : p∈List.range 19 := List.mem_range.mpr (by omega)
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact base_row_12_0
    · exact base_row_12_1
    · exact base_row_12_2
    · exact base_row_12_3
    · exact base_row_12_4
    · exact base_row_12_5
    · exact base_row_12_6
    · exact base_row_12_7
    · exact base_row_12_8
    · exact base_row_12_9
    · exact base_row_12_10
    · exact base_row_12_11
    · exact base_row_12_12
    · exact base_row_12_13
    · exact base_row_12_14
    · exact base_row_12_15
    · exact base_row_12_16
    · exact base_row_12_17
    · exact base_row_12_18
  exact base_line_sound 12 p h f t (by omega) (by omega)

#print axioms base_slice_12
end X07AdaptiveZeros.CoupledRank
