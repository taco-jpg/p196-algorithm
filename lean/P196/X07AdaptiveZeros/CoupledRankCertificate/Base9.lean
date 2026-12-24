import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem base_row_9_0 : baseLineCheck 9 0=true := by
  decide +kernel

private theorem base_row_9_1 : baseLineCheck 9 1=true := by
  decide +kernel

private theorem base_row_9_2 : baseLineCheck 9 2=true := by
  decide +kernel

private theorem base_row_9_3 : baseLineCheck 9 3=true := by
  decide +kernel

private theorem base_row_9_4 : baseLineCheck 9 4=true := by
  decide +kernel

private theorem base_row_9_5 : baseLineCheck 9 5=true := by
  decide +kernel

private theorem base_row_9_6 : baseLineCheck 9 6=true := by
  decide +kernel

private theorem base_row_9_7 : baseLineCheck 9 7=true := by
  decide +kernel

private theorem base_row_9_8 : baseLineCheck 9 8=true := by
  decide +kernel

private theorem base_row_9_9 : baseLineCheck 9 9=true := by
  decide +kernel

private theorem base_row_9_10 : baseLineCheck 9 10=true := by
  decide +kernel

private theorem base_row_9_11 : baseLineCheck 9 11=true := by
  decide +kernel

private theorem base_row_9_12 : baseLineCheck 9 12=true := by
  decide +kernel

private theorem base_row_9_13 : baseLineCheck 9 13=true := by
  decide +kernel

private theorem base_row_9_14 : baseLineCheck 9 14=true := by
  decide +kernel

private theorem base_row_9_15 : baseLineCheck 9 15=true := by
  decide +kernel

private theorem base_row_9_16 : baseLineCheck 9 16=true := by
  decide +kernel

private theorem base_row_9_17 : baseLineCheck 9 17=true := by
  decide +kernel

private theorem base_row_9_18 : baseLineCheck 9 18=true := by
  decide +kernel

theorem base_slice_9 (p f t : Nat) (hp : p≤18) (hf : f≤18) (ht : t≤18) :
    BaseAt 9 p f t := by
  have h : baseLineCheck 9 p=true := by
    have hi : p∈List.range 19 := List.mem_range.mpr (by omega)
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact base_row_9_0
    · exact base_row_9_1
    · exact base_row_9_2
    · exact base_row_9_3
    · exact base_row_9_4
    · exact base_row_9_5
    · exact base_row_9_6
    · exact base_row_9_7
    · exact base_row_9_8
    · exact base_row_9_9
    · exact base_row_9_10
    · exact base_row_9_11
    · exact base_row_9_12
    · exact base_row_9_13
    · exact base_row_9_14
    · exact base_row_9_15
    · exact base_row_9_16
    · exact base_row_9_17
    · exact base_row_9_18
  exact base_line_sound 9 p h f t (by omega) (by omega)

#print axioms base_slice_9
end X07AdaptiveZeros.CoupledRank
