import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem base_row_11_0 : baseLineCheck 11 0=true := by
  decide +kernel

private theorem base_row_11_1 : baseLineCheck 11 1=true := by
  decide +kernel

private theorem base_row_11_2 : baseLineCheck 11 2=true := by
  decide +kernel

private theorem base_row_11_3 : baseLineCheck 11 3=true := by
  decide +kernel

private theorem base_row_11_4 : baseLineCheck 11 4=true := by
  decide +kernel

private theorem base_row_11_5 : baseLineCheck 11 5=true := by
  decide +kernel

private theorem base_row_11_6 : baseLineCheck 11 6=true := by
  decide +kernel

private theorem base_row_11_7 : baseLineCheck 11 7=true := by
  decide +kernel

private theorem base_row_11_8 : baseLineCheck 11 8=true := by
  decide +kernel

private theorem base_row_11_9 : baseLineCheck 11 9=true := by
  decide +kernel

private theorem base_row_11_10 : baseLineCheck 11 10=true := by
  decide +kernel

private theorem base_row_11_11 : baseLineCheck 11 11=true := by
  decide +kernel

private theorem base_row_11_12 : baseLineCheck 11 12=true := by
  decide +kernel

private theorem base_row_11_13 : baseLineCheck 11 13=true := by
  decide +kernel

private theorem base_row_11_14 : baseLineCheck 11 14=true := by
  decide +kernel

private theorem base_row_11_15 : baseLineCheck 11 15=true := by
  decide +kernel

private theorem base_row_11_16 : baseLineCheck 11 16=true := by
  decide +kernel

private theorem base_row_11_17 : baseLineCheck 11 17=true := by
  decide +kernel

private theorem base_row_11_18 : baseLineCheck 11 18=true := by
  decide +kernel

theorem base_slice_11 (p f t : Nat) (hp : p≤18) (hf : f≤18) (ht : t≤18) :
    BaseAt 11 p f t := by
  have h : baseLineCheck 11 p=true := by
    have hi : p∈List.range 19 := List.mem_range.mpr (by omega)
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact base_row_11_0
    · exact base_row_11_1
    · exact base_row_11_2
    · exact base_row_11_3
    · exact base_row_11_4
    · exact base_row_11_5
    · exact base_row_11_6
    · exact base_row_11_7
    · exact base_row_11_8
    · exact base_row_11_9
    · exact base_row_11_10
    · exact base_row_11_11
    · exact base_row_11_12
    · exact base_row_11_13
    · exact base_row_11_14
    · exact base_row_11_15
    · exact base_row_11_16
    · exact base_row_11_17
    · exact base_row_11_18
  exact base_line_sound 11 p h f t (by omega) (by omega)

#print axioms base_slice_11
end X07AdaptiveZeros.CoupledRank
