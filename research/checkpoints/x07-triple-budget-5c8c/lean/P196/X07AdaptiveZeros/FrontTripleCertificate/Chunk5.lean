import P196.X07AdaptiveZeros.FrontTripleChecks

/-! Complete slice assembled from small ordinary-kernel Boolean rows. -/
namespace X07AdaptiveZeros
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem checked_row_16_0 : frontTripleCheckRow 16 0=true := by
  decide +kernel

private theorem checked_row_16_1 : frontTripleCheckRow 16 1=true := by
  decide +kernel

private theorem checked_row_16_2 : frontTripleCheckRow 16 2=true := by
  decide +kernel

private theorem checked_row_16_3 : frontTripleCheckRow 16 3=true := by
  decide +kernel

private theorem checked_row_16_4 : frontTripleCheckRow 16 4=true := by
  decide +kernel

private theorem checked_row_16_5 : frontTripleCheckRow 16 5=true := by
  decide +kernel

private theorem checked_row_16_6 : frontTripleCheckRow 16 6=true := by
  decide +kernel

private theorem checked_row_16_7 : frontTripleCheckRow 16 7=true := by
  decide +kernel

private theorem checked_row_16_8 : frontTripleCheckRow 16 8=true := by
  decide +kernel

private theorem checked_row_16_9 : frontTripleCheckRow 16 9=true := by
  decide +kernel

private theorem checked_row_16_10 : frontTripleCheckRow 16 10=true := by
  decide +kernel

private theorem checked_row_16_11 : frontTripleCheckRow 16 11=true := by
  decide +kernel

private theorem checked_row_16_12 : frontTripleCheckRow 16 12=true := by
  decide +kernel

private theorem checked_row_16_13 : frontTripleCheckRow 16 13=true := by
  decide +kernel

private theorem checked_row_16_14 : frontTripleCheckRow 16 14=true := by
  decide +kernel

private theorem checked_row_16_15 : frontTripleCheckRow 16 15=true := by
  decide +kernel

private theorem checked_row_16_16 : frontTripleCheckRow 16 16=true := by
  decide +kernel

private theorem checked_row_16_17 : frontTripleCheckRow 16 17=true := by
  decide +kernel

private theorem checked_row_16_18 : frontTripleCheckRow 16 18=true := by
  decide +kernel

theorem front_triple_budget_at_16 : FrontTripleBudgetAt 16 := by
  unfold FrontTripleBudgetAt
  intro p hp
  have h : frontTripleCheckRow 16 p=true := by
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact checked_row_16_0
    · exact checked_row_16_1
    · exact checked_row_16_2
    · exact checked_row_16_3
    · exact checked_row_16_4
    · exact checked_row_16_5
    · exact checked_row_16_6
    · exact checked_row_16_7
    · exact checked_row_16_8
    · exact checked_row_16_9
    · exact checked_row_16_10
    · exact checked_row_16_11
    · exact checked_row_16_12
    · exact checked_row_16_13
    · exact checked_row_16_14
    · exact checked_row_16_15
    · exact checked_row_16_16
    · exact checked_row_16_17
    · exact checked_row_16_18
  exact front_triple_check_row_sound 16 p h
#print axioms front_triple_budget_at_16

private theorem checked_row_17_0 : frontTripleCheckRow 17 0=true := by
  decide +kernel

private theorem checked_row_17_1 : frontTripleCheckRow 17 1=true := by
  decide +kernel

private theorem checked_row_17_2 : frontTripleCheckRow 17 2=true := by
  decide +kernel

private theorem checked_row_17_3 : frontTripleCheckRow 17 3=true := by
  decide +kernel

private theorem checked_row_17_4 : frontTripleCheckRow 17 4=true := by
  decide +kernel

private theorem checked_row_17_5 : frontTripleCheckRow 17 5=true := by
  decide +kernel

private theorem checked_row_17_6 : frontTripleCheckRow 17 6=true := by
  decide +kernel

private theorem checked_row_17_7 : frontTripleCheckRow 17 7=true := by
  decide +kernel

private theorem checked_row_17_8 : frontTripleCheckRow 17 8=true := by
  decide +kernel

private theorem checked_row_17_9 : frontTripleCheckRow 17 9=true := by
  decide +kernel

private theorem checked_row_17_10 : frontTripleCheckRow 17 10=true := by
  decide +kernel

private theorem checked_row_17_11 : frontTripleCheckRow 17 11=true := by
  decide +kernel

private theorem checked_row_17_12 : frontTripleCheckRow 17 12=true := by
  decide +kernel

private theorem checked_row_17_13 : frontTripleCheckRow 17 13=true := by
  decide +kernel

private theorem checked_row_17_14 : frontTripleCheckRow 17 14=true := by
  decide +kernel

private theorem checked_row_17_15 : frontTripleCheckRow 17 15=true := by
  decide +kernel

private theorem checked_row_17_16 : frontTripleCheckRow 17 16=true := by
  decide +kernel

private theorem checked_row_17_17 : frontTripleCheckRow 17 17=true := by
  decide +kernel

private theorem checked_row_17_18 : frontTripleCheckRow 17 18=true := by
  decide +kernel

theorem front_triple_budget_at_17 : FrontTripleBudgetAt 17 := by
  unfold FrontTripleBudgetAt
  intro p hp
  have h : frontTripleCheckRow 17 p=true := by
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact checked_row_17_0
    · exact checked_row_17_1
    · exact checked_row_17_2
    · exact checked_row_17_3
    · exact checked_row_17_4
    · exact checked_row_17_5
    · exact checked_row_17_6
    · exact checked_row_17_7
    · exact checked_row_17_8
    · exact checked_row_17_9
    · exact checked_row_17_10
    · exact checked_row_17_11
    · exact checked_row_17_12
    · exact checked_row_17_13
    · exact checked_row_17_14
    · exact checked_row_17_15
    · exact checked_row_17_16
    · exact checked_row_17_17
    · exact checked_row_17_18
  exact front_triple_check_row_sound 17 p h
#print axioms front_triple_budget_at_17

private theorem checked_row_18_0 : frontTripleCheckRow 18 0=true := by
  decide +kernel

private theorem checked_row_18_1 : frontTripleCheckRow 18 1=true := by
  decide +kernel

private theorem checked_row_18_2 : frontTripleCheckRow 18 2=true := by
  decide +kernel

private theorem checked_row_18_3 : frontTripleCheckRow 18 3=true := by
  decide +kernel

private theorem checked_row_18_4 : frontTripleCheckRow 18 4=true := by
  decide +kernel

private theorem checked_row_18_5 : frontTripleCheckRow 18 5=true := by
  decide +kernel

private theorem checked_row_18_6 : frontTripleCheckRow 18 6=true := by
  decide +kernel

private theorem checked_row_18_7 : frontTripleCheckRow 18 7=true := by
  decide +kernel

private theorem checked_row_18_8 : frontTripleCheckRow 18 8=true := by
  decide +kernel

private theorem checked_row_18_9 : frontTripleCheckRow 18 9=true := by
  decide +kernel

private theorem checked_row_18_10 : frontTripleCheckRow 18 10=true := by
  decide +kernel

private theorem checked_row_18_11 : frontTripleCheckRow 18 11=true := by
  decide +kernel

private theorem checked_row_18_12 : frontTripleCheckRow 18 12=true := by
  decide +kernel

private theorem checked_row_18_13 : frontTripleCheckRow 18 13=true := by
  decide +kernel

private theorem checked_row_18_14 : frontTripleCheckRow 18 14=true := by
  decide +kernel

private theorem checked_row_18_15 : frontTripleCheckRow 18 15=true := by
  decide +kernel

private theorem checked_row_18_16 : frontTripleCheckRow 18 16=true := by
  decide +kernel

private theorem checked_row_18_17 : frontTripleCheckRow 18 17=true := by
  decide +kernel

private theorem checked_row_18_18 : frontTripleCheckRow 18 18=true := by
  decide +kernel

theorem front_triple_budget_at_18 : FrontTripleBudgetAt 18 := by
  unfold FrontTripleBudgetAt
  intro p hp
  have h : frontTripleCheckRow 18 p=true := by
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact checked_row_18_0
    · exact checked_row_18_1
    · exact checked_row_18_2
    · exact checked_row_18_3
    · exact checked_row_18_4
    · exact checked_row_18_5
    · exact checked_row_18_6
    · exact checked_row_18_7
    · exact checked_row_18_8
    · exact checked_row_18_9
    · exact checked_row_18_10
    · exact checked_row_18_11
    · exact checked_row_18_12
    · exact checked_row_18_13
    · exact checked_row_18_14
    · exact checked_row_18_15
    · exact checked_row_18_16
    · exact checked_row_18_17
    · exact checked_row_18_18
  exact front_triple_check_row_sound 18 p h
#print axioms front_triple_budget_at_18

end X07AdaptiveZeros
