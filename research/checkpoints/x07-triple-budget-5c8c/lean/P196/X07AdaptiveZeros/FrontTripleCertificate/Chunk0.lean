import P196.X07AdaptiveZeros.FrontTripleChecks

/-! Complete slice assembled from small ordinary-kernel Boolean rows. -/
namespace X07AdaptiveZeros
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem checked_row_1_0 : frontTripleCheckRow 1 0=true := by
  decide +kernel

private theorem checked_row_1_1 : frontTripleCheckRow 1 1=true := by
  decide +kernel

private theorem checked_row_1_2 : frontTripleCheckRow 1 2=true := by
  decide +kernel

private theorem checked_row_1_3 : frontTripleCheckRow 1 3=true := by
  decide +kernel

private theorem checked_row_1_4 : frontTripleCheckRow 1 4=true := by
  decide +kernel

private theorem checked_row_1_5 : frontTripleCheckRow 1 5=true := by
  decide +kernel

private theorem checked_row_1_6 : frontTripleCheckRow 1 6=true := by
  decide +kernel

private theorem checked_row_1_7 : frontTripleCheckRow 1 7=true := by
  decide +kernel

private theorem checked_row_1_8 : frontTripleCheckRow 1 8=true := by
  decide +kernel

private theorem checked_row_1_9 : frontTripleCheckRow 1 9=true := by
  decide +kernel

private theorem checked_row_1_10 : frontTripleCheckRow 1 10=true := by
  decide +kernel

private theorem checked_row_1_11 : frontTripleCheckRow 1 11=true := by
  decide +kernel

private theorem checked_row_1_12 : frontTripleCheckRow 1 12=true := by
  decide +kernel

private theorem checked_row_1_13 : frontTripleCheckRow 1 13=true := by
  decide +kernel

private theorem checked_row_1_14 : frontTripleCheckRow 1 14=true := by
  decide +kernel

private theorem checked_row_1_15 : frontTripleCheckRow 1 15=true := by
  decide +kernel

private theorem checked_row_1_16 : frontTripleCheckRow 1 16=true := by
  decide +kernel

private theorem checked_row_1_17 : frontTripleCheckRow 1 17=true := by
  decide +kernel

private theorem checked_row_1_18 : frontTripleCheckRow 1 18=true := by
  decide +kernel

theorem front_triple_budget_at_1 : FrontTripleBudgetAt 1 := by
  unfold FrontTripleBudgetAt
  intro p hp
  have h : frontTripleCheckRow 1 p=true := by
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact checked_row_1_0
    · exact checked_row_1_1
    · exact checked_row_1_2
    · exact checked_row_1_3
    · exact checked_row_1_4
    · exact checked_row_1_5
    · exact checked_row_1_6
    · exact checked_row_1_7
    · exact checked_row_1_8
    · exact checked_row_1_9
    · exact checked_row_1_10
    · exact checked_row_1_11
    · exact checked_row_1_12
    · exact checked_row_1_13
    · exact checked_row_1_14
    · exact checked_row_1_15
    · exact checked_row_1_16
    · exact checked_row_1_17
    · exact checked_row_1_18
  exact front_triple_check_row_sound 1 p h
#print axioms front_triple_budget_at_1

private theorem checked_row_2_0 : frontTripleCheckRow 2 0=true := by
  decide +kernel

private theorem checked_row_2_1 : frontTripleCheckRow 2 1=true := by
  decide +kernel

private theorem checked_row_2_2 : frontTripleCheckRow 2 2=true := by
  decide +kernel

private theorem checked_row_2_3 : frontTripleCheckRow 2 3=true := by
  decide +kernel

private theorem checked_row_2_4 : frontTripleCheckRow 2 4=true := by
  decide +kernel

private theorem checked_row_2_5 : frontTripleCheckRow 2 5=true := by
  decide +kernel

private theorem checked_row_2_6 : frontTripleCheckRow 2 6=true := by
  decide +kernel

private theorem checked_row_2_7 : frontTripleCheckRow 2 7=true := by
  decide +kernel

private theorem checked_row_2_8 : frontTripleCheckRow 2 8=true := by
  decide +kernel

private theorem checked_row_2_9 : frontTripleCheckRow 2 9=true := by
  decide +kernel

private theorem checked_row_2_10 : frontTripleCheckRow 2 10=true := by
  decide +kernel

private theorem checked_row_2_11 : frontTripleCheckRow 2 11=true := by
  decide +kernel

private theorem checked_row_2_12 : frontTripleCheckRow 2 12=true := by
  decide +kernel

private theorem checked_row_2_13 : frontTripleCheckRow 2 13=true := by
  decide +kernel

private theorem checked_row_2_14 : frontTripleCheckRow 2 14=true := by
  decide +kernel

private theorem checked_row_2_15 : frontTripleCheckRow 2 15=true := by
  decide +kernel

private theorem checked_row_2_16 : frontTripleCheckRow 2 16=true := by
  decide +kernel

private theorem checked_row_2_17 : frontTripleCheckRow 2 17=true := by
  decide +kernel

private theorem checked_row_2_18 : frontTripleCheckRow 2 18=true := by
  decide +kernel

theorem front_triple_budget_at_2 : FrontTripleBudgetAt 2 := by
  unfold FrontTripleBudgetAt
  intro p hp
  have h : frontTripleCheckRow 2 p=true := by
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact checked_row_2_0
    · exact checked_row_2_1
    · exact checked_row_2_2
    · exact checked_row_2_3
    · exact checked_row_2_4
    · exact checked_row_2_5
    · exact checked_row_2_6
    · exact checked_row_2_7
    · exact checked_row_2_8
    · exact checked_row_2_9
    · exact checked_row_2_10
    · exact checked_row_2_11
    · exact checked_row_2_12
    · exact checked_row_2_13
    · exact checked_row_2_14
    · exact checked_row_2_15
    · exact checked_row_2_16
    · exact checked_row_2_17
    · exact checked_row_2_18
  exact front_triple_check_row_sound 2 p h
#print axioms front_triple_budget_at_2

private theorem checked_row_3_0 : frontTripleCheckRow 3 0=true := by
  decide +kernel

private theorem checked_row_3_1 : frontTripleCheckRow 3 1=true := by
  decide +kernel

private theorem checked_row_3_2 : frontTripleCheckRow 3 2=true := by
  decide +kernel

private theorem checked_row_3_3 : frontTripleCheckRow 3 3=true := by
  decide +kernel

private theorem checked_row_3_4 : frontTripleCheckRow 3 4=true := by
  decide +kernel

private theorem checked_row_3_5 : frontTripleCheckRow 3 5=true := by
  decide +kernel

private theorem checked_row_3_6 : frontTripleCheckRow 3 6=true := by
  decide +kernel

private theorem checked_row_3_7 : frontTripleCheckRow 3 7=true := by
  decide +kernel

private theorem checked_row_3_8 : frontTripleCheckRow 3 8=true := by
  decide +kernel

private theorem checked_row_3_9 : frontTripleCheckRow 3 9=true := by
  decide +kernel

private theorem checked_row_3_10 : frontTripleCheckRow 3 10=true := by
  decide +kernel

private theorem checked_row_3_11 : frontTripleCheckRow 3 11=true := by
  decide +kernel

private theorem checked_row_3_12 : frontTripleCheckRow 3 12=true := by
  decide +kernel

private theorem checked_row_3_13 : frontTripleCheckRow 3 13=true := by
  decide +kernel

private theorem checked_row_3_14 : frontTripleCheckRow 3 14=true := by
  decide +kernel

private theorem checked_row_3_15 : frontTripleCheckRow 3 15=true := by
  decide +kernel

private theorem checked_row_3_16 : frontTripleCheckRow 3 16=true := by
  decide +kernel

private theorem checked_row_3_17 : frontTripleCheckRow 3 17=true := by
  decide +kernel

private theorem checked_row_3_18 : frontTripleCheckRow 3 18=true := by
  decide +kernel

theorem front_triple_budget_at_3 : FrontTripleBudgetAt 3 := by
  unfold FrontTripleBudgetAt
  intro p hp
  have h : frontTripleCheckRow 3 p=true := by
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact checked_row_3_0
    · exact checked_row_3_1
    · exact checked_row_3_2
    · exact checked_row_3_3
    · exact checked_row_3_4
    · exact checked_row_3_5
    · exact checked_row_3_6
    · exact checked_row_3_7
    · exact checked_row_3_8
    · exact checked_row_3_9
    · exact checked_row_3_10
    · exact checked_row_3_11
    · exact checked_row_3_12
    · exact checked_row_3_13
    · exact checked_row_3_14
    · exact checked_row_3_15
    · exact checked_row_3_16
    · exact checked_row_3_17
    · exact checked_row_3_18
  exact front_triple_check_row_sound 3 p h
#print axioms front_triple_budget_at_3

end X07AdaptiveZeros
