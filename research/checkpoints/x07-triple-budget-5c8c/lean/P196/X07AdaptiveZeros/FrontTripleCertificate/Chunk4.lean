import P196.X07AdaptiveZeros.FrontTripleChecks

/-! Complete slice assembled from small ordinary-kernel Boolean rows. -/
namespace X07AdaptiveZeros
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem checked_row_13_0 : frontTripleCheckRow 13 0=true := by
  decide +kernel

private theorem checked_row_13_1 : frontTripleCheckRow 13 1=true := by
  decide +kernel

private theorem checked_row_13_2 : frontTripleCheckRow 13 2=true := by
  decide +kernel

private theorem checked_row_13_3 : frontTripleCheckRow 13 3=true := by
  decide +kernel

private theorem checked_row_13_4 : frontTripleCheckRow 13 4=true := by
  decide +kernel

private theorem checked_row_13_5 : frontTripleCheckRow 13 5=true := by
  decide +kernel

private theorem checked_row_13_6 : frontTripleCheckRow 13 6=true := by
  decide +kernel

private theorem checked_row_13_7 : frontTripleCheckRow 13 7=true := by
  decide +kernel

private theorem checked_row_13_8 : frontTripleCheckRow 13 8=true := by
  decide +kernel

private theorem checked_row_13_9 : frontTripleCheckRow 13 9=true := by
  decide +kernel

private theorem checked_row_13_10 : frontTripleCheckRow 13 10=true := by
  decide +kernel

private theorem checked_row_13_11 : frontTripleCheckRow 13 11=true := by
  decide +kernel

private theorem checked_row_13_12 : frontTripleCheckRow 13 12=true := by
  decide +kernel

private theorem checked_row_13_13 : frontTripleCheckRow 13 13=true := by
  decide +kernel

private theorem checked_row_13_14 : frontTripleCheckRow 13 14=true := by
  decide +kernel

private theorem checked_row_13_15 : frontTripleCheckRow 13 15=true := by
  decide +kernel

private theorem checked_row_13_16 : frontTripleCheckRow 13 16=true := by
  decide +kernel

private theorem checked_row_13_17 : frontTripleCheckRow 13 17=true := by
  decide +kernel

private theorem checked_row_13_18 : frontTripleCheckRow 13 18=true := by
  decide +kernel

theorem front_triple_budget_at_13 : FrontTripleBudgetAt 13 := by
  unfold FrontTripleBudgetAt
  intro p hp
  have h : frontTripleCheckRow 13 p=true := by
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact checked_row_13_0
    · exact checked_row_13_1
    · exact checked_row_13_2
    · exact checked_row_13_3
    · exact checked_row_13_4
    · exact checked_row_13_5
    · exact checked_row_13_6
    · exact checked_row_13_7
    · exact checked_row_13_8
    · exact checked_row_13_9
    · exact checked_row_13_10
    · exact checked_row_13_11
    · exact checked_row_13_12
    · exact checked_row_13_13
    · exact checked_row_13_14
    · exact checked_row_13_15
    · exact checked_row_13_16
    · exact checked_row_13_17
    · exact checked_row_13_18
  exact front_triple_check_row_sound 13 p h
#print axioms front_triple_budget_at_13

private theorem checked_row_14_0 : frontTripleCheckRow 14 0=true := by
  decide +kernel

private theorem checked_row_14_1 : frontTripleCheckRow 14 1=true := by
  decide +kernel

private theorem checked_row_14_2 : frontTripleCheckRow 14 2=true := by
  decide +kernel

private theorem checked_row_14_3 : frontTripleCheckRow 14 3=true := by
  decide +kernel

private theorem checked_row_14_4 : frontTripleCheckRow 14 4=true := by
  decide +kernel

private theorem checked_row_14_5 : frontTripleCheckRow 14 5=true := by
  decide +kernel

private theorem checked_row_14_6 : frontTripleCheckRow 14 6=true := by
  decide +kernel

private theorem checked_row_14_7 : frontTripleCheckRow 14 7=true := by
  decide +kernel

private theorem checked_row_14_8 : frontTripleCheckRow 14 8=true := by
  decide +kernel

private theorem checked_row_14_9 : frontTripleCheckRow 14 9=true := by
  decide +kernel

private theorem checked_row_14_10 : frontTripleCheckRow 14 10=true := by
  decide +kernel

private theorem checked_row_14_11 : frontTripleCheckRow 14 11=true := by
  decide +kernel

private theorem checked_row_14_12 : frontTripleCheckRow 14 12=true := by
  decide +kernel

private theorem checked_row_14_13 : frontTripleCheckRow 14 13=true := by
  decide +kernel

private theorem checked_row_14_14 : frontTripleCheckRow 14 14=true := by
  decide +kernel

private theorem checked_row_14_15 : frontTripleCheckRow 14 15=true := by
  decide +kernel

private theorem checked_row_14_16 : frontTripleCheckRow 14 16=true := by
  decide +kernel

private theorem checked_row_14_17 : frontTripleCheckRow 14 17=true := by
  decide +kernel

private theorem checked_row_14_18 : frontTripleCheckRow 14 18=true := by
  decide +kernel

theorem front_triple_budget_at_14 : FrontTripleBudgetAt 14 := by
  unfold FrontTripleBudgetAt
  intro p hp
  have h : frontTripleCheckRow 14 p=true := by
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact checked_row_14_0
    · exact checked_row_14_1
    · exact checked_row_14_2
    · exact checked_row_14_3
    · exact checked_row_14_4
    · exact checked_row_14_5
    · exact checked_row_14_6
    · exact checked_row_14_7
    · exact checked_row_14_8
    · exact checked_row_14_9
    · exact checked_row_14_10
    · exact checked_row_14_11
    · exact checked_row_14_12
    · exact checked_row_14_13
    · exact checked_row_14_14
    · exact checked_row_14_15
    · exact checked_row_14_16
    · exact checked_row_14_17
    · exact checked_row_14_18
  exact front_triple_check_row_sound 14 p h
#print axioms front_triple_budget_at_14

private theorem checked_row_15_0 : frontTripleCheckRow 15 0=true := by
  decide +kernel

private theorem checked_row_15_1 : frontTripleCheckRow 15 1=true := by
  decide +kernel

private theorem checked_row_15_2 : frontTripleCheckRow 15 2=true := by
  decide +kernel

private theorem checked_row_15_3 : frontTripleCheckRow 15 3=true := by
  decide +kernel

private theorem checked_row_15_4 : frontTripleCheckRow 15 4=true := by
  decide +kernel

private theorem checked_row_15_5 : frontTripleCheckRow 15 5=true := by
  decide +kernel

private theorem checked_row_15_6 : frontTripleCheckRow 15 6=true := by
  decide +kernel

private theorem checked_row_15_7 : frontTripleCheckRow 15 7=true := by
  decide +kernel

private theorem checked_row_15_8 : frontTripleCheckRow 15 8=true := by
  decide +kernel

private theorem checked_row_15_9 : frontTripleCheckRow 15 9=true := by
  decide +kernel

private theorem checked_row_15_10 : frontTripleCheckRow 15 10=true := by
  decide +kernel

private theorem checked_row_15_11 : frontTripleCheckRow 15 11=true := by
  decide +kernel

private theorem checked_row_15_12 : frontTripleCheckRow 15 12=true := by
  decide +kernel

private theorem checked_row_15_13 : frontTripleCheckRow 15 13=true := by
  decide +kernel

private theorem checked_row_15_14 : frontTripleCheckRow 15 14=true := by
  decide +kernel

private theorem checked_row_15_15 : frontTripleCheckRow 15 15=true := by
  decide +kernel

private theorem checked_row_15_16 : frontTripleCheckRow 15 16=true := by
  decide +kernel

private theorem checked_row_15_17 : frontTripleCheckRow 15 17=true := by
  decide +kernel

private theorem checked_row_15_18 : frontTripleCheckRow 15 18=true := by
  decide +kernel

theorem front_triple_budget_at_15 : FrontTripleBudgetAt 15 := by
  unfold FrontTripleBudgetAt
  intro p hp
  have h : frontTripleCheckRow 15 p=true := by
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact checked_row_15_0
    · exact checked_row_15_1
    · exact checked_row_15_2
    · exact checked_row_15_3
    · exact checked_row_15_4
    · exact checked_row_15_5
    · exact checked_row_15_6
    · exact checked_row_15_7
    · exact checked_row_15_8
    · exact checked_row_15_9
    · exact checked_row_15_10
    · exact checked_row_15_11
    · exact checked_row_15_12
    · exact checked_row_15_13
    · exact checked_row_15_14
    · exact checked_row_15_15
    · exact checked_row_15_16
    · exact checked_row_15_17
    · exact checked_row_15_18
  exact front_triple_check_row_sound 15 p h
#print axioms front_triple_budget_at_15

end X07AdaptiveZeros
