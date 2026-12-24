import P196.X07AdaptiveZeros.FrontTripleChecks

/-! Complete slice assembled from small ordinary-kernel Boolean rows. -/
namespace X07AdaptiveZeros
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem checked_row_4_0 : frontTripleCheckRow 4 0=true := by
  decide +kernel

private theorem checked_row_4_1 : frontTripleCheckRow 4 1=true := by
  decide +kernel

private theorem checked_row_4_2 : frontTripleCheckRow 4 2=true := by
  decide +kernel

private theorem checked_row_4_3 : frontTripleCheckRow 4 3=true := by
  decide +kernel

private theorem checked_row_4_4 : frontTripleCheckRow 4 4=true := by
  decide +kernel

private theorem checked_row_4_5 : frontTripleCheckRow 4 5=true := by
  decide +kernel

private theorem checked_row_4_6 : frontTripleCheckRow 4 6=true := by
  decide +kernel

private theorem checked_row_4_7 : frontTripleCheckRow 4 7=true := by
  decide +kernel

private theorem checked_row_4_8 : frontTripleCheckRow 4 8=true := by
  decide +kernel

private theorem checked_row_4_9 : frontTripleCheckRow 4 9=true := by
  decide +kernel

private theorem checked_row_4_10 : frontTripleCheckRow 4 10=true := by
  decide +kernel

private theorem checked_row_4_11 : frontTripleCheckRow 4 11=true := by
  decide +kernel

private theorem checked_row_4_12 : frontTripleCheckRow 4 12=true := by
  decide +kernel

private theorem checked_row_4_13 : frontTripleCheckRow 4 13=true := by
  decide +kernel

private theorem checked_row_4_14 : frontTripleCheckRow 4 14=true := by
  decide +kernel

private theorem checked_row_4_15 : frontTripleCheckRow 4 15=true := by
  decide +kernel

private theorem checked_row_4_16 : frontTripleCheckRow 4 16=true := by
  decide +kernel

private theorem checked_row_4_17 : frontTripleCheckRow 4 17=true := by
  decide +kernel

private theorem checked_row_4_18 : frontTripleCheckRow 4 18=true := by
  decide +kernel

theorem front_triple_budget_at_4 : FrontTripleBudgetAt 4 := by
  unfold FrontTripleBudgetAt
  intro p hp
  have h : frontTripleCheckRow 4 p=true := by
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact checked_row_4_0
    · exact checked_row_4_1
    · exact checked_row_4_2
    · exact checked_row_4_3
    · exact checked_row_4_4
    · exact checked_row_4_5
    · exact checked_row_4_6
    · exact checked_row_4_7
    · exact checked_row_4_8
    · exact checked_row_4_9
    · exact checked_row_4_10
    · exact checked_row_4_11
    · exact checked_row_4_12
    · exact checked_row_4_13
    · exact checked_row_4_14
    · exact checked_row_4_15
    · exact checked_row_4_16
    · exact checked_row_4_17
    · exact checked_row_4_18
  exact front_triple_check_row_sound 4 p h
#print axioms front_triple_budget_at_4

private theorem checked_row_5_0 : frontTripleCheckRow 5 0=true := by
  decide +kernel

private theorem checked_row_5_1 : frontTripleCheckRow 5 1=true := by
  decide +kernel

private theorem checked_row_5_2 : frontTripleCheckRow 5 2=true := by
  decide +kernel

private theorem checked_row_5_3 : frontTripleCheckRow 5 3=true := by
  decide +kernel

private theorem checked_row_5_4 : frontTripleCheckRow 5 4=true := by
  decide +kernel

private theorem checked_row_5_5 : frontTripleCheckRow 5 5=true := by
  decide +kernel

private theorem checked_row_5_6 : frontTripleCheckRow 5 6=true := by
  decide +kernel

private theorem checked_row_5_7 : frontTripleCheckRow 5 7=true := by
  decide +kernel

private theorem checked_row_5_8 : frontTripleCheckRow 5 8=true := by
  decide +kernel

private theorem checked_row_5_9 : frontTripleCheckRow 5 9=true := by
  decide +kernel

private theorem checked_row_5_10 : frontTripleCheckRow 5 10=true := by
  decide +kernel

private theorem checked_row_5_11 : frontTripleCheckRow 5 11=true := by
  decide +kernel

private theorem checked_row_5_12 : frontTripleCheckRow 5 12=true := by
  decide +kernel

private theorem checked_row_5_13 : frontTripleCheckRow 5 13=true := by
  decide +kernel

private theorem checked_row_5_14 : frontTripleCheckRow 5 14=true := by
  decide +kernel

private theorem checked_row_5_15 : frontTripleCheckRow 5 15=true := by
  decide +kernel

private theorem checked_row_5_16 : frontTripleCheckRow 5 16=true := by
  decide +kernel

private theorem checked_row_5_17 : frontTripleCheckRow 5 17=true := by
  decide +kernel

private theorem checked_row_5_18 : frontTripleCheckRow 5 18=true := by
  decide +kernel

theorem front_triple_budget_at_5 : FrontTripleBudgetAt 5 := by
  unfold FrontTripleBudgetAt
  intro p hp
  have h : frontTripleCheckRow 5 p=true := by
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact checked_row_5_0
    · exact checked_row_5_1
    · exact checked_row_5_2
    · exact checked_row_5_3
    · exact checked_row_5_4
    · exact checked_row_5_5
    · exact checked_row_5_6
    · exact checked_row_5_7
    · exact checked_row_5_8
    · exact checked_row_5_9
    · exact checked_row_5_10
    · exact checked_row_5_11
    · exact checked_row_5_12
    · exact checked_row_5_13
    · exact checked_row_5_14
    · exact checked_row_5_15
    · exact checked_row_5_16
    · exact checked_row_5_17
    · exact checked_row_5_18
  exact front_triple_check_row_sound 5 p h
#print axioms front_triple_budget_at_5

private theorem checked_row_6_0 : frontTripleCheckRow 6 0=true := by
  decide +kernel

private theorem checked_row_6_1 : frontTripleCheckRow 6 1=true := by
  decide +kernel

private theorem checked_row_6_2 : frontTripleCheckRow 6 2=true := by
  decide +kernel

private theorem checked_row_6_3 : frontTripleCheckRow 6 3=true := by
  decide +kernel

private theorem checked_row_6_4 : frontTripleCheckRow 6 4=true := by
  decide +kernel

private theorem checked_row_6_5 : frontTripleCheckRow 6 5=true := by
  decide +kernel

private theorem checked_row_6_6 : frontTripleCheckRow 6 6=true := by
  decide +kernel

private theorem checked_row_6_7 : frontTripleCheckRow 6 7=true := by
  decide +kernel

private theorem checked_row_6_8 : frontTripleCheckRow 6 8=true := by
  decide +kernel

private theorem checked_row_6_9 : frontTripleCheckRow 6 9=true := by
  decide +kernel

private theorem checked_row_6_10 : frontTripleCheckRow 6 10=true := by
  decide +kernel

private theorem checked_row_6_11 : frontTripleCheckRow 6 11=true := by
  decide +kernel

private theorem checked_row_6_12 : frontTripleCheckRow 6 12=true := by
  decide +kernel

private theorem checked_row_6_13 : frontTripleCheckRow 6 13=true := by
  decide +kernel

private theorem checked_row_6_14 : frontTripleCheckRow 6 14=true := by
  decide +kernel

private theorem checked_row_6_15 : frontTripleCheckRow 6 15=true := by
  decide +kernel

private theorem checked_row_6_16 : frontTripleCheckRow 6 16=true := by
  decide +kernel

private theorem checked_row_6_17 : frontTripleCheckRow 6 17=true := by
  decide +kernel

private theorem checked_row_6_18 : frontTripleCheckRow 6 18=true := by
  decide +kernel

theorem front_triple_budget_at_6 : FrontTripleBudgetAt 6 := by
  unfold FrontTripleBudgetAt
  intro p hp
  have h : frontTripleCheckRow 6 p=true := by
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact checked_row_6_0
    · exact checked_row_6_1
    · exact checked_row_6_2
    · exact checked_row_6_3
    · exact checked_row_6_4
    · exact checked_row_6_5
    · exact checked_row_6_6
    · exact checked_row_6_7
    · exact checked_row_6_8
    · exact checked_row_6_9
    · exact checked_row_6_10
    · exact checked_row_6_11
    · exact checked_row_6_12
    · exact checked_row_6_13
    · exact checked_row_6_14
    · exact checked_row_6_15
    · exact checked_row_6_16
    · exact checked_row_6_17
    · exact checked_row_6_18
  exact front_triple_check_row_sound 6 p h
#print axioms front_triple_budget_at_6

end X07AdaptiveZeros
