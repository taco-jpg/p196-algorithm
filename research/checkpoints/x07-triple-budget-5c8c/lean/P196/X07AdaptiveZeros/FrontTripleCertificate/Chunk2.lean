import P196.X07AdaptiveZeros.FrontTripleChecks

/-! Complete slice assembled from small ordinary-kernel Boolean rows. -/
namespace X07AdaptiveZeros
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem checked_row_7_0 : frontTripleCheckRow 7 0=true := by
  decide +kernel

private theorem checked_row_7_1 : frontTripleCheckRow 7 1=true := by
  decide +kernel

private theorem checked_row_7_2 : frontTripleCheckRow 7 2=true := by
  decide +kernel

private theorem checked_row_7_3 : frontTripleCheckRow 7 3=true := by
  decide +kernel

private theorem checked_row_7_4 : frontTripleCheckRow 7 4=true := by
  decide +kernel

private theorem checked_row_7_5 : frontTripleCheckRow 7 5=true := by
  decide +kernel

private theorem checked_row_7_6 : frontTripleCheckRow 7 6=true := by
  decide +kernel

private theorem checked_row_7_7 : frontTripleCheckRow 7 7=true := by
  decide +kernel

private theorem checked_row_7_8 : frontTripleCheckRow 7 8=true := by
  decide +kernel

private theorem checked_row_7_9 : frontTripleCheckRow 7 9=true := by
  decide +kernel

private theorem checked_row_7_10 : frontTripleCheckRow 7 10=true := by
  decide +kernel

private theorem checked_row_7_11 : frontTripleCheckRow 7 11=true := by
  decide +kernel

private theorem checked_row_7_12 : frontTripleCheckRow 7 12=true := by
  decide +kernel

private theorem checked_row_7_13 : frontTripleCheckRow 7 13=true := by
  decide +kernel

private theorem checked_row_7_14 : frontTripleCheckRow 7 14=true := by
  decide +kernel

private theorem checked_row_7_15 : frontTripleCheckRow 7 15=true := by
  decide +kernel

private theorem checked_row_7_16 : frontTripleCheckRow 7 16=true := by
  decide +kernel

private theorem checked_row_7_17 : frontTripleCheckRow 7 17=true := by
  decide +kernel

private theorem checked_row_7_18 : frontTripleCheckRow 7 18=true := by
  decide +kernel

theorem front_triple_budget_at_7 : FrontTripleBudgetAt 7 := by
  unfold FrontTripleBudgetAt
  intro p hp
  have h : frontTripleCheckRow 7 p=true := by
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact checked_row_7_0
    · exact checked_row_7_1
    · exact checked_row_7_2
    · exact checked_row_7_3
    · exact checked_row_7_4
    · exact checked_row_7_5
    · exact checked_row_7_6
    · exact checked_row_7_7
    · exact checked_row_7_8
    · exact checked_row_7_9
    · exact checked_row_7_10
    · exact checked_row_7_11
    · exact checked_row_7_12
    · exact checked_row_7_13
    · exact checked_row_7_14
    · exact checked_row_7_15
    · exact checked_row_7_16
    · exact checked_row_7_17
    · exact checked_row_7_18
  exact front_triple_check_row_sound 7 p h
#print axioms front_triple_budget_at_7

private theorem checked_row_8_0 : frontTripleCheckRow 8 0=true := by
  decide +kernel

private theorem checked_row_8_1 : frontTripleCheckRow 8 1=true := by
  decide +kernel

private theorem checked_row_8_2 : frontTripleCheckRow 8 2=true := by
  decide +kernel

private theorem checked_row_8_3 : frontTripleCheckRow 8 3=true := by
  decide +kernel

private theorem checked_row_8_4 : frontTripleCheckRow 8 4=true := by
  decide +kernel

private theorem checked_row_8_5 : frontTripleCheckRow 8 5=true := by
  decide +kernel

private theorem checked_row_8_6 : frontTripleCheckRow 8 6=true := by
  decide +kernel

private theorem checked_row_8_7 : frontTripleCheckRow 8 7=true := by
  decide +kernel

private theorem checked_row_8_8 : frontTripleCheckRow 8 8=true := by
  decide +kernel

private theorem checked_row_8_9 : frontTripleCheckRow 8 9=true := by
  decide +kernel

private theorem checked_row_8_10 : frontTripleCheckRow 8 10=true := by
  decide +kernel

private theorem checked_row_8_11 : frontTripleCheckRow 8 11=true := by
  decide +kernel

private theorem checked_row_8_12 : frontTripleCheckRow 8 12=true := by
  decide +kernel

private theorem checked_row_8_13 : frontTripleCheckRow 8 13=true := by
  decide +kernel

private theorem checked_row_8_14 : frontTripleCheckRow 8 14=true := by
  decide +kernel

private theorem checked_row_8_15 : frontTripleCheckRow 8 15=true := by
  decide +kernel

private theorem checked_row_8_16 : frontTripleCheckRow 8 16=true := by
  decide +kernel

private theorem checked_row_8_17 : frontTripleCheckRow 8 17=true := by
  decide +kernel

private theorem checked_row_8_18 : frontTripleCheckRow 8 18=true := by
  decide +kernel

theorem front_triple_budget_at_8 : FrontTripleBudgetAt 8 := by
  unfold FrontTripleBudgetAt
  intro p hp
  have h : frontTripleCheckRow 8 p=true := by
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact checked_row_8_0
    · exact checked_row_8_1
    · exact checked_row_8_2
    · exact checked_row_8_3
    · exact checked_row_8_4
    · exact checked_row_8_5
    · exact checked_row_8_6
    · exact checked_row_8_7
    · exact checked_row_8_8
    · exact checked_row_8_9
    · exact checked_row_8_10
    · exact checked_row_8_11
    · exact checked_row_8_12
    · exact checked_row_8_13
    · exact checked_row_8_14
    · exact checked_row_8_15
    · exact checked_row_8_16
    · exact checked_row_8_17
    · exact checked_row_8_18
  exact front_triple_check_row_sound 8 p h
#print axioms front_triple_budget_at_8

private theorem checked_row_9_0 : frontTripleCheckRow 9 0=true := by
  decide +kernel

private theorem checked_row_9_1 : frontTripleCheckRow 9 1=true := by
  decide +kernel

private theorem checked_row_9_2 : frontTripleCheckRow 9 2=true := by
  decide +kernel

private theorem checked_row_9_3 : frontTripleCheckRow 9 3=true := by
  decide +kernel

private theorem checked_row_9_4 : frontTripleCheckRow 9 4=true := by
  decide +kernel

private theorem checked_row_9_5 : frontTripleCheckRow 9 5=true := by
  decide +kernel

private theorem checked_row_9_6 : frontTripleCheckRow 9 6=true := by
  decide +kernel

private theorem checked_row_9_7 : frontTripleCheckRow 9 7=true := by
  decide +kernel

private theorem checked_row_9_8 : frontTripleCheckRow 9 8=true := by
  decide +kernel

private theorem checked_row_9_9 : frontTripleCheckRow 9 9=true := by
  decide +kernel

private theorem checked_row_9_10 : frontTripleCheckRow 9 10=true := by
  decide +kernel

private theorem checked_row_9_11 : frontTripleCheckRow 9 11=true := by
  decide +kernel

private theorem checked_row_9_12 : frontTripleCheckRow 9 12=true := by
  decide +kernel

private theorem checked_row_9_13 : frontTripleCheckRow 9 13=true := by
  decide +kernel

private theorem checked_row_9_14 : frontTripleCheckRow 9 14=true := by
  decide +kernel

private theorem checked_row_9_15 : frontTripleCheckRow 9 15=true := by
  decide +kernel

private theorem checked_row_9_16 : frontTripleCheckRow 9 16=true := by
  decide +kernel

private theorem checked_row_9_17 : frontTripleCheckRow 9 17=true := by
  decide +kernel

private theorem checked_row_9_18 : frontTripleCheckRow 9 18=true := by
  decide +kernel

theorem front_triple_budget_at_9 : FrontTripleBudgetAt 9 := by
  unfold FrontTripleBudgetAt
  intro p hp
  have h : frontTripleCheckRow 9 p=true := by
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact checked_row_9_0
    · exact checked_row_9_1
    · exact checked_row_9_2
    · exact checked_row_9_3
    · exact checked_row_9_4
    · exact checked_row_9_5
    · exact checked_row_9_6
    · exact checked_row_9_7
    · exact checked_row_9_8
    · exact checked_row_9_9
    · exact checked_row_9_10
    · exact checked_row_9_11
    · exact checked_row_9_12
    · exact checked_row_9_13
    · exact checked_row_9_14
    · exact checked_row_9_15
    · exact checked_row_9_16
    · exact checked_row_9_17
    · exact checked_row_9_18
  exact front_triple_check_row_sound 9 p h
#print axioms front_triple_budget_at_9

end X07AdaptiveZeros
