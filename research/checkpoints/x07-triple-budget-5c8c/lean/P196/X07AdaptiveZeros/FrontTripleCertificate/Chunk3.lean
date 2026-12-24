import P196.X07AdaptiveZeros.FrontTripleChecks

/-! Complete slice assembled from small ordinary-kernel Boolean rows. -/
namespace X07AdaptiveZeros
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem checked_row_10_0 : frontTripleCheckRow 10 0=true := by
  decide +kernel

private theorem checked_row_10_1 : frontTripleCheckRow 10 1=true := by
  decide +kernel

private theorem checked_row_10_2 : frontTripleCheckRow 10 2=true := by
  decide +kernel

private theorem checked_row_10_3 : frontTripleCheckRow 10 3=true := by
  decide +kernel

private theorem checked_row_10_4 : frontTripleCheckRow 10 4=true := by
  decide +kernel

private theorem checked_row_10_5 : frontTripleCheckRow 10 5=true := by
  decide +kernel

private theorem checked_row_10_6 : frontTripleCheckRow 10 6=true := by
  decide +kernel

private theorem checked_row_10_7 : frontTripleCheckRow 10 7=true := by
  decide +kernel

private theorem checked_row_10_8 : frontTripleCheckRow 10 8=true := by
  decide +kernel

private theorem checked_row_10_9 : frontTripleCheckRow 10 9=true := by
  decide +kernel

private theorem checked_row_10_10 : frontTripleCheckRow 10 10=true := by
  decide +kernel

private theorem checked_row_10_11 : frontTripleCheckRow 10 11=true := by
  decide +kernel

private theorem checked_row_10_12 : frontTripleCheckRow 10 12=true := by
  decide +kernel

private theorem checked_row_10_13 : frontTripleCheckRow 10 13=true := by
  decide +kernel

private theorem checked_row_10_14 : frontTripleCheckRow 10 14=true := by
  decide +kernel

private theorem checked_row_10_15 : frontTripleCheckRow 10 15=true := by
  decide +kernel

private theorem checked_row_10_16 : frontTripleCheckRow 10 16=true := by
  decide +kernel

private theorem checked_row_10_17 : frontTripleCheckRow 10 17=true := by
  decide +kernel

private theorem checked_row_10_18 : frontTripleCheckRow 10 18=true := by
  decide +kernel

theorem front_triple_budget_at_10 : FrontTripleBudgetAt 10 := by
  unfold FrontTripleBudgetAt
  intro p hp
  have h : frontTripleCheckRow 10 p=true := by
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact checked_row_10_0
    · exact checked_row_10_1
    · exact checked_row_10_2
    · exact checked_row_10_3
    · exact checked_row_10_4
    · exact checked_row_10_5
    · exact checked_row_10_6
    · exact checked_row_10_7
    · exact checked_row_10_8
    · exact checked_row_10_9
    · exact checked_row_10_10
    · exact checked_row_10_11
    · exact checked_row_10_12
    · exact checked_row_10_13
    · exact checked_row_10_14
    · exact checked_row_10_15
    · exact checked_row_10_16
    · exact checked_row_10_17
    · exact checked_row_10_18
  exact front_triple_check_row_sound 10 p h
#print axioms front_triple_budget_at_10

private theorem checked_row_11_0 : frontTripleCheckRow 11 0=true := by
  decide +kernel

private theorem checked_row_11_1 : frontTripleCheckRow 11 1=true := by
  decide +kernel

private theorem checked_row_11_2 : frontTripleCheckRow 11 2=true := by
  decide +kernel

private theorem checked_row_11_3 : frontTripleCheckRow 11 3=true := by
  decide +kernel

private theorem checked_row_11_4 : frontTripleCheckRow 11 4=true := by
  decide +kernel

private theorem checked_row_11_5 : frontTripleCheckRow 11 5=true := by
  decide +kernel

private theorem checked_row_11_6 : frontTripleCheckRow 11 6=true := by
  decide +kernel

private theorem checked_row_11_7 : frontTripleCheckRow 11 7=true := by
  decide +kernel

private theorem checked_row_11_8 : frontTripleCheckRow 11 8=true := by
  decide +kernel

private theorem checked_row_11_9 : frontTripleCheckRow 11 9=true := by
  decide +kernel

private theorem checked_row_11_10 : frontTripleCheckRow 11 10=true := by
  decide +kernel

private theorem checked_row_11_11 : frontTripleCheckRow 11 11=true := by
  decide +kernel

private theorem checked_row_11_12 : frontTripleCheckRow 11 12=true := by
  decide +kernel

private theorem checked_row_11_13 : frontTripleCheckRow 11 13=true := by
  decide +kernel

private theorem checked_row_11_14 : frontTripleCheckRow 11 14=true := by
  decide +kernel

private theorem checked_row_11_15 : frontTripleCheckRow 11 15=true := by
  decide +kernel

private theorem checked_row_11_16 : frontTripleCheckRow 11 16=true := by
  decide +kernel

private theorem checked_row_11_17 : frontTripleCheckRow 11 17=true := by
  decide +kernel

private theorem checked_row_11_18 : frontTripleCheckRow 11 18=true := by
  decide +kernel

theorem front_triple_budget_at_11 : FrontTripleBudgetAt 11 := by
  unfold FrontTripleBudgetAt
  intro p hp
  have h : frontTripleCheckRow 11 p=true := by
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact checked_row_11_0
    · exact checked_row_11_1
    · exact checked_row_11_2
    · exact checked_row_11_3
    · exact checked_row_11_4
    · exact checked_row_11_5
    · exact checked_row_11_6
    · exact checked_row_11_7
    · exact checked_row_11_8
    · exact checked_row_11_9
    · exact checked_row_11_10
    · exact checked_row_11_11
    · exact checked_row_11_12
    · exact checked_row_11_13
    · exact checked_row_11_14
    · exact checked_row_11_15
    · exact checked_row_11_16
    · exact checked_row_11_17
    · exact checked_row_11_18
  exact front_triple_check_row_sound 11 p h
#print axioms front_triple_budget_at_11

private theorem checked_row_12_0 : frontTripleCheckRow 12 0=true := by
  decide +kernel

private theorem checked_row_12_1 : frontTripleCheckRow 12 1=true := by
  decide +kernel

private theorem checked_row_12_2 : frontTripleCheckRow 12 2=true := by
  decide +kernel

private theorem checked_row_12_3 : frontTripleCheckRow 12 3=true := by
  decide +kernel

private theorem checked_row_12_4 : frontTripleCheckRow 12 4=true := by
  decide +kernel

private theorem checked_row_12_5 : frontTripleCheckRow 12 5=true := by
  decide +kernel

private theorem checked_row_12_6 : frontTripleCheckRow 12 6=true := by
  decide +kernel

private theorem checked_row_12_7 : frontTripleCheckRow 12 7=true := by
  decide +kernel

private theorem checked_row_12_8 : frontTripleCheckRow 12 8=true := by
  decide +kernel

private theorem checked_row_12_9 : frontTripleCheckRow 12 9=true := by
  decide +kernel

private theorem checked_row_12_10 : frontTripleCheckRow 12 10=true := by
  decide +kernel

private theorem checked_row_12_11 : frontTripleCheckRow 12 11=true := by
  decide +kernel

private theorem checked_row_12_12 : frontTripleCheckRow 12 12=true := by
  decide +kernel

private theorem checked_row_12_13 : frontTripleCheckRow 12 13=true := by
  decide +kernel

private theorem checked_row_12_14 : frontTripleCheckRow 12 14=true := by
  decide +kernel

private theorem checked_row_12_15 : frontTripleCheckRow 12 15=true := by
  decide +kernel

private theorem checked_row_12_16 : frontTripleCheckRow 12 16=true := by
  decide +kernel

private theorem checked_row_12_17 : frontTripleCheckRow 12 17=true := by
  decide +kernel

private theorem checked_row_12_18 : frontTripleCheckRow 12 18=true := by
  decide +kernel

theorem front_triple_budget_at_12 : FrontTripleBudgetAt 12 := by
  unfold FrontTripleBudgetAt
  intro p hp
  have h : frontTripleCheckRow 12 p=true := by
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact checked_row_12_0
    · exact checked_row_12_1
    · exact checked_row_12_2
    · exact checked_row_12_3
    · exact checked_row_12_4
    · exact checked_row_12_5
    · exact checked_row_12_6
    · exact checked_row_12_7
    · exact checked_row_12_8
    · exact checked_row_12_9
    · exact checked_row_12_10
    · exact checked_row_12_11
    · exact checked_row_12_12
    · exact checked_row_12_13
    · exact checked_row_12_14
    · exact checked_row_12_15
    · exact checked_row_12_16
    · exact checked_row_12_17
    · exact checked_row_12_18
  exact front_triple_check_row_sound 12 p h
#print axioms front_triple_budget_at_12

end X07AdaptiveZeros
