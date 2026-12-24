import P196.X07AdaptiveZeros.FrontTriplePotentialData

/-! One bounded slice of the complete finite certificate. -/
namespace X07AdaptiveZeros
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

theorem front_triple_budget_at_7 : FrontTripleBudgetAt 7 := by
  unfold FrontTripleBudgetAt
  decide
#print axioms front_triple_budget_at_7

theorem front_triple_budget_at_8 : FrontTripleBudgetAt 8 := by
  unfold FrontTripleBudgetAt
  decide
#print axioms front_triple_budget_at_8

theorem front_triple_budget_at_9 : FrontTripleBudgetAt 9 := by
  unfold FrontTripleBudgetAt
  decide
#print axioms front_triple_budget_at_9

end X07AdaptiveZeros
