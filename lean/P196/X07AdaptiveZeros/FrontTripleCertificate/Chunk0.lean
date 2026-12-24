import P196.X07AdaptiveZeros.FrontTriplePotentialData

/-! One bounded slice of the complete finite certificate. -/
namespace X07AdaptiveZeros
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

theorem front_triple_budget_at_1 : FrontTripleBudgetAt 1 := by
  unfold FrontTripleBudgetAt
  decide
#print axioms front_triple_budget_at_1

theorem front_triple_budget_at_2 : FrontTripleBudgetAt 2 := by
  unfold FrontTripleBudgetAt
  decide
#print axioms front_triple_budget_at_2

theorem front_triple_budget_at_3 : FrontTripleBudgetAt 3 := by
  unfold FrontTripleBudgetAt
  decide
#print axioms front_triple_budget_at_3

end X07AdaptiveZeros
