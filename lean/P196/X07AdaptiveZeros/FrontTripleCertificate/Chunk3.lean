import P196.X07AdaptiveZeros.FrontTriplePotentialData

/-! One bounded slice of the complete finite certificate. -/
namespace X07AdaptiveZeros
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

theorem front_triple_budget_at_10 : FrontTripleBudgetAt 10 := by
  unfold FrontTripleBudgetAt
  decide
#print axioms front_triple_budget_at_10

theorem front_triple_budget_at_11 : FrontTripleBudgetAt 11 := by
  unfold FrontTripleBudgetAt
  decide
#print axioms front_triple_budget_at_11

theorem front_triple_budget_at_12 : FrontTripleBudgetAt 12 := by
  unfold FrontTripleBudgetAt
  decide
#print axioms front_triple_budget_at_12

end X07AdaptiveZeros
