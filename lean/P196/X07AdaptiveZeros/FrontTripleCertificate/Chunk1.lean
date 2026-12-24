import P196.X07AdaptiveZeros.FrontTriplePotentialData

/-! One bounded slice of the complete finite certificate. -/
namespace X07AdaptiveZeros
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

theorem front_triple_budget_at_4 : FrontTripleBudgetAt 4 := by
  unfold FrontTripleBudgetAt
  decide
#print axioms front_triple_budget_at_4

theorem front_triple_budget_at_5 : FrontTripleBudgetAt 5 := by
  unfold FrontTripleBudgetAt
  decide
#print axioms front_triple_budget_at_5

theorem front_triple_budget_at_6 : FrontTripleBudgetAt 6 := by
  unfold FrontTripleBudgetAt
  decide
#print axioms front_triple_budget_at_6

end X07AdaptiveZeros
