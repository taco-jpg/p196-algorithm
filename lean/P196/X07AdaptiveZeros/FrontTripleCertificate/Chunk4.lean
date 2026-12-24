import P196.X07AdaptiveZeros.FrontTriplePotentialData

/-! One bounded slice of the complete finite certificate. -/
namespace X07AdaptiveZeros
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

theorem front_triple_budget_at_13 : FrontTripleBudgetAt 13 := by
  unfold FrontTripleBudgetAt
  decide
#print axioms front_triple_budget_at_13

theorem front_triple_budget_at_14 : FrontTripleBudgetAt 14 := by
  unfold FrontTripleBudgetAt
  decide
#print axioms front_triple_budget_at_14

theorem front_triple_budget_at_15 : FrontTripleBudgetAt 15 := by
  unfold FrontTripleBudgetAt
  decide
#print axioms front_triple_budget_at_15

end X07AdaptiveZeros
