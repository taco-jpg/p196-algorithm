import P196.X07AdaptiveZeros.FrontTriplePotentialData

/-! One bounded slice of the complete finite certificate. -/
namespace X07AdaptiveZeros
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

theorem front_triple_budget_at_16 : FrontTripleBudgetAt 16 := by
  unfold FrontTripleBudgetAt
  decide
#print axioms front_triple_budget_at_16

theorem front_triple_budget_at_17 : FrontTripleBudgetAt 17 := by
  unfold FrontTripleBudgetAt
  decide
#print axioms front_triple_budget_at_17

theorem front_triple_budget_at_18 : FrontTripleBudgetAt 18 := by
  unfold FrontTripleBudgetAt
  decide
#print axioms front_triple_budget_at_18

end X07AdaptiveZeros
