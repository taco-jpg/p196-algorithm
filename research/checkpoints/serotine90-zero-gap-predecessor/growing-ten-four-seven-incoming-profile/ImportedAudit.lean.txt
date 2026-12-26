import P196.Actual196NongrowthAdjacency.ZeroGapGrowingTenFourSevenIncomingProfile

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

example
    (u t : Nat → Nat) (U T a b : Nat)
    (hu : Admissible U u)
    (hWidth : nextWidth u U = T)
    (hEdge : ∀ i, i < T → nextColumns u U i = t i)
    (hG : carry u U = 1)
    (ha : a ≤ 1) (hb : b ≤ 1)
    (h0 : t 0 = 10)
    (h1 : t 1 = 4+9*a)
    (h2 : t 2 = 7+9*b) :
    3 ≤ U ∧ 4 ≤ T ∧ a = 0 ∧ b = 0 ∧
    u 0 = 9 ∧ u 1 = 14 ∧
    ∃ r : Nat, r ≤ 1 ∧ u 2 = 2+9*r ∧
      [carry u 0, carry u 1, carry u 2, carry u 3] = [0, 0, 1, r] ∧
      [carry u U, carry u (U-1), carry u (U-2)] = [1, 1, r] := by
  exact P196.Actual196NongrowthAdjacency.ZeroGapGrowingTenFourSevenIncomingProfile.growing_ten_four_seven_incoming_profile
    u t U T a b hu hWidth hEdge hG ha hb h0 h1 h2

#print axioms P196.Actual196NongrowthAdjacency.ZeroGapGrowingTenFourSevenIncomingProfile.growing_ten_four_seven_incoming_profile
