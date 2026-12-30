import P196.Direct196Nongrowth.KFourUnitFourZeroThirdOlderForkCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourThreeFourTenAncestryCore
set_option autoImplicit false
set_option Elab.async false

-- Direct196Nongrowth.KFourUnitFourZeroThirdOlderForkCore.outer_three_zero_two_predecessor_ports; full explicit arguments: 10
example
    (R T : Nat → Nat) (D M : Nat)
    (hR : Admissible D R)
    (hM : nextWidth R D = M)
    (hRT : ∀ i, i < M → nextColumns R D i = T i)
    (hM3 : 3 ≤ M) (h0 : T 0 = 3)
    (h1 : T 1 = 0 ∨ T 1 = 2) :
    (carry R D = 0 ∧ D = M ∧ R 0 = 1 ∧
      carry R 1 = 0 ∧ backCarry R D 1 = 1 ∧
      carry R 2 = 1 ∧ backCarry R D 2 = 0 ∧
      ((T 1 = 0 ∧ R 1 = 10) ∨ (T 1 = 2 ∧ R 1 = 11))) ∨
    (carry R D = 1 ∧ D + 1 = M ∧ R 0 = 12 ∧ R 1 = 9 ∧
      carry R 1 = 1 ∧ carry R 2 = 1 ∧
      backCarry R D 1 = 0 ∧ backCarry R D 2 = 0 ∧ T 1 = 2) := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdOlderForkCore.outer_three_zero_two_predecessor_ports R T D M hR hM hRT hM3 h0 h1

-- Direct196Nongrowth.KFourUnitFourZeroThirdOlderForkCore.two_step_outer_three_zero_two_fork; full explicit arguments: 14
example
    (X R T : Nat → Nat) (L D M : Nat)
    (hX : Admissible L X)
    (hD : nextWidth X L = D)
    (hXR : ∀ i, i < D → nextColumns X L i = R i)
    (hM : nextWidth R D = M)
    (hRT : ∀ i, i < M → nextColumns R D i = T i)
    (hM3 : 3 ≤ M) (h0 : T 0 = 3)
    (h1 : T 1 = 0 ∨ T 1 = 2) :
    (carry R D = 0 ∧ D = M ∧ R 0 = 1 ∧ R 1 = 10 ∧
      carry R 1 = 0 ∧ backCarry R D 1 = 1 ∧
      carry R 2 = 1 ∧ backCarry R D 2 = 0 ∧ T 1 = 0) ∨
    (carry R D = 1 ∧ D + 1 = M ∧ R 0 = 12 ∧ R 1 = 9 ∧
      carry R 1 = 1 ∧ carry R 2 = 1 ∧
      backCarry R D 1 = 0 ∧ backCarry R D 2 = 0 ∧ T 1 = 2) := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdOlderForkCore.two_step_outer_three_zero_two_fork X R T L D M hX hD hXR hM hRT hM3 h0 h1

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdOlderForkCore.outer_three_zero_two_predecessor_ports
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdOlderForkCore.two_step_outer_three_zero_two_fork
