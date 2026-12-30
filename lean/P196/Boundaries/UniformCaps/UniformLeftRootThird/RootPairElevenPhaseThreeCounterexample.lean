import P196.Boundaries.UniformCaps.UniformLeftTailTemporal.Countermodel

/-! A concrete counterexample to the proposed three-edge root-(11,2)
third-cell domain. This concerns TwoTailStep only; no full physical
returning cap or P196 conclusion is asserted. -/
namespace N76UniformLeftRootThird
open N76UniformLeftTailTemporal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem root_eleven_phase_three_zero_counterexample :
    TwoTailStep true false 2 11 2 0 0 2 4 ∧
    TwoTailStep false false 4 2 4 0 0 4 8 ∧
    TwoTailStep true false 8 4 8 0 0 4 12 ∧
    ((12 : Nat)=12 ∨ (12 : Nat)=16) ∧
    ¬ ((0 : Nat)∈([1,3,5,7,10,12,14,16] : List Nat)) := by
  unfold TwoTailStep
  decide +kernel

theorem proposed_root_eleven_phase_three_domain_false :
    ¬ (∀ (w0 k0 z1 x1 w1 k1 z2 x2 w2 k2 z3 x3 : Nat),
      TwoTailStep true false 2 11 2 w0 k0 z1 x1 →
      TwoTailStep false false 4 z1 x1 w1 k1 z2 x2 →
      TwoTailStep true false 8 z2 x2 w2 k2 z3 x3 →
      (x3=12 ∨ x3=16) →
      w0∈([1,3,5,7,10,12,14,16] : List Nat)) := by
  intro h
  rcases root_eleven_phase_three_zero_counterexample with ⟨h0,h1,h2,hd,hn⟩
  exact hn (h 0 0 2 4 0 0 4 8 0 0 4 12 h0 h1 h2 hd)

#print axioms root_eleven_phase_three_zero_counterexample
#print axioms proposed_root_eleven_phase_three_domain_false
end N76UniformLeftRootThird
