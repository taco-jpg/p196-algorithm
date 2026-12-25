import P196.W20ScalarT240.Terminal25ThirdProfile
import P196.W20ScalarT240.Terminal28ThirdDomain

/-!
A thin composition of the exact original28 two-case domain with the
conditional actual25/26/27 inverse. The public conclusion is unconditional
under original caps and the independent offset. Both imported research
theorems remain pending native verification. No inverse is reproved here.
-/
namespace W20ScalarT240.Terminal25To28ThirdProfile
open JointChargeSupport
set_option autoImplicit false
set_option Elab.async false

/-- Four correlated actual25..28 third-coefficient histories from original caps. -/
theorem caps_phase25_to28_third_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    :
    let q := (rows.getD (b+25) []).getD 2 0
    let c := highCarry (b+25) (rows.getD (b+25) []) 3
    let x := (rows.getD (b+26) []).getD 2 0
    let y := (rows.getD (b+27) []).getD 2 0
    let d := highCarry (b+27) (rows.getD (b+27) []) 3
    let R := (rows.getD (b+28) []).getD 2 0
    (R=13 ∧ y=6 ∧ d=0 ∧
      ((q=10 ∧ c=0 ∧ x=1) ∨ (q=14 ∧ c=1 ∧ x=10))) ∨
    (R=18 ∧ y=8 ∧ d=1 ∧
      ((q=11 ∧ c=0 ∧ x=3) ∨ (q=15 ∧ c=1 ∧ x=12))) := by
  exact Terminal25ThirdProfile.caps_phase25_third_refined_profile width rows hc b hb
    (Terminal28ThirdDomain.caps_phase28_third_thirteen_or_eighteen width rows hc b hb)

#print axioms caps_phase25_to28_third_profile
end W20ScalarT240.Terminal25To28ThirdProfile
