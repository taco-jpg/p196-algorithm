import P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwelveOneTwoFour
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwelveSixThirteenPhysical
import P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwoThreePhysical

/-! Combine the earlier exclusions on one original phase15 witness.
Both surviving branches retain the original later traces and actual ports. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTenFourteenPrefix PhaseTwelvePrefix PhaseFifteenNineteenHead
open PhaseTwelveSixThirteenExclusion PhaseTenTwoThreeExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Apply both head10 exclusions to the same B from the existing
six-state producer. No second existential witness is selected. -/
theorem returning_phase10_head_ten_two_seven
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14])
    (P B : List Nat) (hrow12 : Q 12=P++[2])
    (htrace : PhaseFifteenNineteenHeadTrace Q (phase12Prefix P) B)
    (hB10 : B.headD 0=10)
    (hearly : PhaseThirteenHeadSecondState ((Q 13).headD 0)
      ((Q 13).tail.headD 0) (B.headD 0)) :
    (Q 13).headD 0=2 ∧ (Q 13).tail.headD 0=7 := by
  obtain ⟨_,hrow13,_,_,_,hrow14⟩ :=
    returning_phase12_two_fourteen_prefix Q h P hrow12
  rcases hearly with ⟨_,hcases⟩|⟨h12,_⟩
  · rcases hcases with ⟨h2,h3⟩|⟨h2,h7⟩|⟨h6,h13⟩
    · exact False.elim (returning_phase10_head_ten_two_three_rejected
        Q h R z hz hrow10 (phase12Prefix P) B hrow13 hrow14
        htrace hB10 h2 h3)
    · exact ⟨h2,h7⟩
    · exact False.elim (returning_phase12_head_ten_six_thirteen_rejected
        Q h P B hrow12 htrace hB10 h6 h13)
  · exact False.elim ((by decide : (10:Nat)≠12) (hB10.symm.trans h12))

abbrev PhaseTenEarlyTwoBranchTrace
    (Q : Nat → List Nat) (V B : List Nat) : Prop :=
  PhaseFifteenNineteenHeadTrace Q V B ∧
    (((Q 19).headD 0,(Q 17).headD 0,exitCarry (Q 17).tail.reverse 1,
        B.headD 0,exitCarry B.tail.reverse 1)=(13,4,0,10,0) ∨
     ((Q 19).headD 0,(Q 17).headD 0,exitCarry (Q 17).tail.reverse 1,
        B.headD 0,exitCarry B.tail.reverse 1)=(13,9,0,12,1)) ∧
    ((B.headD 0=10 ∧ PhaseFifteenHeadTenSecond Q V) ∨
     (B.headD 0=12 ∧ PhaseFifteenHeadTwelveSecond Q V)) ∧
    PhaseThirteenHeadSecondState ((Q 13).headD 0)
      ((Q 13).tail.headD 0) (B.headD 0) ∧
    PhaseTwentyThreeTwentySevenTrace Q (Q 23) ∧
    PhaseTwentySevenThirtyOneTrace Q (Q 27) ∧
    PhaseThirtyOneThirtyEightTrace Q ∧
    PhaseTwentyThreeHeadState ((Q 23).headD 0)
      (exitCarry (Q 23).tail.reverse 1)
      ((Q 25).headD 0) (exitCarry (Q 25).tail.reverse 0)
      ((Q 27).headD 0) (exitCarry (Q 27).tail.reverse 1)
      ((Q 29).headD 0) ∧
    (Q 13).headD 0=2 ∧
    ((B.headD 0=10 ∧ (Q 13).tail.headD 0=7 ∧
        PhaseFifteenHeadTenSecond Q V) ∨
      PhaseTenTwelveOneTwoFourTrace Q V B)

/-- Select B once from the existing producer and strengthen its early
six alternatives to two, preserving every existing later trace. -/
theorem returning_phase10_two_early_branch_states
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14]) :
    let V := phase12Prefix
      (N152CarrySeparation.NeutralRunInverse.aligned (phase10Prefix R z) 1 1)
    ∃ B, PhaseTenEarlyTwoBranchTrace Q V B := by
  let P := N152CarrySeparation.NeutralRunInverse.aligned (phase10Prefix R z) 1 1
  let V := phase12Prefix P
  obtain ⟨_,_,_,_,_,hrow12,_⟩ :=
    returning_phase10_two_sided_prefix Q h R z hz hrow10
  have h12 : Q 12=P++[2] := hrow12
  obtain ⟨B,htrace,hrows,hpaired,hearly,h23,h27,h31,hs23,htwelve⟩ :=
    returning_phase10_twelve_one_two_four_states Q h R z hz hrow10
  have hfinal : (Q 13).headD 0=2 ∧
      ((B.headD 0=10 ∧ (Q 13).tail.headD 0=7 ∧
          PhaseFifteenHeadTenSecond Q V) ∨
        PhaseTenTwelveOneTwoFourTrace Q V B) := by
    rcases hpaired with ⟨hb10,he⟩|⟨hb12,he⟩
    · obtain ⟨h2,h7⟩ := returning_phase10_head_ten_two_seven
        Q h R z hz hrow10 P B h12 htrace hb10 hearly
      exact ⟨h2,Or.inl ⟨hb10,h7,he⟩⟩
    · have ht := htwelve hb12
      have hs := ht
      rcases hs with ⟨_,_,_,_,_,_,_,h2,_⟩
      exact ⟨h2,Or.inr ht⟩
  exact ⟨B,htrace,hrows,hpaired,hearly,h23,h27,h31,hs23,hfinal.1,hfinal.2⟩

#print axioms returning_phase10_head_ten_two_seven
#print axioms returning_phase10_two_early_branch_states
end UniformCapLeftTailDynamics
