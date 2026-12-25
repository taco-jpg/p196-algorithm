import P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwoFourPrefix
import P196.UniformCapLeftTailDynamics.RootEightPhaseTenSixFourteenExclusion

/-! Combine the two earlier obstructions on the original phase15 witness.
The head12 branch keeps its entire phase11 remainder and four actual
third-cell states. No returning witness or free carry is introduced. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTenFourteenPrefix PhaseTwelvePrefix PhaseTenSixFourteenExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev PhaseTenTwelveOneTwoFourTrace
    (Q : Nat → List Nat) (V B : List Nat) : Prop :=
  Q 13=V ∧
    Q 14=N152CarrySeparation.NeutralRunInverse.aligned V 0 0 ∧
    B.headD 0=12 ∧
    PhaseFifteenNineteenHeadTrace Q V B ∧
    PhaseFifteenTwelveOneSecondTrace Q B ∧
    PhaseFifteenHeadTwelveSecond Q V ∧
    PhaseFifteenHeadTwoThirdTrace Q B ∧
    (Q 13).headD 0=2 ∧ (Q 13).tail.headD 0=4 ∧
    ∃ T, bounded T ∧ T≠[] ∧ exitCarry T.reverse 1=1 ∧
      Q 11=(9::11::T)++[10] ∧
      Q 12=(0::4::N152CarrySeparation.NeutralRunInverse.aligned T 1 1)++[2] ∧
      HeadTwoFourThirdState ((Q 13).tail.tail.headD 0)
        (exitCarry (Q 13).tail.tail.tail.reverse 0)
        ((Q 14).tail.tail.headD 0)
        (exitCarry (Q 14).tail.tail.reverse 0) (B.tail.headD 0)

private theorem head_twelve_head_two
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14])
    (B : List Nat) (hB12 : B.headD 0=12)
    (hearly : PhaseThirteenHeadSecondState ((Q 13).headD 0)
      ((Q 13).tail.headD 0) (B.headD 0)) :
    (Q 13).headD 0=2 := by
  rcases hearly with ⟨h10,_⟩|⟨_,hcases⟩
  · exact False.elim ((by decide : (12:Nat)≠10) (hB12.symm.trans h10))
  · rcases hcases with ⟨h2,_⟩|⟨h2,_⟩|⟨h6,h14⟩
    · exact h2
    · exact h2
    · exact False.elim (returning_phase10_six_fourteen_rejected
        Q h R z hz hrow10 h6 h14)

/-- Apply both earlier exclusions to the given original B. The existing
six-state restriction supplies the phase13 alternatives; the full
head2/second4 producer supplies every surviving word and carry. -/
theorem returning_phase10_twelve_one_two_four_trace
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14])
    (V B : List Nat) (hrow13 : Q 13=V)
    (hrow14 : Q 14=N152CarrySeparation.NeutralRunInverse.aligned V 0 0)
    (htrace : PhaseFifteenNineteenHeadTrace Q V B)
    (hB12 : B.headD 0=12)
    (hearly : PhaseThirteenHeadSecondState ((Q 13).headD 0)
      ((Q 13).tail.headD 0) (B.headD 0))
    (hlater : PhaseFifteenTwelveOneSecondTrace Q B) :
    PhaseTenTwelveOneTwoFourTrace Q V B := by
  have hhead2 := head_twelve_head_two Q h R z hz hrow10 B hB12 hearly
  obtain ⟨ht,hl,he,hthird,hsecond,T,hT,hTne,hTr,h11,h12,hstates⟩ :=
    returning_phase10_twelve_one_head_two_four_prefix
      Q h R z hz hrow10 V B hrow13 hrow14 htrace hB12 hlater hhead2
  exact ⟨hrow13,hrow14,hB12,ht,hl,he,hthird,hhead2,hsecond,
    T,hT,hTne,hTr,h11,h12,hstates⟩

/-- The existing producer chooses B once. Its head10 alternative and all
later traces remain, while its head12 implication gains the complete
two-four prefix trace. All hypotheses refer to the same original Q. -/
theorem returning_phase10_twelve_one_two_four_states
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14]) :
    let V := phase12Prefix
      (N152CarrySeparation.NeutralRunInverse.aligned (phase10Prefix R z) 1 1)
    ∃ B, PhaseFifteenNineteenHeadTrace Q V B ∧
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
      (B.headD 0=12 → PhaseTenTwelveOneTwoFourTrace Q V B) := by
  obtain ⟨_,_,_,_,_,hrow12,_,hrow13,_,_,_,hrow14,_⟩ :=
    returning_phase10_two_sided_prefix Q h R z hz hrow10
  let P := N152CarrySeparation.NeutralRunInverse.aligned (phase10Prefix R z) 1 1
  have h12 : Q 12=P++[2] := hrow12
  have h13 : Q 13=phase12Prefix P := hrow13
  have h14 : Q 14=N152CarrySeparation.NeutralRunInverse.aligned
      (phase12Prefix P) 0 0 := hrow14
  obtain ⟨B,htrace,hrows,hpaired,hearly,h23,h27,h31,hs23,hlater⟩ :=
    returning_phase12_two_twelve_one_second_states Q h P h12
  refine ⟨B,htrace,hrows,hpaired,hearly,h23,h27,h31,hs23,?_⟩
  intro hB12
  exact returning_phase10_twelve_one_two_four_trace Q h R z hz hrow10
    (phase12Prefix P) B h13 h14 htrace hB12 hearly (hlater hB12)

#print axioms returning_phase10_twelve_one_two_four_trace
#print axioms returning_phase10_twelve_one_two_four_states
end UniformCapLeftTailDynamics
