import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwoTwentyEightHighThreeActualHeads
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirteenActualTwentyThreeSixSecondTen

/-! The existing same-Q phase22 row family supplies the actual phase25
prefix5,9,10 in its head-six arm. Both low pairs remain; the high pairs
are incompatible with the already supplied actual phase25 head5.
This is a structural projection of the fixed tables, with no inverse
search or new numerical classifier. Both complete physical parents are
retained, and the surviving conclusion is actual phase21 second10.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseTwentyFourTwentyEightHighThreeRows
open PhaseTwentyTwoTwentyEightHighThreeRows
open PhaseTwentyTwoTwentyEightHighThreePhysical
open PhaseTwentyTwoTwentyEightHighThreeActualHeads
open PhaseThirteenActualTwentyThreeSixSecondTen
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTwentyTwoTwentyEightHighThreeSixSecondTen

private theorem take_eight_three_cells
    (X : List Nat) (a b c : Nat) (U : List Nat)
    (hTake : X.take 8=a::b::c::U) :
    ∃ S, X=a::b::c::S := by
  cases X with
  | nil => cases hTake
  | cons x X =>
    have hx : x=a := (List.cons.inj hTake).1
    have hX : X.take 7=b::c::U := (List.cons.inj hTake).2
    cases X with
    | nil => cases hX
    | cons y Y =>
      have hy : y=b := (List.cons.inj hX).1
      have hY : Y.take 6=c::U := (List.cons.inj hX).2
      cases Y with
      | nil => cases hY
      | cons z Z =>
        have hz : z=c := (List.cons.inj hY).1
        exact ⟨Z,by rw [hx,hy,hz]⟩

private theorem high_pairs_phase25_head
    (T X : List Nat)
    (hPair : (T.take 8,X.take 8)∈highThreePhase24HighPairs) :
    X.headD 0=7 := by
  have hp := List.mem_map_of_mem
    (f := fun tx : List Nat × List Nat => tx.2.headD 0) hPair
  have h7 : (X.take 8).headD 0=7 := by
    simpa only [highThreePhase24HighPairs,List.map,List.mem_cons,
      List.not_mem_nil,List.headD_cons,or_false,or_self] using hp
  have hsame : (X.take 8).headD 0=X.headD 0 := by
    cases X <;> rfl
  exact hsame.symm.trans h7

theorem high_three_phase22_low_six_origin
    (Q : Nat → List Nat) (R : List Nat)
    (hParent : Phase29HighThreePhase22Rows Q R)
    (h25head : (Q 25).headD 0=5) :
    Phase29HighThreePhase22Rows Q R ∧
      (exitCarry (Q 28).reverse 1=0 ∧
        ((Q 27).take 8,(Q 25).take 8)∈highThreePhase22LowPairs) ∧
      ∃ S, Q 25=5::9::10::S := by
  have hLow : exitCarry (Q 28).reverse 1=0 ∧
      ((Q 27).take 8,(Q 25).take 8)∈highThreePhase22LowPairs := by
    rcases hParent.2.2 with hLow|hHigh
    · exact hLow
    · have h7 := high_pairs_phase25_head (Q 27) (Q 25) hHigh.2
      exact False.elim ((by decide : (5 : Nat)≠7) (h25head.symm.trans h7))
  have hPrefix : ∃ S, Q 25=5::9::10::S := by
    have hPair := hLow.2
    simp only [highThreePhase22LowPairs,List.mem_cons,List.not_mem_nil,
      or_false,Prod.mk.injEq] at hPair
    rcases hPair with ⟨_,hx⟩|⟨_,hx⟩
    · exact take_eight_three_cells (Q 25) 5 9 10 [11,10,11,10,13] hx
    · exact take_eight_three_cells (Q 25) 5 9 10 [11,10,11,15,7] hx
  exact ⟨hParent,hLow,hPrefix⟩

theorem returning_high_three_six_second_ten_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (h29 : Q 29=highThreeTargetPrefix++R)
    (h23head : (Q 23).headD 0=6) :
    (    ((   ((Q 14=N152CarrySeparation.NeutralRunInverse.aligned (Q 13) 0 0 ∧
      exitCarry (Q 13) 0=0 ∧ exitCarry (Q 13).reverse 0=0) ∧
      ∃ B, PhaseFifteenNineteenHeadTrace Q (Q 13) B ∧
        (Q 19).headD 0=13) ∧
      PhaseNineteenHeadTrace Q (Q 18) ∧
      (Q 19).headD 0=13 ∧ exitCarry (Q 19).tail.reverse 0=0 ∧
      (Q 21).headD 0=7) ∧
      PhaseTwentyThreeTwentySevenTrace Q (Q 23) ∧
      PhaseTwentySevenThirtyOneTrace Q (Q 27) ∧
      PhaseThirtyOneThirtyEightTrace Q ∧
      PhaseThirtyThreeHeadState ((Q 33).headD 0)
        (exitCarry (Q 33).tail.reverse 1)
        ((Q 35).headD 0) (exitCarry (Q 35).tail.reverse 1) ∧
      ((Q 33).headD 0=9 → exitCarry (Q 34).tail.reverse 1=1) ∧
      Q 31≠[] ∧
      PhaseThirtyOneHeadState ((Q 31).headD 0)
        (exitCarry (Q 31).tail.reverse 0) ((Q 33).headD 0) ∧
      (Q 29).headD 0≠9 ∧
      PhaseTwentyThreeHeadState ((Q 23).headD 0)
        (exitCarry (Q 23).tail.reverse 1)
        ((Q 25).headD 0) (exitCarry (Q 25).tail.reverse 0)
        ((Q 27).headD 0) (exitCarry (Q 27).tail.reverse 1)
        ((Q 29).headD 0) ∧
      ((Q 29).headD 0=10 ∨ (Q 29).headD 0=14) ∧
      exitCarry (Q 25).tail.reverse 0=1) ∧
      Phase29HighThreePhase22Rows Q R ∧ ActualPhase29TenHeads Q) ∧
      (exitCarry (Q 28).reverse 1=0 ∧
        ((Q 27).take 8,(Q 25).take 8)∈highThreePhase22LowPairs) ∧
      ∃ S, Q 25=5::9::10::S ∧
        (    (    ((   ((Q 14=N152CarrySeparation.NeutralRunInverse.aligned (Q 13) 0 0 ∧
      exitCarry (Q 13) 0=0 ∧ exitCarry (Q 13).reverse 0=0) ∧
      ∃ B, PhaseFifteenNineteenHeadTrace Q (Q 13) B ∧
        (Q 19).headD 0=13) ∧
      PhaseNineteenHeadTrace Q (Q 18) ∧
      (Q 19).headD 0=13 ∧ exitCarry (Q 19).tail.reverse 0=0 ∧
      (Q 21).headD 0=7) ∧
      PhaseTwentyThreeTwentySevenTrace Q (Q 23) ∧
      PhaseTwentySevenThirtyOneTrace Q (Q 27) ∧
      PhaseThirtyOneThirtyEightTrace Q ∧
      PhaseThirtyThreeHeadState ((Q 33).headD 0)
        (exitCarry (Q 33).tail.reverse 1)
        ((Q 35).headD 0) (exitCarry (Q 35).tail.reverse 1) ∧
      ((Q 33).headD 0=9 → exitCarry (Q 34).tail.reverse 1=1) ∧
      Q 31≠[] ∧
      PhaseThirtyOneHeadState ((Q 31).headD 0)
        (exitCarry (Q 31).tail.reverse 0) ((Q 33).headD 0) ∧
      (Q 29).headD 0≠9 ∧
      PhaseTwentyThreeHeadState ((Q 23).headD 0)
        (exitCarry (Q 23).tail.reverse 1)
        ((Q 25).headD 0) (exitCarry (Q 25).tail.reverse 0)
        ((Q 27).headD 0) (exitCarry (Q 27).tail.reverse 1)
        ((Q 29).headD 0) ∧
      ((Q 29).headD 0=10 ∨ (Q 29).headD 0=14) ∧
      exitCarry (Q 25).tail.reverse 0=1) ∧
      ∃ B, PhaseFifteenNineteenHeadTrace Q (Q 13) B ∧
        PhaseTwentyThreeTwentySevenTrace Q (Q 23) ∧
        PhaseTwentyOneSixSecondState (Q 21) (Q 22)) ∧
      PhaseTwentyTwentyThreeTrace Q (Q 20) ∧
      Q 25=5::9::10::S ∧
      (Q 21).tail.headD 0=10 ∧ exitCarry (Q 21).tail.tail.reverse 1=0) := by
  have hJoint := returning_high_three_joint_actual_sources Q h R h29
  have h25head : (Q 25).headD 0=5 := by
    rcases hJoint.2.2 with hSix|hSeven
    · exact hSix.2.2.1
    · exact False.elim ((by decide : (6 : Nat)≠7) (h23head.symm.trans hSeven.1))
  have hPrefix := high_three_phase22_low_six_origin Q R hJoint.2.1 h25head
  obtain ⟨S,h25word⟩ := hPrefix.2.2
  have h10 : (Q 29).headD 0=10 := by
    simpa only [highThreeTargetPrefix,List.cons_append,List.headD_cons] using
      congrArg (fun L : List Nat => L.headD 0) h29
  have hNew := returning_phase23_six_nine_ten_second_ten_sources
    Q h h10 h23head S h25word
  exact ⟨hJoint,hPrefix.2.1,S,h25word,hNew⟩

#print axioms take_eight_three_cells
#print axioms high_pairs_phase25_head
#print axioms high_three_phase22_low_six_origin
#print axioms returning_high_three_six_second_ten_sources
end PhaseTwentyTwoTwentyEightHighThreeSixSecondTen
end UniformCapLeftTailDynamics
