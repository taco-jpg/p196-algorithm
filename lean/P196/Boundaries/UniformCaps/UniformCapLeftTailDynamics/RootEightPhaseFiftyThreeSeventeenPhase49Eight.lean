import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenEarlierPrefix
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyEightFortyNineStateTwo

/-! The SAME complete phase51 prefix record has only the phase49
second8 row. The original Returning history, literal phase48 state
suffix [4,10], full phase50/52 maps and all prior records remain.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseFiftyThreeSeventeenEarlierPrefix PhaseFortyEightFortyNineStateTwo
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFiftyThreeSeventeenPhase49Eight

private theorem head_seventeen_word (W : List Nat)
    (hh : W.headD 0=17) : W=17::W.tail := by
  cases W with
  | nil =>
    have hz : (0:Nat)=17 := hh
    exact False.elim ((by decide : ¬((0:Nat)=17)) hz)
  | cons w A =>
    have hw : w=17 := hh
    simpa only [List.tail_cons,hw]

structure SeventeenPhase49EightData
    (Q : Nat → List Nat) (C X : List Nat) : Prop where
  earlier : SeventeenPhase51PrefixData Q C X
  phase48 : ReturningPhase49StateTwoData Q
  word49 : Q 49=7::8::(Q 49).drop 2
  bounded49_tail : bounded ((Q 49).drop 2)
  reverse49_tail : exitCarry ((Q 49).drop 2).reverse 0=1
  word50 : Q 50=15::17::(Q 50).drop 2
  head50_tail : (Q 50).tail.headD 0=17

theorem phase51_prefix_forces_phase49_eight
    (Q : Nat → List Nat) (C X : List Nat)
    (h : SeventeenPhase51PrefixData Q C X) :
    SeventeenPhase49EightData Q C X := by
  have hKeep : SeventeenPhase51PrefixData Q C X := h
  have hState := returning_phase49_state_two Q h.returning
  have hWords : ∃ z R V, Q 49=7::z::R ∧ Q 50=15::V := by
    obtain ⟨z,s,t,q,a,d,R,V,J,Y,S,T,W,B,h49,h50,_⟩ := h.earlier
    exact ⟨z,R,V,h49,h50⟩
  obtain ⟨z,R,V,h49,h50⟩ := hWords
  have hDrop49 : (Q 49).drop 2=R := by
    simp only [h49,List.drop]
  have hR : bounded R := fun x hx => hState.bounded49 x
    (by rw [h49]; exact List.mem_cons_of_mem 7 (List.mem_cons_of_mem z hx))
  have hSelected : z=8 ∧ exitCarry R.reverse 0=1 ∧ V.headD 0=17 := by
    rcases h.rows49_50 with hFour|hEight
    · have h4 : z=4 ∧ exitCarry R.reverse 0=0 ∧ V.headD 0=8 := by
        simpa only [h49,h50,List.tail_cons,List.headD_cons,List.drop] using hFour
      have hWord : Q 49=7::4::R := by simpa only [h4.1] using h49
      exact False.elim (returning_phase49_seven_four_impossible Q R
        h.returning hWord h4.2.1)
    · simpa only [h49,h50,List.tail_cons,List.headD_cons,List.drop] using hEight
  have hWord49 : Q 49=7::8::(Q 49).drop 2 := by
    simpa only [hSelected.1,hDrop49] using h49
  have hVWord := head_seventeen_word V hSelected.2.2
  have hWord50 : Q 50=15::17::V.tail :=
    h50.trans (congrArg (fun W : List Nat => 15::W) hVWord)
  have hDrop50 : (Q 50).drop 2=V.tail := by
    simp only [hWord50,List.drop]
  refine ⟨hKeep,hState,hWord49,?_,?_,?_,?_⟩
  · simpa only [hDrop49] using hR
  · simpa only [hDrop49] using hSelected.2.1
  · simpa only [hDrop50] using hWord50
  · simpa only [h50,List.tail_cons] using hSelected.2.2

#print axioms phase51_prefix_forces_phase49_eight
end PhaseFiftyThreeSeventeenPhase49Eight
end UniformCapLeftTailDynamics
