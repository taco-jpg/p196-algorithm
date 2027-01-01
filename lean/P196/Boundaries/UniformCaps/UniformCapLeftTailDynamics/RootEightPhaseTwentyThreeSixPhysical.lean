import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwentyThreeSixEdges
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwentyNineFourteenPhysical

/-! The phase23 head-six support is applied to the original Q and the
original phase15 witness B. Every complete predecessor trace is kept. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTwelvePrefix PhaseSixteenPrefix PhaseTwentyPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem phase23_six_from_earlier_trace
    (Q : Nat → List Nat) (V B : List Nat)
    (htrace : PhaseFifteenNineteenHeadTrace Q V B)
    (h19head : (Q 19).headD 0=13)
    (h19tail : exitCarry (Q 19).tail.reverse 0=0)
    (h21head : (Q 21).headD 0=7)
    (h21tail : exitCarry (Q 21).tail.reverse 1=1)
    (h23 : PhaseTwentyThreeTwentySevenTrace Q (Q 23))
    (h23head : (Q 23).headD 0=6)
    (h23tail : exitCarry (Q 23).tail.reverse 1=0)
    (h25tail : exitCarry (Q 25).tail.reverse 0=1) :
    PhaseFifteenNineteenHeadTrace Q V B ∧
      PhaseTwentyThreeTwentySevenTrace Q (Q 23) ∧
      PhaseTwentyOneSixSecondState (Q 21) (Q 22) := by
  have ht := htrace
  rcases ht with ⟨_,_,h19,_⟩
  rcases h19 with ⟨_,h20,_⟩
  rcases h20 with ⟨hW,_,hA,hm20,hDform,_,_,hD,hm22,_,_⟩
  have hWhead :
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 19) 1 0).headD 0=7 := by
    cases he : Q 19 with
    | nil =>
      have hz : (0:Nat)=13 := by simpa only [he,List.headD_nil] using h19head
      omega
    | cons a T =>
      have ha : a=13 := by simpa only [he,List.headD_cons] using h19head
      have hc : exitCarry T.reverse 0=0 := by
        simpa only [he,List.tail_cons] using h19tail
      simp only [he,aligned_cons,List.headD_cons,ha,hc,
        Nat.reduceAdd,Nat.reduceMod]
  have ht23 := h23
  rcases ht23 with ⟨hC,_,_,_,_,hEform,hE,hm24,hZ,_⟩
  have hs := phase23_six_zero_second_support
    (N152CarrySeparation.NeutralRunInverse.aligned (Q 19) 1 0)
    (Q 21) (Q 22) (Q 23) (Q 24) (Q 25)
    hW hA hD hC hE hZ hWhead h21head h21tail hm20 hDform hm22
    h23head h23tail hEform hm24 h25tail
  exact ⟨htrace,h23,hs⟩

theorem returning_phase12_two_phase23_six_second_trace
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (hhead23 : (Q 23).headD 0=6) :
    let V := phase12Prefix P
    ∃ B, PhaseFifteenNineteenHeadTrace Q V B ∧
      B.headD 0≠14 ∧ B.headD 0≠9 ∧
      (((Q 19).headD 0,(Q 17).headD 0,exitCarry (Q 17).tail.reverse 1,
          B.headD 0,exitCarry B.tail.reverse 1)=(13,4,0,10,0) ∨
       ((Q 19).headD 0,(Q 17).headD 0,exitCarry (Q 17).tail.reverse 1,
          B.headD 0,exitCarry B.tail.reverse 1)=(13,9,0,12,1)) ∧
      (Q 19).headD 0=13 ∧ (Q 21).headD 0=7 ∧
      exitCarry (Q 19).tail.reverse 0=0 ∧
      exitCarry (Q 21).tail.reverse 1=1 ∧
      PhaseTwentyThreeTwentySevenTrace Q (Q 23) ∧
      PhaseTwentySevenThirtyOneTrace Q (Q 27) ∧
      PhaseTwentyFiveHeadState ((Q 25).headD 0) (exitCarry (Q 25).tail.reverse 0)
        ((Q 27).headD 0) (exitCarry (Q 27).tail.reverse 1) ((Q 29).headD 0) ∧
      PhaseThirtyOneThirtyEightTrace Q ∧
      PhaseThirtyThreeHeadState ((Q 33).headD 0) (exitCarry (Q 33).tail.reverse 1)
        ((Q 35).headD 0) (exitCarry (Q 35).tail.reverse 1) ∧
      ((Q 33).headD 0=9 → exitCarry (Q 34).tail.reverse 1=1) ∧
      Q 31≠[] ∧
      PhaseThirtyOneHeadState ((Q 31).headD 0) (exitCarry (Q 31).tail.reverse 0)
        ((Q 33).headD 0) ∧
      (Q 29).headD 0=10 ∧
      PhaseTwentyThreeHeadState ((Q 23).headD 0)
        (exitCarry (Q 23).tail.reverse 1)
        ((Q 25).headD 0) (exitCarry (Q 25).tail.reverse 0)
        ((Q 27).headD 0) (exitCarry (Q 27).tail.reverse 1)
        ((Q 29).headD 0) ∧
      exitCarry (Q 25).tail.reverse 0=1 ∧
      (((Q 23).headD 0,exitCarry (Q 23).tail.reverse 1,
          (Q 25).headD 0,exitCarry (Q 25).tail.reverse 0,
          (Q 27).headD 0,exitCarry (Q 27).tail.reverse 1)∈
        ([(6,0,5,1,1,0),(7,0,7,1,5,1)] :
          List (Nat × Nat × Nat × Nat × Nat × Nat))) ∧
      PhaseTwentyOneSixSecondState (Q 21) (Q 22) := by
  obtain ⟨B,htrace,hnot14,hnot9,hrows,h19head,h21head,h19tail,h21tail,
      h23,h27,h25,h31,h33,hq34,h31ne,hs31,h29ten,hs23,h25tail,htwo⟩ :=
    returning_phase12_two_phase29_ten_trace Q h P hrow12
  have h23zero : exitCarry (Q 23).tail.reverse 1=0 := by
    have ht := htwo
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at ht
    rcases ht with ⟨_,hz,_,_,_,_⟩|⟨_,hz,_,_,_,_⟩ <;> exact hz
  have hnew := phase23_six_from_earlier_trace Q (phase12Prefix P) B htrace
    h19head h19tail h21head h21tail h23 hhead23 h23zero h25tail
  exact ⟨B,htrace,hnot14,hnot9,hrows,h19head,h21head,h19tail,h21tail,
    h23,h27,h25,h31,h33,hq34,h31ne,hs31,h29ten,hs23,h25tail,htwo,hnew.2.2⟩

#print axioms phase23_six_from_earlier_trace
#print axioms returning_phase12_two_phase23_six_second_trace
end UniformCapLeftTailDynamics
