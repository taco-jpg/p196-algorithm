import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwentyNineFourteenEdges
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwentyThreeHeadPhysical

/-! The head14 exclusion is applied on the original returning family.
The original phase15 B and all earlier and later full-word traces are
retained; no projected state is asserted to be physically realizable. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTwelvePrefix PhaseSixteenPrefix PhaseTwentyPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem returning_phase12_two_phase29_ten_trace
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2]) :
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
          List (Nat × Nat × Nat × Nat × Nat × Nat))) := by
  obtain ⟨B,htrace,hnot14,hnot9,hrows,h19head,h21head,h19tail,h21tail,
      h23,h27,h25,h31,h33,hq34,h31ne,hs31,h29ne,h29cases,hs23,h25tail⟩ :=
    returning_phase12_two_phase23_head_states Q h P hrow12
  have h20 := returning_phase20_twenty_three_prefix Q h (Q 20) rfl
  rcases h20 with ⟨_,_,_,_,h22,_,_,h22b,hm22,_,_⟩
  have h22head : (Q 22).headD 0=15 := by
    cases he : Q 21 with
    | nil =>
      have hz : (0:Nat)=7 := by simpa only [he,List.headD_nil] using h21head
      omega
    | cons a T =>
      have ha : a=7 := by simpa only [he,List.headD_cons] using h21head
      have hc : exitCarry T.reverse 1=1 := by
        simpa only [he,List.tail_cons] using h21tail
      rw [h22,he,aligned_cons]
      simp only [List.headD_cons,ha,hc,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod]
  have h29not14 := phase29_fourteen_head_excluded Q h22b h22head hm22
    h23 h27 hs31 hs23
  have h29ten : (Q 29).headD 0=10 := by
    rcases h29cases with h10|h14
    · exact h10
    · exact False.elim (h29not14 h14)
  have htwo :
      (((Q 23).headD 0,exitCarry (Q 23).tail.reverse 1,
          (Q 25).headD 0,exitCarry (Q 25).tail.reverse 0,
          (Q 27).headD 0,exitCarry (Q 27).tail.reverse 1)∈
        ([(6,0,5,1,1,0),(7,0,7,1,5,1)] :
          List (Nat × Nat × Nat × Nat × Nat × Nat))) := by
    have ht := hs23
    simp only [PhaseTwentyThreeHeadState,List.mem_cons,List.not_mem_nil,
      or_false,Prod.mk.injEq] at ht
    rcases ht with ⟨hp,hc,hb,hd,ha,hk,_⟩|⟨_,_,_,_,_,_,hz⟩|
      ⟨hp,hc,hb,hd,ha,hk,_⟩|⟨_,_,_,_,_,_,hz⟩
    · exact List.mem_cons.mpr (Or.inl (by rw [hp,hc,hb,hd,ha,hk]))
    · omega
    · exact List.mem_cons.mpr (Or.inr
        (List.mem_singleton.mpr (by rw [hp,hc,hb,hd,ha,hk])))
    · omega
  exact ⟨B,htrace,hnot14,hnot9,hrows,h19head,h21head,h19tail,h21tail,
    h23,h27,h25,h31,h33,hq34,h31ne,hs31,h29ten,hs23,h25tail,htwo⟩

#print axioms returning_phase12_two_phase29_ten_trace
end UniformCapLeftTailDynamics
