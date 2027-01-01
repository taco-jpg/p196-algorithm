import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeSameJ
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.ShiftedNinePrefix

/-! The SAME phase52 suffix with head5 has a forced following inlet1
outlet. A literal leading14 bridges the true low1/high1 residual to
the existing shifted-nine theorem. The complete terminal10 is retained. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseThirtyThreeTwelveCoupledTrace PhaseFortySixFiftyComplete
open PhaseFiftyHeadExclusion PhaseFortySevenFollowingPorts
open PhaseFortyThreeSixSources PhaseFortyThreeThreeSources
open PhaseFortyThreeThreeRefinement PhaseThirtyNineFiveSixSources
open PhaseFortyThreeThreeLater PhaseFortyThreeThreeLaterRows
open PhaseFiftyOneFiftyThreeComplete PhaseFortyThreeThreeHeadSeven
open PhaseFortyThreeThreeSameJ
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeThreeFiveFollowing

private theorem reverse_one_nine_residual (D : List Nat) (p : Nat) :
    (List.zipWith (·+·) (digits D 1++[p])
      (9::(digits D.reverse 1).reverse)).reverse =
    List.zipWith (·+·) (digits D.reverse 1++[9])
      (p::(digits D 1).reverse) := by
  have hlen : (digits D 1++[p]).length =
      (9::(digits D.reverse 1).reverse).length := by
    simp [digits_length]
  rw [List.reverse_zipWith hlen]
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.reverse_reverse,List.nil_append,List.singleton_append]
  rw [List.zipWith_comm]
  congr 1
  funext a b
  exact Nat.add_comm _ _

private theorem shifted_nine_fourteen_bridge
    (D : List Nat) (hD : bounded D) :
    ShiftedNinePrefix.word (14::D.reverse) 6 =
      10::(List.zipWith (·+·) (digits D 1++[4+exitCarry D 1])
        (9::(digits D.reverse 1).reverse)).reverse := by
  have hf : exitCarry D 1≤1 := exit_bound D 1 (by decide) hD
  have hm : (14+exitCarry D 1)%10=4+exitCarry D 1 := by omega
  rw [reverse_one_nine_residual]
  simp only [ShiftedNinePrefix.word,List.reverse_cons,List.reverse_reverse,
    digits_append,digits,exitCarry,List.reverse_append,List.reverse_cons,
    List.reverse_nil,List.nil_append,List.singleton_append,List.cons_append,
    List.zipWith_cons_cons,hm,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
    Nat.zero_add]

private theorem phase52_nine_zero_factor
    (D : List Nat) (hD0 : exitCarry D.reverse 1=0) :
    phase52FifteenResidual (9::D)=
      5::List.zipWith (·+·) (digits D 1++[4+exitCarry D 1])
        (9::(digits D.reverse 1).reverse) := by
  have hrev : exitCarry (9::D).reverse 1=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hD0,
      Nat.reduceAdd,Nat.reduceDiv]
  have hhi : (digits (9::D).reverse 1).reverse =
      9::(digits D.reverse 1).reverse := by
    simp only [List.reverse_cons,digits_append,digits,List.reverse_append,
      List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,
      hD0,Nat.reduceAdd,Nat.reduceMod]
  simp only [phase52FifteenResidual,hhi,hrev,digits,exitCarry,
    List.cons_append,List.zipWith_cons_cons,Nat.reduceAdd,Nat.reduceMod,
    Nat.reduceDiv,Nat.zero_add]

/-- The actual terminal10 preserves inlet1 after reversal. Both D and R
may be empty in the statement; no width or additional port is assumed. -/
theorem phase52_nine_five_following
    (D R : List Nat) (hD : bounded D) (hR : bounded R)
    (hmap : phase52FifteenResidual (9::D)=(5::R)++[10]) :
    phase52FifteenResidual (9::D)=(5::R)++[10] ∧
      exitCarry D.reverse 1=0 ∧ exitCarry R.reverse 1=1 := by
  have hh := congrArg (fun A : List Nat => A.headD 0) hmap
  have hhead : 5+exitCarry (9::D).reverse 1=5 := by
    simpa only [phase52FifteenResidual,digits,List.cons_append,
      List.zipWith_cons_cons,List.headD_cons,Nat.reduceAdd,Nat.reduceMod,
      Nat.zero_add] using hh
  have hrev : exitCarry (9::D).reverse 1=0 := by omega
  have hD0 : exitCarry D.reverse 1=0 := by
    have hq : (9+exitCarry D.reverse 1)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hrev
    omega
  let F := List.zipWith (·+·) (digits D 1++[4+exitCarry D 1])
    (9::(digits D.reverse 1).reverse)
  have hcat : 5::F=5::(R++[10]) := by
    simpa only [F,List.cons_append] using
      (phase52_nine_zero_factor D hD0).symm.trans hmap
  have hF : F=R++[10] := (List.cons.inj hcat).2
  have hbridge :
      ShiftedNinePrefix.word (14::D.reverse) 6 =
        10::(R++[10]).reverse := by
    have hstep := shifted_nine_fourteen_bridge D hD
    change ShiftedNinePrefix.word (14::D.reverse) 6=10::F.reverse at hstep
    rw [hF] at hstep
    exact hstep
  have hsource : bounded (14::D.reverse) := by
    intro x hx
    rcases List.mem_cons.mp hx with hx14|hxD
    · rcases hx14 with rfl
      decide
    · exact hD x (List.mem_reverse.mp hxD)
  have hsource0 : exitCarry (14::D.reverse) 0=0 := by
    simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hD0
  have htarget : bounded (ShiftedNinePrefix.word (14::D.reverse) 6) := by
    intro x hx
    rw [hbridge] at hx
    rcases List.mem_cons.mp hx with hx10|hxTail
    · rcases hx10 with rfl
      decide
    · have hm : x∈R++[10] := List.mem_reverse.mp hxTail
      rcases List.mem_append.mp hm with hxR|hx10
      · exact hR x hxR
      · have heq : x=10 := by
          simpa only [List.mem_cons,List.not_mem_nil,or_false] using hx10
        rcases heq with rfl
        decide
  have hone := ShiftedNinePrefix.source_zero_target_one
    (14::D.reverse) 6 hsource hsource0 htarget
  have hR1 : exitCarry R.reverse 1=1 := by
    simpa only [hbridge,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,exitCarry,Nat.reduceAdd,
      Nat.reduceDiv] using hone
  exact ⟨hmap,hD0,hR1⟩

/-- Preserve all eleven previous predicates on the SAME Q. The new
conditional concerns the literal following suffix of the actual Q53. -/
theorem returning_phase43_three_five_following
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk3 : (Q 43).tail.headD 0=3) :
    Head12CompleteTrace Q ∧ FiftyHeadTrace Q ∧ FortySevenPortTrace Q ∧
      FortyThreeSixSourceTrace Q ∧ FortyThreeThreeTrace Q ∧
      FiveSixSecondRows ((Q 39).tail.headD 0)
        (exitCarry (Q 39).tail.tail.reverse 1)
        ((Q 41).tail.headD 0) (exitCarry (Q 41).tail.tail.reverse 1)
        ((Q 43).tail.headD 0) ∧ ThreeActualTrace Q ∧ ThreeLaterTrace Q ∧ ThreeLaterHeadTrace Q ∧ ThreeHeadSevenTrace Q ∧ ThreeSameJTrace Q ∧
      ((Q 53).tail.headD 0=5 →
        exitCarry (Q 53).tail.tail.reverse 1=1) := by
  have hprior := returning_phase43_three_same_j Q h hsix hp hk3
  obtain ⟨hHead12,h50,h47,hSix,hThree,hSixRows,hActual,hLater,hHeads,
    hSeven,hSame⟩ := hprior
  have hfollowing : (Q 53).tail.headD 0=5 →
      exitCarry (Q 53).tail.tail.reverse 1=1 := by
    intro h5
    obtain ⟨z,R,X,J,Y,S,h49,h50word,h51,h52,h53,hR,hRne,hX,hJ,hJne,
      hY,hYne,hS,hSne,hJf,hJr,hSr,hzr,hXword,hYword,hmap50,hmap52,
      hrows52,hrows50,hS9⟩ := hSame
    have hS5 : S.headD 0=5 := by
      simpa only [h53,List.tail_cons] using h5
    have hY9 : Y.headD 0=9 := by
      rcases hrows52 with hr|hr|hr|hr|hr|hr|hr|hr|hr <;> omega
    cases Y with
    | nil => exact False.elim (hYne rfl)
    | cons y D =>
      have hy9 : y=9 := hY9
      rcases hy9 with rfl
      cases S with
      | nil => exact False.elim (hSne rfl)
      | cons s T =>
        have hs5 : s=5 := hS5
        rcases hs5 with rfl
        have hD : bounded D := by
          intro x hx
          exact hY x (List.mem_cons_of_mem 9 hx)
        have hT : bounded T := by
          intro x hx
          exact hS x (List.mem_cons_of_mem 5 hx)
        have hraw := phase52_nine_five_following D T hD hT hmap52
        simpa only [h53,List.tail_cons] using hraw.2.2
  exact ⟨hHead12,h50,h47,hSix,hThree,hSixRows,hActual,hLater,hHeads,
    hSeven,hSame,hfollowing⟩

#print axioms phase52_nine_five_following
#print axioms returning_phase43_three_five_following
end PhaseFortyThreeThreeFiveFollowing
end UniformCapLeftTailDynamics
