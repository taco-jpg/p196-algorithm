import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightSixteenTenTwelveExclusion
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
import Lean.PrivateName

/-! The complete phase36 outputs7,10,16 force reverse exit0 on the
same terminal4 remainder. The final zero-scan word is definitionally
the existing tenTwoPadZeroRemainder, so the accepted shifted-zero
obstruction is reused without a new induction or finite census. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
open PhaseFortyThreeSevenEightSixteenTenTwelveExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "seven_ten36_normal_step" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion.phase36_scan_normal_step))
macro "seven_ten36_nonterminal_step" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion.phase36_scan_nonterminal_step))
macro "seven_ten36_excess_cell" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyNinePrefixFilters
    `UniformCapLeftTailDynamics.PhaseThirtyNinePrefixFilters.excess_ten_cell))

namespace PhaseThirtySixSevenTenSixteenObstruction

theorem phase36_seven_ten_sixteen_tail_reverse_zero
    (G D : List Nat) (hG : bounded G) (hD : bounded D)
    (hcut : (7::10::16::D)++[4]=
      phase36Scan G 0 (3+exitCarry G.reverse 0)) :
    (7::10::16::D)++[4]=phase36Scan G 0 (3+exitCarry G.reverse 0) ∧
      exitCarry D.reverse 0=0 := by
  have hstart : phase36Scan G 0 (3+exitCarry G.reverse 0)=
      7::10::16::(D++[4]) := by
    simpa only [List.cons_append] using hcut.symm
  obtain ⟨g0,A0,hGword,hA0,hi1,hcut1,hstate1⟩ :=
    seven_ten36_normal_step G (10::16::(D++[4]))
      0 (3+exitCarry G.reverse 0) 3 7 hG (by decide)
      (by intro hn; cases hn) (by omega) (by decide) (by decide) hstart
  let i1 := (g0+0)/10
  let p1 := (g0+exitCarry A0.reverse 0)%10
  have hs1 : p1+i1=4+exitCarry A0.reverse 0 := by
    simpa only [Nat.reduceSub] using hstate1
  obtain ⟨g1,A1,hA0word,hA1,hi2,hcut2,hstate2⟩ :=
    seven_ten36_normal_step A0 (16::(D++[4])) i1 p1 4 10
      hA0 hi1 (by intro hn; cases hn) hs1 (by decide) (by decide) hcut1.symm
  let i2 := (g1+i1)/10
  let p2 := (g1+exitCarry A1.reverse 0)%10
  have hs2 : p2+i2=6+exitCarry A1.reverse 0 := by
    simpa only [Nat.reduceSub] using hstate2
  have hDfour : D++[4]≠[] := by
    intro hn
    have hlen := congrArg List.length hn
    simp only [List.length_append,List.length_cons,List.length_nil] at hlen
    omega
  obtain ⟨a,A,hA1word,ha,hA,hnext,hs,hy,hTail⟩ :=
    seven_ten36_nonterminal_step A1 (D++[4]) i2 p2 16
      hA1 hi2 hDfour hcut2.symm
  have hstate : p2+i2=6+(a+exitCarry A.reverse 0)/10 := by
    simpa only [hA1word,List.reverse_cons,exit_append,exitCarry] using hs2
  have hFixed := seven_ten36_excess_cell a i2 (exitCarry A.reverse 0) p2 6
    ha hi2 hs hstate (by simpa only [Nat.reduceAdd] using hy.symm)
  have hZeroCut : phase36Scan A 0 0=D++[4] := by
    simpa only [hFixed.1,hFixed.2.1,hFixed.2.2,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hTail.symm
  have hSame : tenTwoPadZeroRemainder A=D++[4] := by
    change phase36Scan A 0 0=D++[4]
    exact hZeroCut
  exact ⟨hcut,ten_two_pad_zero_terminal_four_reverse_zero
    A D hA hD hFixed.2.2 hSame⟩

theorem phase36_seven_ten_sixteen_reverse_one_impossible
    (G D : List Nat) (hG : bounded G) (hD : bounded D)
    (hDr : exitCarry D.reverse 0=1)
    (hcut : (7::10::16::D)++[4]=
      phase36Scan G 0 (3+exitCarry G.reverse 0)) : False := by
  have hZero := (phase36_seven_ten_sixteen_tail_reverse_zero G D hG hD hcut).2
  exact (by decide : (0:Nat)≠1) (hZero.symm.trans hDr)

#print axioms phase36_seven_ten_sixteen_tail_reverse_zero
#print axioms phase36_seven_ten_sixteen_reverse_one_impossible

end PhaseThirtySixSevenTenSixteenObstruction
end UniformCapLeftTailDynamics
