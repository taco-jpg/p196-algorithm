import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenDHeadTenPredecessorsPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581DHeadTenPositiveZeroPredecessor

/-! The SAME original head10/source11 caller retains all three raw arms.
The positive/zero arm now excludes phase37 tail head13 and forces the
original phase21 and phase29 reverse ports to1. At phase21 port0 the
other two arms are excluded and the complete zero/positive first row remains.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open B581Row107U9SevenDHeadTenPredecessorsPhysical
open B581DHeadTenPositiveZeroPredecessor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenDHeadTenPositiveZeroPhysical

abbrev OriginalHeadTenPositiveZeroData (Q : Nat → List Nat) : Prop :=
  PositiveZeroPredecessorData
    ((Q 31).drop 6) ((Q 33).drop 6) ((Q 35).drop 6) ((Q 37).drop 6)
    ((Q 39).drop 5) ((Q 41).drop 5) ((Q 43).drop 4) ((Q 45).drop 4)
    (((Q 40).drop 4).headD 0)

abbrev OriginalHeadTenPhaseTwentyOneZeroData (Q : Nat → List Nat) : Prop :=
  OriginalHeadTenZeroPositiveData Q ∧
    exitCarry ((Q 29).drop 9).reverse 1=0 ∧
    ((Q 31).drop 6).tail.headD 0=15 ∧
    exitCarry ((Q 31).drop 6).tail.tail.reverse 0=1 ∧
    ((Q 33).drop 6).tail.headD 0=6 ∧
    exitCarry ((Q 33).drop 6).tail.tail.reverse 1=0 ∧
    ((Q 35).drop 6).tail.headD 0=9 ∧
    exitCarry ((Q 35).drop 6).tail.tail.reverse 1=1 ∧
    ((Q 37).drop 6).tail.headD 0=4

structure U9SevenDHeadTenPositiveZeroCutData (Q : Nat → List Nat) : Prop where
  earlier : U9SevenDHeadTenPredecessorsCutData Q
  positive_zero :
    exitCarry ((Q 37).drop 6).tail.reverse 0=1 →
    exitCarry ((Q 39).drop 5).tail.reverse 1=0 →
    OriginalHeadTenPositiveZeroData Q
  positive_zero_original_ports :
    exitCarry ((Q 37).drop 6).tail.reverse 0=1 →
    exitCarry ((Q 39).drop 5).tail.reverse 1=0 →
    exitCarry ((Q 21).drop 11).reverse 1=1 ∧
    exitCarry ((Q 29).drop 9).reverse 1=1
  phase21_zero_arm :
    exitCarry ((Q 21).drop 11).reverse 1=0 →
    exitCarry ((Q 37).drop 6).tail.reverse 0=0 ∧
    exitCarry ((Q 39).drop 5).tail.reverse 1=1
  phase21_zero_predecessors :
    exitCarry ((Q 21).drop 11).reverse 1=0 →
    OriginalHeadTenPhaseTwentyOneZeroData Q

structure U9SevenDHeadTenPositiveZeroOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenDHeadTenPredecessorsOriginalData Q B
  late : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      ((Q 43).drop 3).headD 0=11 →
      exitCarry ((Q 45).drop 4).reverse 1=0 →
      exitCarry ((Q 47).drop 3).reverse 1=1 →
      ((Q 43).drop 4).headD 0=11 →
      U9SevenDHeadTenPositiveZeroCutData Q

theorem closing_b581_row107_u9_seven_d_head_ten_positive_zero_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenDHeadTenPositiveZeroOriginalData Q B := by
  have hKeep := closing_b581_row107_u9_seven_d_head_ten_predecessors_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  refine ⟨hKeep.1,hKeep.2.1,{ earlier := hKeep.2.2, late := ?_ }⟩
  intro X hThree hFourthEleven hPZero hZOne hSourceEleven
  have hOld := hKeep.2.2.late X hThree hFourthEleven hPZero hZOne hSourceEleven
  have hPositiveZero :
      exitCarry ((Q 37).drop 6).tail.reverse 0=1 →
      exitCarry ((Q 39).drop 5).tail.reverse 1=0 →
      OriginalHeadTenPositiveZeroData Q :=
    fun hz hu => phase37_ten_positive_zero_predecessor
      ((Q 31).drop 6) ((Q 33).drop 6) ((Q 35).drop 6) ((Q 37).drop 6)
      ((Q 39).drop 5) ((Q 41).drop 5) ((Q 43).drop 4) ((Q 45).drop 4)
      (((Q 40).drop 4).headD 0) hOld.joint hz hu
  have hPorts :
      exitCarry ((Q 37).drop 6).tail.reverse 0=1 →
      exitCarry ((Q 39).drop 5).tail.reverse 1=0 →
      exitCarry ((Q 21).drop 11).reverse 1=1 ∧
      exitCarry ((Q 29).drop 9).reverse 1=1 := by
    intro hz hu
    have hCut := hPositiveZero hz hu
    obtain ⟨v,u,G,hV,hU,hVBit,hUBit,hG,hGBound,hW,hMap⟩ := hOld.phase30_following
    have hHead : ((Q 31).drop 6).tail.headD 0=15+v := by
      simpa only [List.headD_cons] using
        (congrArg (fun A : List Nat => A.headD 0) hW)
    have hEqual : 15+v=16 := hHead.symm.trans hCut.phase31_second
    have hvOne : v=1 := by omega
    have hActualOne : exitCarry ((Q 29).drop 9).reverse 1=1 :=
      hV.symm.trans hvOne
    exact ⟨hOld.phase21_phase29_reverse.trans hActualOne,hActualOne⟩
  have hZeroArm :
      exitCarry ((Q 21).drop 11).reverse 1=0 →
      exitCarry ((Q 37).drop 6).tail.reverse 0=0 ∧
      exitCarry ((Q 39).drop 5).tail.reverse 1=1 := by
    intro hQZero
    obtain ⟨s,r,v,c,k,hs,hr,hv,hc,hk,hsBit,hrBit,hvBit,hcBit,hkBit,
      hPositive,hCases,hRest⟩ := hOld.joint.later.literal_cut
    rcases hCases with ⟨hsZero,hrOne⟩ | ⟨hsOne,hrZero⟩ | ⟨hsOne,hrOne⟩
    · exact ⟨hs.symm.trans hsZero,hr.symm.trans hrOne⟩
    · have hOne := (hPorts (hs.symm.trans hsOne) (hr.symm.trans hrZero)).1
      have hBad : (0 : Nat)=1 := hQZero.symm.trans hOne
      exact False.elim ((by decide : ¬((0 : Nat)=1)) hBad)
    · have hOne := (hOld.double_positive_original_ports
        (hs.symm.trans hsOne) (hr.symm.trans hrOne)).1
      have hBad : (0 : Nat)=1 := hQZero.symm.trans hOne
      exact False.elim ((by decide : ¬((0 : Nat)=1)) hBad)
  refine {
    earlier := hOld
    positive_zero := hPositiveZero
    positive_zero_original_ports := hPorts
    phase21_zero_arm := hZeroArm
    phase21_zero_predecessors := ?_ }
  intro hQZero
  have hArm := hZeroArm hQZero
  have hZero := hOld.zero_positive hArm.1 hArm.2
  have hRows := hOld.zero_positive_rows hArm.1 hArm.2
  rcases hRows with hA | hB | hC
  · exact ⟨hZero,hA.2⟩
  · have hBad : (0 : Nat)=1 := hQZero.symm.trans hB.1
    exact False.elim ((by decide : ¬((0 : Nat)=1)) hBad)
  · have hBad : (0 : Nat)=1 := hQZero.symm.trans hC.1
    exact False.elim ((by decide : ¬((0 : Nat)=1)) hBad)

end B581Row107U9SevenDHeadTenPositiveZeroPhysical
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581Row107U9SevenDHeadTenPositiveZeroPhysical.closing_b581_row107_u9_seven_d_head_ten_positive_zero_physical
