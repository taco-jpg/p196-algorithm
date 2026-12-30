import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenLateThirtySixPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581U9SevenPhaseThirtySevenCut

/-! Original D7 phase37 transport into the SAME physical Q38.
The complete earlier phase34/36 record remains. The final source cell keeps
its distinct forward and reflected quotients and the full terminal cell.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTwentyTwentyFourSixTenSourcePeeling
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open B581Row107U9SevenLateThirtySixPhysical B581U9SevenPhaseThirtySevenCut
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenPhaseThirtyEightSourcePhysical

structure U9SevenPhaseThirtyEightSourceOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenLateThirtySixOriginalData Q B
  physical_trace : PhaseThirtyOneThirtyEightTrace Q
  phase37_map : aligned (Q 37) 1 0++[8+exitCarry (Q 37) 1]=17::Q 38
  late :
    ∀ X : List Nat,
      Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      let W := (Q 31).drop 6
      let sigma := exitCarry W.reverse 0
      let V := (Q 33).drop 6
      let tau := exitCarry V.reverse 1
      let P := (Q 35).drop 6
      let rho := exitCarry P.reverse 1
      let Z := (Q 37).drop 6
      let zeta := exitCarry Z.reverse 0
      let b := 6+4*sigma+2*tau+rho
      let k := b/10
      let c := (b+zeta)/10
      let g := b%10+(b+zeta)%10
      Q 37=[8,6,6,8,8,b]++Z ∧ bounded Z ∧ Z≠[] ∧
        6≤b ∧ b≤13 ∧ Terminal16State (Z++[4,10]) (b-5) ∧
        zeta≤1 ∧ k≤1 ∧ c≤1 ∧ g≤18 ∧ exitCarry Z k≤1 ∧
        Q 38=u9SevenPhaseThirtyEightFivePrefix c g++
          (aligned Z k 0++[8+exitCarry Z k]) ∧
        (Q 38).drop 5=aligned Z k 0++[8+exitCarry Z k] ∧
        (Q 38).take 5=u9SevenPhaseThirtyEightFivePrefix c g ∧
        (Q 38).length=Z.length+6 ∧ exitCarry (Q 37) 1=exitCarry Z k

theorem closing_b581_row107_u9_seven_phase38_source_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenPhaseThirtyEightSourceOriginalData Q B := by
  have hOld := closing_b581_row107_u9_seven_late_thirty_six_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hTraceCopy := hOld.2.2.physical_trace
  rcases hTraceCopy with
    ⟨h31,h31Forward,h31Reverse,h32Row,h32,h32Map,h33,h34Row,h33Forward,
      h33Reverse,h34,h34Map,h35,h36Row,h35Forward,h35Reverse,h36,h36Map,
      h37,h37Map,hLater⟩
  refine ⟨hOld.1,hOld.2.1,
    { earlier := hOld.2.2
      physical_trace := hOld.2.2.physical_trace
      phase37_map := h37Map
      late := ?_ }⟩
  intro X hThree
  let W := (Q 31).drop 6
  let sigma := exitCarry W.reverse 0
  let V := (Q 33).drop 6
  let tau := exitCarry V.reverse 1
  let P := (Q 35).drop 6
  let rho := exitCarry P.reverse 1
  let Z := (Q 37).drop 6
  let zeta := exitCarry Z.reverse 0
  let b := 6+4*sigma+2*tau+rho
  let k := b/10
  let c := (b+zeta)/10
  let g := b%10+(b+zeta)%10
  obtain ⟨P0,Z0,hWord35,hDrop35,hTake35,hWord37,hDrop37,hTake37,
      hV,hG,hP0,hH,hZ0,hVne,hP0ne,hZ0ne,hPV,hZP,hSigma,hTau,hRho0,
      hGBit,hHBit,hVForward,hPForward,hVState,hP0State,hZ0State,
      hFrame34,hScan34,hFrame36,hScan36⟩ := hOld.2.2.late X hThree
  have hPCanonical : P0=P := hDrop35.symm
  have hZCanonical : Z0=Z := hDrop37.symm
  have hRhoCanonical : exitCarry P0.reverse 1=rho :=
    congrArg (fun A : List Nat => exitCarry A.reverse 1) hPCanonical
  have hRho : rho≤1 :=
    Eq.mp (congrArg (fun r : Nat => r≤1) hRhoCanonical) hRho0
  have hZ : bounded Z :=
    Eq.mp (congrArg (fun A : List Nat => bounded A) hZCanonical) hZ0
  have hZne : Z≠[] :=
    Eq.mp (congrArg (fun A : List Nat => A≠[]) hZCanonical) hZ0ne
  have hWord37Port :
      Q 37=u9SevenPhaseThirtySevenPrefix sigma tau rho++Z0 :=
    Eq.mp (congrArg (fun r : Nat =>
      Q 37=u9SevenPhaseThirtySevenPrefix sigma tau r++Z0)
      hRhoCanonical) hWord37
  have hWord37Canonical :
      Q 37=u9SevenPhaseThirtySevenPrefix sigma tau rho++Z :=
    hWord37Port.trans (congrArg
      (fun A : List Nat => u9SevenPhaseThirtySevenPrefix sigma tau rho++A)
      hZCanonical)
  have hSourceWord : Q 37=[8,6,6,8,8,b]++Z := by
    simpa only [u9SevenPhaseThirtySevenPrefix,b] using hWord37Canonical
  have hbLo : 6≤b := by dsimp only [b]; omega
  have hbHi : b≤13 := by dsimp only [b]; omega
  have hStatePort :
      Terminal16State (Z0++[4,10]) (1+4*sigma+2*tau+rho) :=
    Eq.mp (congrArg (fun r : Nat =>
      Terminal16State (Z0++[4,10]) (1+4*sigma+2*tau+r))
      hRhoCanonical) hZ0State
  have hStateCanonical :
      Terminal16State (Z++[4,10]) (1+4*sigma+2*tau+rho) :=
    Eq.mp (congrArg (fun A : List Nat =>
      Terminal16State (A++[4,10]) (1+4*sigma+2*tau+rho))
      hZCanonical) hStatePort
  have hBalance : 1+4*sigma+2*tau+rho=b-5 := by
    dsimp only [b]
    omega
  have hState : Terminal16State (Z++[4,10]) (b-5) :=
    Eq.mp (congrArg (fun d : Nat => Terminal16State (Z++[4,10]) d)
      hBalance) hStateCanonical
  have hMap : aligned ([8,6,6,8,8,b]++Z) 1 0++
      [8+exitCarry ([8,6,6,8,8,b]++Z) 1]=17::Q 38 :=
    Eq.mp (congrArg (fun A : List Nat =>
      aligned A 1 0++[8+exitCarry A 1]=17::Q 38) hSourceWord) h37Map
  obtain ⟨hZeta,hK,hC,hCell,hExitBit,hWord38,hDrop38,hTake38,hLength38,hForward⟩ :=
    phase37_u9_seven_six_cell_complete_cut Z (Q 38) b hbLo hbHi hZ hMap
  have hOriginalForward : exitCarry (Q 37) 1=exitCarry Z k :=
    (congrArg (fun A : List Nat => exitCarry A 1) hSourceWord).trans hForward
  exact ⟨hSourceWord,hZ,hZne,hbLo,hbHi,hState,hZeta,hK,hC,hCell,hExitBit,
    hWord38,hDrop38,hTake38,hLength38,hOriginalForward⟩

#print axioms closing_b581_row107_u9_seven_phase38_source_physical
end B581Row107U9SevenPhaseThirtyEightSourcePhysical
end UniformCapLeftTailDynamics
