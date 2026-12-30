import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenLateTwentyFourPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581U9SevenPhaseTwentySixCut
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyEightPhysical

/-! Attach phase26 to the SAME original D7 parent and canonical drop10 tails.
The explicit legal-return witness supplies the full phase27--31 trace and
the actual Q27 bound. All earlier data and the four distinct carries remain.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open B581Row107U9SevenLateTwentyFourPhysical B581U9SevenPhaseTwentyFourCut
open B581U9SevenPhaseTwentySixCut
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenLateTwentySixPhysical

structure U9SevenLateTwentySixOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenLateTwentyFourOriginalData Q B
  physical_trace : PhaseTwentySevenThirtyOneTrace Q (Q 27)
  image26_bounded : bounded (aligned (Q 25) 0 0)
  phase26_map : paddedScan (aligned (Q 25) 0 0) 0 0 0 8=Q 27++[16]
  late :
    ∀ X : List Nat,
      Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      let U := (Q 23).drop 10
      let R := (Q 25).drop 10
      let q := exitCarry ((Q 21).drop 11).reverse 1
      let t := exitCarry U.reverse 1
      let r := exitCarry R.reverse 0
      let u := exitCarry (aligned R 0 0).reverse 0
      ∃ S,
        Q 25=u9SevenPhaseTwentyFivePrefix q t++R ∧
        q≤1 ∧ t≤1 ∧ r≤1 ∧ u≤1 ∧
        Q 27=u9SevenPhaseTwentySevenPrefix q t r u++S ∧
        (Q 27).drop 10=S ∧ (Q 27).take 9=[5,11,10,15,1,6,6,5,8] ∧
        bounded U ∧ bounded R ∧ bounded (aligned R 0 0) ∧ bounded S ∧
        R.length=U.length ∧ S.length=R.length ∧
        Terminal16State (R++[4,10]) (1+2*q+t) ∧
        AlignedPaddedState U (R++[4]) 0 1 0 (1+2*q+t) 2 t ∧
        paddedScan (aligned U 0 1) 1 0
          (2*q+t+exitCarry (aligned U 0 1).reverse 0) 2=R++[4] ∧
        Terminal16State (S++[16,16])
          (u9SevenPhaseTwentySevenBalance q t r u) ∧
        AlignedPaddedState R (S++[16]) 0 0 0
          (u9SevenPhaseTwentySevenBalance q t r u) 8 r ∧
        paddedScan (aligned R 0 0) ((6+4*q+2*t+r+1)/10) 0
          ((6+4*q+2*t+r+u)%10) 8=S++[16]

theorem closing_b581_row107_u9_seven_late_twenty_six_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenLateTwentySixOriginalData Q B := by
  have hOld := closing_b581_row107_u9_seven_late_twenty_four_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hTrace := returning_phase27_thirty_one_prefix Q h (Q 27) rfl
  have hTraceCopy := hOld.2.2.physical_trace
  rcases hTraceCopy with
    ⟨h23,h23Row,h23Forward,h23Reverse,h23Nonempty,h24Row,h24,h24Map,
      h25,h25Forward,h25Reverse,h26Row,h26,h26Reverse,h26Map,hLater⟩
  have hImage : bounded (aligned (Q 25) 0 0) :=
    Eq.mp (congrArg (fun A : List Nat => bounded A) h26Row) h26
  have hMap : paddedScan (aligned (Q 25) 0 0) 0 0 0 8=Q 27++[16] := by
    simpa only [PhaseTwentyFourPrefix.phase26Prefix,h26Row,paddedScan]
      using h26Map
  have hTarget : bounded (Q 27) := hTrace.1
  refine ⟨hOld.1,hOld.2.1,
    { earlier := hOld.2.2
      physical_trace := hTrace
      image26_bounded := hImage
      phase26_map := hMap
      late := ?_ }⟩
  intro X hThree
  let U := (Q 23).drop 10
  let R := (Q 25).drop 10
  let q := exitCarry ((Q 21).drop 11).reverse 1
  let t := exitCarry U.reverse 1
  let r := exitCarry R.reverse 0
  let u := exitCarry (aligned R 0 0).reverse 0
  obtain ⟨U0,R0,h19Reverse,hq,hQ23,hDrop23,hU0,hState23,hFrame22,hExact22,
      hQ25,hDrop25,hR0,hLength24,ht,hState25,hFrame24,hExact24⟩ :=
    hOld.2.2.late X hThree
  have hUCanonical : U0=U := hDrop23.symm
  have hRCanonical : R0=R := hDrop25.symm
  have hPrefixTransport :
      u9SevenPhaseTwentyFivePrefix q (exitCarry U0.reverse 1)++R0=
      u9SevenPhaseTwentyFivePrefix q t++R :=
    (congrArg (fun A : List Nat =>
      u9SevenPhaseTwentyFivePrefix q (exitCarry A.reverse 1)++R0)
        hUCanonical).trans
      (congrArg (fun A : List Nat => u9SevenPhaseTwentyFivePrefix q t++A)
        hRCanonical)
  have hWord25 : Q 25=u9SevenPhaseTwentyFivePrefix q t++R :=
    hQ25.trans hPrefixTransport
  have hU : bounded U :=
    Eq.mp (congrArg (fun A : List Nat => bounded A) hUCanonical) hU0
  have hR : bounded R :=
    Eq.mp (congrArg (fun A : List Nat => bounded A) hRCanonical) hR0
  have hTBit : t≤1 :=
    Eq.mp (congrArg (fun A : List Nat => exitCarry A.reverse 1≤1)
      hUCanonical) ht
  have hLength24Canonical : R.length=U.length :=
    (congrArg (fun A : List Nat => A.length) hRCanonical).symm.trans
      (hLength24.trans (congrArg (fun A : List Nat => A.length) hUCanonical))
  have hState25R : Terminal16State (R++[4,10])
      (1+2*q+exitCarry U0.reverse 1) :=
    Eq.mp (congrArg (fun A : List Nat => Terminal16State (A++[4,10])
      (1+2*q+exitCarry U0.reverse 1)) hRCanonical) hState25
  have hStateR : Terminal16State (R++[4,10]) (1+2*q+t) :=
    Eq.mp (congrArg (fun A : List Nat => Terminal16State (R++[4,10])
      (1+2*q+exitCarry A.reverse 1)) hUCanonical) hState25R
  have hFrame24R : AlignedPaddedState U0 (R++[4]) 0 1 0
      (1+2*q+exitCarry U0.reverse 1) 2 (exitCarry U0.reverse 1) :=
    Eq.mp (congrArg (fun A : List Nat => AlignedPaddedState U0 (A++[4])
      0 1 0 (1+2*q+exitCarry U0.reverse 1) 2 (exitCarry U0.reverse 1))
      hRCanonical) hFrame24
  have hFrame24Canonical : AlignedPaddedState U (R++[4]) 0 1 0
      (1+2*q+t) 2 t :=
    Eq.mp (congrArg (fun A : List Nat => AlignedPaddedState A (R++[4])
      0 1 0 (1+2*q+exitCarry A.reverse 1) 2 (exitCarry A.reverse 1))
      hUCanonical) hFrame24R
  have hExact24R : paddedScan (aligned U0 0 1) 1 0
      (2*q+exitCarry U0.reverse 1+exitCarry (aligned U0 0 1).reverse 0)
      2=R++[4] :=
    hExact24.trans (congrArg (fun A : List Nat => A++[4]) hRCanonical)
  have hExact24Canonical : paddedScan (aligned U 0 1) 1 0
      (2*q+t+exitCarry (aligned U 0 1).reverse 0) 2=R++[4] :=
    Eq.mp (congrArg (fun A : List Nat => paddedScan (aligned A 0 1) 1 0
      (2*q+exitCarry A.reverse 1+exitCarry (aligned A 0 1).reverse 0)
      2=R++[4]) hUCanonical) hExact24R
  have hImageWord : bounded (aligned (u9SevenPhaseTwentyFivePrefix q t++R) 0 0) :=
    Eq.mp (congrArg (fun A : List Nat => bounded (aligned A 0 0)) hWord25)
      hImage
  have hMapWord : paddedScan (aligned (u9SevenPhaseTwentyFivePrefix q t++R) 0 0)
      0 0 0 8=Q 27++[16] :=
    Eq.mp (congrArg (fun A : List Nat =>
      paddedScan (aligned A 0 0) 0 0 0 8=Q 27++[16]) hWord25) hMap
  obtain ⟨S,hQ27,hDrop27,hTakeNine,hS,hLength26,hr,hu,
      hState27,hFrame26,hExact26⟩ :=
    phase26_u9_seven_ten_cell_complete_cut R (Q 27) q t hq hTBit
      hR hTarget hImageWord hMapWord
  exact ⟨S,hWord25,hq,hTBit,hr,hu,hQ27,hDrop27,hTakeNine,hU,hR,
    hFrame26.image_bounded,hS,hLength24Canonical,hLength26,hStateR,
    hFrame24Canonical,hExact24Canonical,hState27,hFrame26,hExact26⟩

#print axioms closing_b581_row107_u9_seven_late_twenty_six_physical
end B581Row107U9SevenLateTwentySixPhysical
end UniformCapLeftTailDynamics
