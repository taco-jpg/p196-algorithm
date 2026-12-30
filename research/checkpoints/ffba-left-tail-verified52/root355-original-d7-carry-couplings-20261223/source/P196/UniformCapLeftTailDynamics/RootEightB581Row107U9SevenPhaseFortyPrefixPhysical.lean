import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenPhaseThirtyEightFactoredPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581U9SevenPhaseThirtyEightFullCut
import P196.UniformCapLeftTailDynamics.RootEightB581U9SevenPhaseThirtyNineAlignedImage

/-! Original D7 attachment through the SAME physical Q39 and Q40.
The actual phase38 scan source is Q38.dropLast. Its five-cell suffix is
G=aligned Z sigma 0, without the removed physical terminal8.
Both complete raw cuts are attached to canonical original tails.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open PhaseEightSixteenPrefix PhaseThirtyNinePrefixFilters
open B581Row107U9SevenPhaseThirtyEightFactoredPhysical
open B581U9SevenPhaseThirtyEightFullCut B581U9SevenPhaseThirtyNineAlignedImage
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenPhaseFortyPrefixPhysical

structure U9SevenPhaseFortyPrefixOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenPhaseThirtyEightFactoredOriginalData Q B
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
      let g := 12*(1-sigma)+4*tau+2*rho+zeta
      let G := aligned Z sigma 0
      let nu := exitCarry G.reverse 0
      let p := 2*(1-sigma)+4*tau+2*rho+zeta+nu
      let d := 10-2*sigma+4*tau+2*rho+zeta
      let S := (Q 39).drop 5
      let mu := exitCarry S.reverse 1
      let c := (d+mu)/10
      let k := (d+1)/10
      let a := (d+1)%10+(d+mu)%10
      sigma≤1 ∧ tau≤1 ∧ rho≤1 ∧ zeta≤1 ∧
        Q 39=[11,6,10,14+sigma,d]++S ∧
        (Q 39).take 5=[11,6,10,14+sigma,d] ∧ bounded S ∧
        S.length=G.length+1 ∧ S≠[] ∧ nu≤1 ∧ g≤18 ∧
        (g+1)/10=1-sigma ∧ (g+nu)/10=1-sigma ∧
        (g+nu)%10=p ∧ (g+1)%10+7=d ∧
        p+(1-sigma)=3*(1-sigma)+4*tau+2*rho+zeta+nu ∧
        phase38Scan G (1-sigma) p=S ∧ d≤18 ∧
        mu≤1 ∧ c≤1 ∧ k≤1 ∧
        Q 40=[2,14,1,9+2*sigma+c,a]++aligned S k 1 ∧
        (Q 40).drop 5=aligned S k 1 ∧
        (Q 40).take 5=[2,14,1,9+2*sigma+c,a] ∧
        (Q 40).head?=some 2

theorem closing_b581_row107_u9_seven_phase40_prefix_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenPhaseFortyPrefixOriginalData Q B := by
  have hOld := closing_b581_row107_u9_seven_phase38_factored_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  refine ⟨hOld.1,hOld.2.1,
    { earlier := hOld.2.2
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
  let g := 12*(1-sigma)+4*tau+2*rho+zeta
  let G := aligned Z sigma 0
  let R := (Q 38).dropLast
  let nu := exitCarry G.reverse 0
  let p := 2*(1-sigma)+4*tau+2*rho+zeta+nu
  let d := 10-2*sigma+4*tau+2*rho+zeta
  let S := (Q 39).drop 5
  let mu := exitCarry S.reverse 1
  let c := (d+mu)/10
  let k := (d+1)/10
  let a := (d+1)%10+(d+mu)%10
  obtain ⟨hExitZ,hG,hRFactor,hRWord,hMap39,hR,hQ39Bound,
      hQ39Forward,hQ39Reverse,hMap40,hQ40Bound⟩ := hOld.2.2.late X hThree
  obtain ⟨hSourceWord,hZ,hZNe,hBLo,hBHi,hStateZ,hZeta,hOldK,hOldC,hCell,
      hExitBit,hWord38,hDrop38,hTake38,hLength38,hForward38⟩ :=
    hOld.2.2.earlier.earlier.late X hThree
  obtain ⟨P0,Z0,hWord35,hDrop35,hTake35,hWord37,hDrop37,hTake37,
      hV,hImage34,hP0,hImage36,hZ0,hVNe,hP0Ne,hZ0Ne,hPV,hZP,hSigma,hTau,hRho0,
      hGBit,hHBit,hVForward,hPForward,hVState,hP0State,hZ0State,
      hFrame34,hScan34,hFrame36,hScan36⟩ :=
    hOld.2.2.earlier.earlier.earlier.late X hThree
  have hPCanonical : P0=P := hDrop35.symm
  have hRhoCanonical : exitCarry P0.reverse 1=rho :=
    congrArg (fun A : List Nat => exitCarry A.reverse 1) hPCanonical
  have hRho : rho≤1 :=
    Eq.mp (congrArg (fun r : Nat => r≤1) hRhoCanonical) hRho0
  have hSource : bounded ([12,12,16,16+sigma,g]++G) :=
    Eq.mp (congrArg (fun A : List Nat => bounded A) hRFactor) hR
  have hScanR : phase38Scan R 1 (7+exitCarry R.reverse 0)=Q 39 :=
    hMap39.symm
  have hScanSource :
      phase38Scan ([12,12,16,16+sigma,g]++G) 1
        (7+exitCarry ([12,12,16,16+sigma,g]++G).reverse 0)=Q 39 :=
    Eq.mp (congrArg (fun A : List Nat =>
      phase38Scan A 1 (7+exitCarry A.reverse 0)=Q 39) hRFactor) hScanR
  obtain ⟨T,hWord39,hDrop39,hTake39,hGBound,hT,hTLength,hTNe,hNu,hg,
      hForward,hReflected,hPad,hHead,hBalance,hScan⟩ :=
    phase38_u9_seven_five_cell_complete_cut G (Q 39) sigma tau rho zeta
      hSigma hTau hRho hZeta hSource hQ39Bound hScanSource
  have hTCanonical : T=S := hDrop39
  subst T
  have hS : bounded S := hT
  have hd : d≤18 := hQ39Bound d (by
    rw [hWord39]
    exact List.mem_append.mpr (Or.inl
      (List.mem_cons_of_mem 11 (List.mem_cons_of_mem 6
        (List.mem_cons_of_mem 10 (List.mem_cons_of_mem (14+sigma)
          List.mem_cons_self))))))
  obtain ⟨hMu,hC,hK,hAligned⟩ :=
    phase39_five_prefix_aligned_image S sigma d hS hSigma hd
  have hMap40Source :
      Q 40=aligned ([11,6,10,14+sigma,d]++S) 0 1 :=
    hMap40.trans (congrArg (fun A : List Nat => aligned A 0 1) hWord39)
  have hWord40 :
      Q 40=[2,14,1,9+2*sigma+c,a]++aligned S k 1 :=
    hMap40Source.trans hAligned
  have hDrop40 : (Q 40).drop 5=aligned S k 1 :=
    congrArg (fun A : List Nat => A.drop 5) hWord40
  have hTake40 : (Q 40).take 5=[2,14,1,9+2*sigma+c,a] :=
    congrArg (fun A : List Nat => A.take 5) hWord40
  have hHead40 : (Q 40).head?=some 2 :=
    congrArg (fun A : List Nat => A.head?) hWord40
  exact ⟨hSigma,hTau,hRho,hZeta,hWord39,hTake39,hS,hTLength,hTNe,hNu,hg,
    hForward,hReflected,hPad,hHead,hBalance,hScan,hd,hMu,hC,hK,
    hWord40,hDrop40,hTake40,hHead40⟩

#print axioms closing_b581_row107_u9_seven_phase40_prefix_physical
end B581Row107U9SevenPhaseFortyPrefixPhysical
end UniformCapLeftTailDynamics
