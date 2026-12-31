import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenDEarlierHeadsPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenDSourceNineExclusionPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581DPhaseThirtyEightFortyFourSourcePartition

/-! The unchanged original D guards select the source11/12 alternative.
Both complete earlier original records and all complete phase38/40/42/44
maps are retained. The physical phase40 fifth cell is identified with
the exact earlier remainder formula; no additional caller guard is used.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThirtyNinePrefixFilters
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open B581Row107U9SevenFourthElevenZeroOnePhysical
open B581Row107U9SevenDEarlierHeadsPhysical
open B581Row107U9SevenDSourceNineExclusionPhysical
open B581DPhaseThirtyEightFortyFourSourcePartition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenDSourceElevenTwelvePhysical

private theorem coefficient_from_quotients
    (d z m : Nat) (hD : d=10+z)
    (hForward : (d+1)/10=1) (hReflected : (d+m)/10=1) :
    (d+1)%10+(d+m)%10=1+2*z+m := by
  omega

structure U9SevenDSourceElevenTwelveCutData (Q : Nat → List Nat) : Prop where
  earlier : U9SevenDEarlierHeadsCutData Q
  original_d : U9SevenFourthElevenZeroOneCutData Q
  complete : CompleteWordData
    ((Q 37).drop 6) ((Q 39).drop 5) ((Q 41).drop 5)
    ((Q 43).drop 4) ((Q 45).drop 4) (((Q 40).drop 4).headD 0)
  source_nine_excluded : ((Q 43).drop 4).headD 0≠9
  zeta_one : exitCarry ((Q 37).drop 6).reverse 0=1
  mu_zero : exitCarry ((Q 39).drop 5).reverse 1=0
  coefficient_three : ((Q 40).drop 4).headD 0=3
  source_cases : ((Q 43).drop 4).headD 0=11 ∨ ((Q 43).drop 4).headD 0=12

structure U9SevenDSourceElevenTwelveOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenDEarlierHeadsOriginalData Q B
  source_nine : U9SevenDSourceNineExclusionOriginalData Q B
  late : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      ((Q 43).drop 3).headD 0=11 →
      exitCarry ((Q 45).drop 4).reverse 1=0 →
      exitCarry ((Q 47).drop 3).reverse 1=1 →
      U9SevenDSourceElevenTwelveCutData Q

theorem closing_b581_row107_u9_seven_d_source_eleven_twelve_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenDSourceElevenTwelveOriginalData Q B := by
  have hHeads := closing_b581_row107_u9_seven_d_earlier_heads_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hNineOriginal := closing_b581_row107_u9_seven_d_source_nine_exclusion_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  refine ⟨hHeads.1,hHeads.2.1,
    { earlier := hHeads.2.2
      source_nine := hNineOriginal.2.2
      late := ?_ }⟩
  intro X hThree hEleven hPZero hZOne
  let Z := (Q 37).drop 6
  let U := (Q 39).drop 5
  let T := (Q 41).drop 5
  let S := (Q 43).drop 4
  let P := (Q 45).drop 4
  let sigma := exitCarry ((Q 31).drop 6).reverse 0
  let tau := exitCarry ((Q 33).drop 6).reverse 1
  let rho := exitCarry ((Q 35).drop 6).reverse 1
  let zeta := exitCarry Z.reverse 0
  let d0 := 10-2*sigma+4*tau+2*rho+zeta
  let mu := exitCarry U.reverse 1
  let a0 := (d0+1)%10+(d0+mu)%10
  let a := ((Q 40).drop 4).headD 0
  have hCut := hHeads.2.2.late X hThree hEleven hPZero hZOne
  have hTau : tau=0 := hCut.refined.reverse33
  have hRho : rho=1 := hCut.refined.reverse35
  have hPrior := hCut.earlier
  obtain ⟨hCarry,hTauOld,hD11,hA4,hWord35,hWord37,hP35Bound,
    hImage36,hZBound,hP35Ne,hZNe,hP35Forward,hP35State,hZState,
    hFrame36,hMap36⟩ := hPrior
  obtain ⟨hSigmaOld,hSum,hDLower,hDTwelve,hASix,hForward,hReflected,
    hMu,hImage40Bit,hImage41Bit,hImage38Bit,hUBound,hUNe,hHBound,hTBound,
    hTNe,hLength,hWord39,hWord40,hWord41,hWord42,hDrop42,hTImage,
    hSUpper,hMap40,hWholeState,hAfterState,hMap38⟩ := hCarry
  have hSigma : sigma=1 := hSigmaOld
  have hForwardOne : (d0+1)/10=1 := hForward
  have hReflectedOne : (d0+mu)/10=1 := hReflected
  have hDFormula : d0=10+zeta := by
    simp only [d0,hSigma,hTau,hRho,Nat.reduceMul,Nat.reduceSub,Nat.reduceAdd]
  have hCoefficient : a0=1+2*zeta+mu :=
    coefficient_from_quotients d0 zeta mu hDFormula hForwardOne hReflectedOne
  have hBase := hHeads.2.2.earlier.earlier.earlier
  have hD := (hBase.earlier.earlier.late X hThree hEleven hPZero hZOne).1
  have hGBound := (hBase.phase42.earlier.earlier.late X hThree).2.1
  have hImage38 : bounded (aligned Z 1 0) := by
    change bounded (aligned Z sigma 0) at hGBound
    simpa only [hSigma] using hGBound
  have hWord40Exact : Q 40=[2,14,1,12,a0]++aligned U 1 1 := hWord40
  have hPhysical : a=a0 := by
    have hh := congrArg (fun L : List Nat => (L.drop 4).headD 0) hWord40Exact
    simpa only [List.cons_append,List.nil_append,List.drop_succ_cons,
      List.drop_zero,List.headD_cons] using hh
  have hWord42Exact :
      Q 42=[1,15,12,8,2*(a0+3)+exitCarry T.reverse 1]++aligned T 0 1 := hWord42
  have hPrecedingWord : (Q 42).drop 4=
      (2*(a0+3)+exitCarry T.reverse 1)::aligned T 0 1 := by
    have hh := congrArg (fun L : List Nat => L.drop 4) hWord42Exact
    simpa only [List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero]
      using hh
  have hMap42 : paddedScan
      ((2*(a0+3)+exitCarry T.reverse 1)::aligned T 0 1) 0 0
      (8+exitCarry ((2*(a0+3)+exitCarry T.reverse 1)::aligned T 0 1).reverse 0)
      2=S++[4] :=
    Eq.mp (congrArg (fun L : List Nat =>
      paddedScan L 0 0 (8+exitCarry L.reverse 0) 2=S++[4]) hPrecedingWord)
      hD.preceding_map
  have hMap38Full : phase38Scan (aligned Z 1 0) 0
      (4*tau+2*rho+zeta+exitCarry (aligned Z 1 0).reverse 0)=U := hMap38
  have hMap38Actual : phase38Scan (aligned Z 1 0) 0
      (2+zeta+exitCarry (aligned Z 1 0).reverse 0)=U := by
    simpa only [hTau,hRho,Nat.reduceMul,Nat.zero_add] using hMap38Full
  have hImage44Word : (Q 44).drop 4=aligned S 1 0 := hD.image44
  have hImage44 : bounded (aligned S 1 0) :=
    Eq.mp (congrArg (fun L : List Nat => bounded L) hImage44Word) hD.image44_bounded
  have hMap44 : paddedScan (aligned S 1 0) 0 0
      (3+exitCarry (aligned S 1 0).reverse 0) 8=P++[16] :=
    Eq.mp (congrArg (fun L : List Nat =>
      paddedScan L 0 0 (3+exitCarry L.reverse 0) 8=P++[16]) hImage44Word)
      hD.phase44_map
  have hCompleteFormula : CompleteWordData Z U T S P a0 :=
    { bounded37 := hZBound
      bounded39 := hUBound
      bounded41 := hTBound
      bounded43 := hD.source_bounded
      bounded45 := hD.source45_bounded
      image38_bounded := hImage38
      image40_bounded := hHBound
      image42_bounded := hTImage
      image44_bounded := hImage44
      nonempty37 := hZNe
      nonempty39 := hUNe
      nonempty41 := hTNe
      nonempty43 := hD.source_nonempty
      nonempty45 := hD.source45_nonempty
      head37_lower := hCut.refined.head37_bounds.1
      head37_upper := hCut.refined.head37_bounds.2
      coefficient40 := hCoefficient
      source43_reverse := hD.source_reverse
      target45_reverse := hD.source45_reverse
      map38 := hMap38Actual
      map40 := hMap40
      map42 := hMap42
      map44 := hMap44 }
  have hComplete : CompleteWordData Z U T S P a :=
    Eq.mp (congrArg (fun n : Nat => CompleteWordData Z U T S P n) hPhysical.symm)
      hCompleteFormula
  have hNine : S.headD 0≠9 :=
    hNineOriginal.2.2.source_nine_impossible X hThree hEleven hPZero hZOne
  have hResult :=
    phase38_phase44_source_nine_excluded_partition Z U T S P a hComplete hNine
  exact
    { earlier := hCut
      original_d := hD
      complete := hComplete
      source_nine_excluded := hNine
      zeta_one := hResult.1
      mu_zero := hResult.2.1
      coefficient_three := hResult.2.2.1
      source_cases := hResult.2.2.2 }

end B581Row107U9SevenDSourceElevenTwelvePhysical
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581Row107U9SevenDSourceElevenTwelvePhysical.closing_b581_row107_u9_seven_d_source_eleven_twelve_physical
