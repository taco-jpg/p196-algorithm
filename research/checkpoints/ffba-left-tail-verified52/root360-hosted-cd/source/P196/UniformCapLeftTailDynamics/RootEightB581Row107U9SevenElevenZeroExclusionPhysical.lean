import P196.UniformCapLeftTailDynamics.RootEightB581U9SevenOriginalPhaseThirtyEightContraction
import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenElevenZeroFifteenSourcePhysical
import P196.UniformCapLeftTailDynamics.RootEightB581U9SevenC15PhaseFortyTwoSourceSeven
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleRemaining

/-! Exclude the complete original conditional C arm using the SAME earlier maps.
Both fourth15/16 alternatives and every earlier producer remain in the retained
parent. No new original guard is assumed. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseThirtyNinePrefixFilters
open B581Row107U9SevenFourthCellPhysical
open B581Row107U9SevenPhaseFortyTwoPhysical
open B581Row107U9SevenPhaseFortyPrefixPhysical
open B581Row107U9SevenElevenZeroFifteenSourcePhysical
open B581Row107U9SevenPhaseFortyThreePhysical
open PhaseFortyThreeSevenEightElevenOneMiddleRemaining
open B581U9SevenC15PhaseFortyTwoSourceSeven
open B581U9SevenOriginalPhaseThirtyEightContraction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenElevenZeroExclusionPhysical




structure U9SevenElevenZeroExclusionOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenElevenZeroFifteenSourceOriginalData Q B
  excludes_eleven_zero : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      (Q 49).tail.tail.headD 0=11 →
      exitCarry ((Q 47).drop 3).reverse 1≠0

theorem closing_b581_row107_u9_seven_eleven_zero_exclusion_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenElevenZeroExclusionOriginalData Q B := by
  have hOld := closing_b581_row107_u9_seven_eleven_zero_fifteen_source_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  refine ⟨hOld.1,hOld.2.1,
    { earlier := hOld.2.2, excludes_eleven_zero := ?_ }⟩
  intro X0 hThree hEleven hZero
  have hBase := hOld.2.2
  have hFourth : U9SevenFourthCellOriginalData Q B :=
    hBase.earlier.earlier.earlier.earlier.fourth
  have hFortyTwo : U9SevenPhaseFortyTwoOriginalData Q B :=
    hFourth.earlier.earlier.earlier.earlier
  have hForty : U9SevenPhaseFortyPrefixOriginalData Q B := hFortyTwo.earlier
  let sigma := exitCarry ((Q 31).drop 6).reverse 0
  let tau := exitCarry ((Q 33).drop 6).reverse 1
  let rho := exitCarry ((Q 35).drop 6).reverse 1
  let zeta := exitCarry ((Q 37).drop 6).reverse 0
  let d := 10-2*sigma+4*tau+2*rho+zeta
  let S := (Q 39).drop 5
  let mu := exitCarry S.reverse 1
  let c := (d+mu)/10
  let k0 := (d+1)/10
  let a := (d+1)%10+(d+mu)%10
  let H := aligned S k0 1
  let t := 9+2*sigma+c
  let u0 := exitCarry H.reverse 1
  let v0 := (a+u0)/10
  let w0 := (t+v0)/10
  let ell0 := t/10
  let f0 := (a+ell0)/10
  let p0 := (a+u0)%10
  let r := t%10+1+w0
  let s := (a+ell0)%10+(t+v0)%10
  let T := (Q 41).drop 5
  let u1 := exitCarry T.reverse 1
  let e1 := (s+u1)/10
  let f1 := (r+e1)/10
  let l1 := r/10
  let k1 := (s+l1)/10
  let r2 := r%10+(r+e1)%10
  let s2 := (s+l1)%10+(s+u1)%10
  let Y := (Q 42).drop 3
  let A0 := (Q 42).drop 4
  let Z43 := (Q 43).drop 3
  let R := (Q 43).drop 5
  let G := aligned ((Q 37).drop 6) sigma 0
  let nu := exitCarry G.reverse 0
  let p := 2*(1-sigma)+4*tau+2*rho+zeta+nu
  obtain ⟨hSigma,hTau,hRho,hZeta,h39Word,h39Take,hSBound,hSLen,hSNe,
    hNu,hGHeadBound,hGForward,hGReflected,hGPad,hGHead,hGBalance,
    hScan38,hdBound,hMu,hC,hK0,h40Word,h40Drop,h40Take,h40Head⟩ :=
      hForty.late X0 hThree
  have hData42 := hFortyTwo.late X0 hThree
  obtain ⟨hSigma42,hC42,ha18,h40Five,h40DropFive,h41Five,hTCanonical,h41Take,
    hHBound,hTBound,hTLength,hU0,hV0,hW0,hEll0,hF0,hP0,h40Reverse,
    hReflected,hForward,h40ThreeMap,h40TailMap,h41State,h41After,hEmpty,
    hZeroSigma,hTLower,hTUpper,hEllOne,hWOne,hRFormula,hRLower,hRUpper,
    hRCases,hr18,hs18,hU1,hE1,hF1,hL1,hK1,hFZero,hLZero,hR2Formula,
    hR2Lower,hR2Upper,h42Five,h42DropFive,h42Take,hYWord,hYBound,
    h42Three,h42ThreeExact⟩ := hData42
  have hData4 := hFourth.late X0 hThree
  obtain ⟨hSigma4,hC4,hE4,hU4,hZ4,hNu4,hYBound4,hABound,hZBound,hZTailBound,
    hYNe,hZNe,hYCons,hZCons,h42Four,h43Four,hRFormula4,hBFormula,
    hBLower,hBUpper,hNuQuot,hGFormula,hZReverse,hZQuot,h42FirstMap,
    h42SecondMap,hSigmaOne,hNuZero,hBSmall,hBIn,h42LastMap,hFourthCases⟩ := hData4
  have hSource := hBase.late X0 hThree hEleven hZero
  dsimp only [U9SevenElevenZeroFifteenSourceData] at hSource
  obtain ⟨hD40Bound,hX41Bound,hN42Bound,hK43Bound,hA44Bound,hP45Bound,
    hRBound,hE44Bound,h40Prior,h41Prior,h42Prior,h43Word,h44Word,h45Word,
    hK43Word,hA44Word,hN42Aligned,hA44Aligned,hE44Aligned,hRNe,hP45Ne,
    hX41Head,hD40Reverse,hK43Reverse,hK43Forward,hRReverse,hRForward,hP45Forward,
    h40PriorMap,h42PriorMap,h44PriorMap,h43Fifth,h44Fifth⟩ := hSource
  have hFortyThree : U9SevenPhaseFortyThreeOriginalData Q B :=
    hFourth.earlier.earlier.earlier
  obtain ⟨h33Head,hSixTrace,h43Three,h43Take,h43TailBound,h43Length,
    h42Port,h42Reverse,h42Scan,h43State,h43TailState,h43Second,h43Third⟩ :=
      hFortyThree.late X0 hThree
  have h43Drop : (Q 43).drop 3=11::15::R := by
    have hh := congrArg (fun W : List Nat => W.drop 3) h43Word
    simpa only [List.drop] using hh
  have hStateAtThree : Terminal16State (11::15::(R++[4,10])) 3 := by
    simpa only [h43Drop,List.cons_append] using h43TailState
  have hAfterEleven : Terminal16State (15::(R++[4,10])) 8 := by
    simpa only [Nat.reduceSub] using
      terminal16_normal_step (15::(R++[4,10])) 3 11 hStateAtThree
        (by decide) (by decide)
  have hRState : Terminal16State (R++[4,10]) 7 := by
    simpa only [Nat.reduceSub] using
      terminal16_normal_step (R++[4,10]) 8 15 hAfterEleven
        (by decide) (by decide)
  have hGeleven : Z43.headD 0=11 := by
    have hh := congrArg (fun W : List Nat => (W.drop 3).headD 0) h43Word
    simpa only [List.drop,List.headD_cons] using hh
  have hTail43 : Z43.tail=15::R := by
    have hh := congrArg (fun W : List Nat => (W.drop 3).tail) h43Word
    simpa only [List.drop,List.tail_cons] using hh
  have hRHead : ((Q 41).drop 3).headD 0=r := by
    have hh := congrArg (fun W : List Nat => (W.drop 3).headD 0) h41Five
    simpa only [List.cons_append,List.nil_append,List.drop,List.headD_cons] using hh
  have hSHead : ((Q 41).drop 4).headD 0=s := by
    have hh := congrArg (fun W : List Nat => (W.drop 4).headD 0) h41Five
    simpa only [List.cons_append,List.nil_append,List.drop,List.headD_cons] using hh
  have hCase : c=1 ∧ e1=0 := by
    rcases hFourthCases with h9|h10|h11
    · have hFalse : (9 : Nat)=11 := h9.2.2.1.symm.trans hGeleven
      exact False.elim ((by decide : ¬(9 : Nat)=11) hFalse)
    · have hFalse : (10 : Nat)=11 := h10.2.2.symm.trans hGeleven
      exact False.elim ((by decide : ¬(10 : Nat)=11) hFalse)
    · refine ⟨h11.1,?_⟩
      change (s+exitCarry T.reverse 1)/10=0
      simpa only [hSHead] using h11.2.1
  obtain ⟨hCOne,hEZero⟩ := hCase
  have hr4 : r=4 := by
    simpa only [hSigmaOne,hCOne,Nat.reduceMul,Nat.reduceAdd] using hRFormula
  have hArithmetic : a≤12 ∧ (a=0 → d=9 ∧ mu=1 ∧ k0=1 ∧
      tau=0 ∧ rho=0 ∧ zeta=1) :=
    original_phase38_cell_bounds sigma tau rho zeta mu
      hSigmaOne hTau hRho hZeta hMu hCOne
  have hTwelve : t=12 := by
    simp only [t,hSigmaOne,hCOne,Nat.reduceMul,Nat.reduceAdd]
  have hFifth : s=(a+1)%10+2+(a+exitCarry H.reverse 1)/10 := by
    change (a+ell0)%10+(t+v0)%10=(a+1)%10+2+v0
    simpa only [hEllOne,hTwelve] using phase40_actual_fifth_eq a v0 hV0
  have hSourceReverse : exitCarry (s::T).reverse 1=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hEZero
  have hState : Terminal16State ((4::s::T)++[10,13]) 1 := by
    simpa only [hr4] using h41After
  have h40Map : paddedScan H ((a+1)/10) 1
      ((a+exitCarry H.reverse 1)%10) 4=T++[10] := by
    simpa only [f0,p0,hEllOne] using h40TailMap
  have hKSame : k1=s/10 := by
    simp only [k1,hLZero,Nat.add_zero]
  have hS2Same : s2=s%10+(s+u1)%10 := by
    simp only [s2,hLZero,Nat.add_zero]
  have hA0Word : A0=s2::aligned T k1 1 := by
    have hh := congrArg (fun W : List Nat => W.drop 4) h42Five
    simpa only [List.cons_append,List.nil_append,List.drop] using hh
  have hA0Aligned : A0=aligned (s::T) 0 1 := by
    calc
      A0=s2::aligned T k1 1 := hA0Word
      _=aligned (s::T) 0 1 := by
        simp only [hS2Same,hKSame,aligned_cons,Nat.add_zero,u1]
  have hImage : bounded (aligned (s::T) 0 1) :=
    Eq.mp (congrArg (fun W : List Nat => bounded W) hA0Aligned) hABound
  have hBSame : Y.headD 0=2*r+e1 := by
    change Y.headD 0=2*((Q 41).drop 3).headD 0+
      (((Q 41).drop 4).headD 0+exitCarry T.reverse 1)/10 at hBFormula
    simpa only [hRHead,hSHead] using hBFormula
  have hBEight : Y.headD 0=8 := by
    simpa only [hr4,hEZero,Nat.reduceMul,Nat.add_zero] using hBSame
  have h42Local : paddedScan A0 0 0
      (8+exitCarry A0.reverse 0) 2=(15::R)++[4] := by
    have hh := h42LastMap
    change paddedScan A0 0 0
      (Y.headD 0+exitCarry A0.reverse 0) 2=Z43.tail++[4] at hh
    rw [hBEight,hTail43] at hh
    exact hh
  have h42Map : paddedScan (aligned (s::T) 0 1) 0 0
      (8+exitCarry (aligned (s::T) 0 1).reverse 0) 2=
        (15::R)++[4] :=
    Eq.mp (congrArg (fun W : List Nat =>
      paddedScan W 0 0 (8+exitCarry W.reverse 0) 2=
        (15::R)++[4]) hA0Aligned) h42Local
  have hNoZero : a=5 → H.headD 0≠0 := by
    intro haFive
    obtain ⟨hdTwelve,hMuZero,hKOne⟩ :=
      original_phase38_five_cell sigma tau rho zeta mu
        hSigmaOne hTau hRho hZeta hMu hCOne haFive
    have hHWord : H=aligned S 1 1 := by
      simp only [H,hKOne]
    exact aligned_one_one_reverse_zero_head_ne_zero S H hMuZero hHWord
  have hCut := phase40_phase42_c15_source_seven H T R a s
    hHBound hTBound hRBound hImage hArithmetic.1 hSourceReverse hState
    hRState hRReverse hFifth h40Map h42Map hNoZero
  have hOldCut := hCut.earlier_cut
  obtain ⟨hdNine,hMuOne,hKOne,hTauZero,hRhoZero,hZetaOne⟩ :=
    hArithmetic.2 hOldCut.phase40_cell_zero
  have hIn : 1-sigma=0 := by
    simp only [hSigmaOne,Nat.sub_self]
  have hPad : p=1+nu := by
    simp only [p,hSigmaOne,hTauZero,hRhoZero,hZetaOne,Nat.reduceSub,
      Nat.reduceMul,Nat.reduceAdd,Nat.zero_add,Nat.add_zero]
  have hScan : phase38Scan G (1-sigma) p=S := hScan38
  have hMap : phase38Scan G 0 (1+nu)=S := by
    simpa only [hIn,hPad] using hScan
  have hHHead : H.headD 0=9 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hOldCut.source_nine
    simpa only [List.headD_cons] using hh
  have hAlignedNine : (aligned S 1 1).headD 0=9 := by
    change (aligned S k0 1).headD 0=9 at hHHead
    simpa only [hKOne] using hHHead
  exact phase38_small_pad_aligned_nine_impossible G S nu
    hSBound hSNe hNu hMuOne hAlignedNine hMap

#print axioms closing_b581_row107_u9_seven_eleven_zero_exclusion_physical
end B581Row107U9SevenElevenZeroExclusionPhysical
end UniformCapLeftTailDynamics
