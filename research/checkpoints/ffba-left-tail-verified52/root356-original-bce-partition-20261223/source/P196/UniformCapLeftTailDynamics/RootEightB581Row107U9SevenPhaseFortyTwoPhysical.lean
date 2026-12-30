import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenPhaseFortyPrefixPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581U9SevenPhaseFortyFullCut
import P196.UniformCapLeftTailDynamics.RootEightB581U9SevenPhaseFortyOneAlignedImage
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyOneFortyFiveComplete

/-! Original D7 phase40--42 attachment with complete canonical tails.
The earlier original40 record and all four accepted physical traces remain.
The actual d0/c correlation removes the raw t=9 crossing only in this
original carrier. The raw suppliers and their premises are unchanged.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open PhaseFortyHeadExclusion PhaseFortyOneFortyFiveComplete
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open B581Row107U9SevenPhaseFortyPrefixPhysical
open B581U9SevenPhaseFortyFullCut B581U9SevenPhaseFortyOneAlignedImage
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenPhaseFortyTwoPhysical

abbrev U9SevenPhaseFortyTwoCutData (Q : Nat → List Nat) : Prop :=
  let sigma := exitCarry ((Q 31).drop 6).reverse 0
  let tau := exitCarry ((Q 33).drop 6).reverse 1
  let rho := exitCarry ((Q 35).drop 6).reverse 1
  let zeta := exitCarry ((Q 37).drop 6).reverse 0
  let d0 := 10-2*sigma+4*tau+2*rho+zeta
  let S := (Q 39).drop 5
  let mu := exitCarry S.reverse 1
  let c := (d0+mu)/10
  let k0 := (d0+1)/10
  let a := (d0+1)%10+(d0+mu)%10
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
  sigma≤1 ∧ c≤1 ∧ a≤18 ∧
    Q 40=[2,14,1,t,a]++H ∧ (Q 40).drop 5=H ∧
    Q 41=[10,7,6,r,s]++T ∧ T=(Q 41).drop 5 ∧
    (Q 41).take 5=[10,7,6,r,s] ∧
    bounded H ∧ bounded T ∧ T.length=H.length ∧
    u0≤1 ∧ v0≤1 ∧ w0≤1 ∧ ell0≤1 ∧ f0≤1 ∧ p0≤9 ∧
    exitCarry (Q 40).reverse 1=0 ∧
    p0+10*v0=a+u0 ∧ (a+ell0)%10+10*f0=a+ell0 ∧
    paddedScan (t::a::H) 0 1 (1+w0) 4=(r::s::T)++[10] ∧
    paddedScan H f0 1 p0 4=T++[10] ∧
    Terminal16State (Q 41++[10,13]) 8 ∧
    Terminal16State ((r::s::T)++[10,13]) 1 ∧
    (H=[] → T=[] ∧ p0+f0=6) ∧
    (sigma=0 → c=1) ∧ 10≤t ∧ t≤12 ∧ ell0=1 ∧ w0=1 ∧
    r=1+2*sigma+c ∧ 2≤r ∧ r≤4 ∧ (r=2 ∨ r=3 ∨ r=4) ∧
    r≤18 ∧ s≤18 ∧
    u1≤1 ∧ e1≤1 ∧ f1≤1 ∧ l1≤1 ∧ k1≤1 ∧
    f1=0 ∧ l1=0 ∧ r2=2*r+e1 ∧ 4≤r2 ∧ r2≤9 ∧
    Q 42=[1,15,12+f1,r2,s2]++aligned T k1 1 ∧
    (Q 42).drop 5=aligned T k1 1 ∧
    (Q 42).take 5=[1,15,12+f1,r2,s2] ∧
    Y=[r2,s2]++aligned T k1 1 ∧ bounded Y ∧
    Q 42=[1,15,12+f1]++Y ∧ Q 42=[1,15,12]++Y

structure U9SevenPhaseFortyTwoOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenPhaseFortyPrefixOriginalData Q B
  physical_trace : PhaseThirtyOneThirtyEightTrace Q ∧
    PhaseThirtySevenFortyTerminalTrace Q ∧ FortyHeadTrace Q ∧
      FortyOneFortyFiveTrace Q
  late : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      U9SevenPhaseFortyTwoCutData Q
  phase42_three : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      Q 42=[1,15,12]++(Q 42).drop 3 ∧ bounded ((Q 42).drop 3)

theorem closing_b581_row107_u9_seven_phase42_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenPhaseFortyTwoOriginalData Q B := by
  have hOld := closing_b581_row107_u9_seven_phase40_prefix_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hComplete := returning_phase41_fortyfive_complete Q h
  have hForty : FortyHeadTrace Q := hComplete.2.2.1
  have hFollowing : FortyOneFortyFiveTrace Q := hComplete.2.2.2
  have hBoth : ∀ X : List Nat,
      Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
        U9SevenPhaseFortyTwoCutData Q ∧
          (Q 42=[1,15,12]++(Q 42).drop 3 ∧ bounded ((Q 42).drop 3)) := by
    intro X hThree
    let sigma := exitCarry ((Q 31).drop 6).reverse 0
    let tau := exitCarry ((Q 33).drop 6).reverse 1
    let rho := exitCarry ((Q 35).drop 6).reverse 1
    let zeta := exitCarry ((Q 37).drop 6).reverse 0
    let d0 := 10-2*sigma+4*tau+2*rho+zeta
    let S := (Q 39).drop 5
    let mu := exitCarry S.reverse 1
    let c := (d0+mu)/10
    let k0 := (d0+1)/10
    let a := (d0+1)%10+(d0+mu)%10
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
    obtain ⟨hSigma,hTau,hRho,hZeta,hWord39,hTake39,hS,hSLength,hSNe,
      hNu,hG,hGForward,hGReflected,hGPad,hGHead,hGBalance,hScan38,hd0,
      hMu,hC,hK0,hWord40,hDrop40,hTake40,hHead40⟩ :=
      hOld.2.2.late X hThree
    have hQ40Bound : bounded (Q 40) := hForty.1
    have hQ41Bound : bounded (Q 41) := hForty.2.1
    have hPhase40Map : phase40Prefix (Q 40)=Q 41++[10] := hForty.2.2.1
    have hOriginal40Word : Q 40=[2,14,1,t,a]++H := hWord40
    have hSource : bounded ([2,14,1,t,a]++H) :=
      Eq.mp (congrArg (fun A : List Nat => bounded A) hOriginal40Word) hQ40Bound
    have hMapSource : phase40Prefix ([2,14,1,t,a]++H)=Q 41++[10] :=
      Eq.mp (congrArg (fun A : List Nat =>
        phase40Prefix A=Q 41++[10]) hOriginal40Word) hPhase40Map
    have ha : a≤18 := hSource a
      (List.mem_append.mpr (Or.inl
        (List.mem_cons_of_mem 2 (List.mem_cons_of_mem 14
          (List.mem_cons_of_mem 1 (List.mem_cons_of_mem t List.mem_cons_self))))))
    obtain ⟨T0,hWord41,hDrop41,hTake41,hH,hT,hLengthT,
      hU0,hV0,hW0,hEll0,hF0,hP0,hReverseSource,hReflectedCell,
      hForwardCell,hThreeMap,hTailMap,hWholeState,hAfterState,hNil⟩ :=
      phase40_u9_seven_five_cell_complete_cut H (Q 41) sigma c a
        hSigma hC hSource hQ41Bound hMapSource
    have hTCanonical : T0=T := hDrop41
    subst T0
    have hDropT : T=(Q 41).drop 5 := rfl
    have hQ40Reverse : exitCarry (Q 40).reverse 1=0 :=
      Eq.mp (congrArg (fun A : List Nat =>
        exitCarry A.reverse 1=0) hOriginal40Word.symm) hReverseSource

    have hD0Def : d0=10-2*sigma+4*tau+2*rho+zeta := rfl
    have hCDef : c=(d0+mu)/10 := rfl
    have hTDef : t=9+2*sigma+c := rfl
    have hCZero : sigma=0 → c=1 := by
      intro hZero
      omega
    have hTLower : 10≤t := by
      by_cases hZero : sigma=0
      · have hc1 := hCZero hZero
        omega
      · omega
    have hTUpper : t≤12 := by omega
    have hEllOne : ell0=1 := by dsimp [ell0]; omega
    have hWOne : w0=1 := by dsimp [w0]; omega
    have hRDef : r=t%10+1+w0 := rfl
    have hRFormula : r=1+2*sigma+c := by omega
    have hRLower : 2≤r := by omega
    have hRUpper : r≤4 := by omega
    have hRCases : r=2 ∨ r=3 ∨ r=4 := by omega
    have hr : r≤18 := by omega
    have hs : s≤18 := hQ41Bound s (by
      rw [hWord41]
      exact List.mem_append.mpr (Or.inl
        (List.mem_cons_of_mem 10 (List.mem_cons_of_mem 7
          (List.mem_cons_of_mem 6 (List.mem_cons_of_mem r List.mem_cons_self))))))
    obtain ⟨hU1,hE1,hF1,hL1,hK1,hAligned41⟩ :=
      phase41_five_prefix_aligned_image T r s hT hr hs
    have hE1Bound : e1≤1 := hE1
    have hF1Zero : f1=0 := by dsimp [f1]; omega
    have hL1Zero : l1=0 := by dsimp [l1]; omega
    have hR2Def : r2=r%10+(r+e1)%10 := rfl
    have hR2Formula : r2=2*r+e1 := by omega
    have hR2Lower : 4≤r2 := by omega
    have hR2Upper : r2≤9 := by omega
    obtain ⟨U,hQ42Bound,hQ43Bound,hQ44Bound,hQ45Bound,hQ41Forward,
      hPhase41Map,hFollowingRest⟩ := hFollowing.2
    have hMap42Source :
        Q 42=aligned ([10,7,6,r,s]++T) 1 1 :=
      hPhase41Map.trans (congrArg (fun A : List Nat => aligned A 1 1) hWord41)
    have hWord42 :
        Q 42=[1,15,12+f1,r2,s2]++aligned T k1 1 :=
      hMap42Source.trans hAligned41
    have hDrop42 : (Q 42).drop 5=aligned T k1 1 :=
      congrArg (fun A : List Nat => A.drop 5) hWord42
    have hTake42 : (Q 42).take 5=[1,15,12+f1,r2,s2] :=
      congrArg (fun A : List Nat => A.take 5) hWord42
    have hYWord : Y=[r2,s2]++aligned T k1 1 :=
      congrArg (fun A : List Nat => A.drop 3) hWord42
    have hJoin42 :
        [1,15,12+f1,r2,s2]++aligned T k1 1=[1,15,12+f1]++Y :=
      congrArg (fun A : List Nat => [1,15,12+f1]++A) hYWord.symm
    have hWord42Three : Q 42=[1,15,12+f1]++Y := hWord42.trans hJoin42
    have hYBound : bounded Y := fun x hx => hQ42Bound x
      (by rw [hWord42Three]; exact List.mem_append.mpr (Or.inr hx))
    have hWord42Fixed : Q 42=[1,15,12]++Y := by
      simpa only [hF1Zero,Nat.add_zero] using hWord42Three
    exact ⟨⟨hSigma,hC,ha,hOriginal40Word,hDrop40,hWord41,hDropT,
      hTake41,hH,hT,hLengthT,hU0,hV0,hW0,
      hEll0,hF0,hP0,hQ40Reverse,hReflectedCell,hForwardCell,hThreeMap,
      hTailMap,hWholeState,hAfterState,hNil,hCZero,hTLower,hTUpper,
      hEllOne,hWOne,hRFormula,hRLower,hRUpper,hRCases,hr,
      hs,hU1,hE1,hF1,hL1,hK1,hF1Zero,
      hL1Zero,hR2Formula,hR2Lower,hR2Upper,hWord42,hDrop42,hTake42,
      hYWord,hYBound,hWord42Three,hWord42Fixed⟩,hWord42Fixed,hYBound⟩
  exact ⟨hOld.1,hOld.2.1,
    { earlier := hOld.2.2
      physical_trace := hComplete
      late := fun X hThree => (hBoth X hThree).1
      phase42_three := fun X hThree => (hBoth X hThree).2 }⟩

#print axioms closing_b581_row107_u9_seven_phase42_physical
end B581Row107U9SevenPhaseFortyTwoPhysical
end UniformCapLeftTailDynamics
