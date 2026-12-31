import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenFourthElevenSourceTenFollowingPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenPhaseFortyTwoPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenFourthCellPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenLateThirtySixPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581U9SevenOriginalPhaseThirtyEightContraction
import P196.UniformCapLeftTailDynamics.RootEightB581DElevenSourceTenEarlierObstructions

/-! Exclude the complete original D/source10 arm through its SAME earlier
phase32/34 or phase38/40 maps. Both numerical predecessor arms are retained
until their different full-map obstructions apply. All original guards and
the complete phase50/52 predecessor record remain. SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThirtyNinePrefixFilters
open B581Row107U9SevenFourthElevenZeroOnePhysical
open B581Row107U9SevenFourthElevenSourceTenNextPhysical
open B581Row107U9SevenFourthElevenSourceTenFollowingPhysical
open B581Row107U9SevenPhaseFortyTwoPhysical B581Row107U9SevenFourthCellPhysical
open B581Row107U9SevenLateThirtySixPhysical
open B581U9SevenOriginalPhaseThirtyEightContraction
open B581DElevenSourceTenEarlierObstructions
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenDSourceTenExclusionPhysical

private theorem phase42_ten_forces_five
    (s u j : Nat) (hu : u≤1) (hj : j≤1)
    (hE : (s+u)/10=0) (hLower : 2≤s)
    (hHead : (s%10+(s+u)%10)%10+
      (8+(s%10+(s+u)%10+j)/10)=10) :
    s=5 ∧ u=1 := by
  have hSum : s+u≤9 := by omega
  have hSMod : s%10=s := by omega
  have hSumMod : (s+u)%10=s+u := by omega
  simp only [hSMod,hSumMod] at hHead
  let b := 2*s+u
  have hb : b=s+(s+u) := by dsimp only [b]; omega
  have hbBound : b≤18 := by dsimp only [b]; omega
  rw [←hb] at hHead
  have hCases : b=2 ∨ b=11 := by omega
  have hbEleven : b=11 := by dsimp only [b] at hCases; omega
  dsimp only [b] at hbEleven
  omega

private theorem phase40_five_predecessor_cases
    (d mu a u tau rho zeta : Nat)
    (hMu : mu≤1) (hU : u≤1) (hTau : tau≤1)
    (hRho : rho≤1) (hZeta : zeta≤1)
    (hD : d=8+4*tau+2*rho+zeta)
    (hC : (d+mu)/10=1)
    (hA : a=(d+1)%10+(d+mu)%10)
    (hAUpper : a≤12)
    (hFive : (a+1)%10+2+(a+u)/10=5) :
    (a=2 ∧ tau=0 ∧ rho=1 ∧ zeta=0 ∧ mu=1) ∨
      (a=11 ∧ tau=1 ∧ rho=1 ∧ zeta=1 ∧ mu=0) := by
  have hDLower : 9≤d := by omega
  have hDUpper : d≤15 := by omega
  have hForward : (d+1)/10=1 := by omega
  have hACases : a=2 ∨ a=11 := by
    by_cases hSmall : a<9
    · have hQuotient : (a+u)/10=0 := by omega
      have hMod : (a+1)%10=a+1 := by omega
      left
      omega
    · by_cases hNine : a=9
      · have hQuotient : (a+u)/10≤1 := by omega
        have hMod : (a+1)%10=0 := by omega
        omega
      · have hQuotient : (a+u)/10=1 := by omega
        have hForwardA : (a+1)/10=1 := by omega
        right
        omega
  rcases hACases with hTwo|hEleven
  · left
    have hTen : d=10 := by omega
    exact ⟨hTwo,by omega,by omega,by omega,by omega⟩
  · right
    have hFifteen : d=15 := by omega
    exact ⟨hEleven,by omega,by omega,by omega,by omega⟩

private theorem source_ten_original_impossible
    (Q : Nat → List Nat) (B X : List Nat)
    (h42 : U9SevenPhaseFortyTwoOriginalData Q B)
    (hFourth : U9SevenFourthCellOriginalData Q B)
    (h36 : U9SevenLateThirtySixOriginalData Q B)
    (hD : U9SevenFourthElevenZeroOneCutData Q)
    (hThree : Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X)
    (hEleven : ((Q 43).drop 3).headD 0=11)
    (hTen : ((Q 43).drop 4).headD 0=10) : False := by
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
  obtain ⟨hSigma,hC,ha,hWord40,hDrop40,hWord41,hDropT,hTake41,
    hH,hT,hLengthT,hU0,hV0,hW0,hEll0,hF0,hP0,h40Reverse,
    hReflectedCell,hForwardCell,hThreeMap,hTailMap,hWholeState,
    hAfterState,hNil,hCZero,hTLower,hTUpper,hEllOne,hWOne,
    hRFormula42,hRLower,hRUpper,hRCases,hr,hs,hU1,hE1,hF1,hL1,
    hK1,hF1Zero,hL1Zero,hBFormula42,hBLower42,hBUpper42,
    hWord42,hDrop42,hTake42,hYWord,hYBound,hWord42Three,hWord42Fixed⟩ :=
    h42.late X hThree
  obtain ⟨hSigma40,hTau,hRho,hZeta,hWord39,hTake39,hS,hSLength,hSNe,
    hNu,hG,hGForward,hGReflected,hGPad,hGHead,hGBalance,hScan38,hd0,
    hMu,hC40,hK0,hWord40Copy,hDrop40Copy,hTake40,hHead40⟩ :=
    h42.earlier.late X hThree
  obtain ⟨hFSigma,hFC,hFE,hFU,hFZ,hFNu,hFYBound,hFABound,hFZBound,
    hFZTailBound,hFYNe,hFZNe,hFYCons,hFZCons,hFWord42,hFWord43,
    hFRFormula,hFBFormula,hFBLower,hFBUpper,hFNuFormula,hFGFormula,
    hFZReverse,hFTarget,hFScan,hFRest,hSigmaOne,hFNuZero,hFBUpperEight,
    hFOuterZero,hFRestZero,hFCases⟩ := hFourth.late X hThree
  have hSelected : c=1 ∧
      ((((Q 41).drop 4).headD 0+exitCarry T.reverse 1)/10)=0 := by
    rcases hFCases with hNine|hTenCase|hElevenCase
    · have hh := hNine.2.2.1
      omega
    · have hh := hTenCase.2.2
      omega
    · exact ⟨hElevenCase.1,hElevenCase.2.1⟩
  have hCOne : c=1 := hSelected.1
  have hSHead : ((Q 41).drop 4).headD 0=s :=
    congrArg (fun L : List Nat => (L.drop 4).headD 0) hWord41
  have hEHead := congrArg (fun z : Nat => (z+exitCarry T.reverse 1)/10) hSHead
  have hEZero : e1=0 := hEHead.symm.trans hSelected.2
  have hTwelve : t=12 := by
    simpa only [t,hSigmaOne,hCOne] using (rfl : 9+2*1+1=12)
  have hSLower : 2≤s := by
    have hh : s=(a+1)%10+2+v0 := by
      simpa only [s,hEllOne,hTwelve] using phase40_actual_fifth_eq a v0 hV0
    omega
  let A := (Q 42).drop 4
  let J := aligned T k1 1
  have hAWord : A=s2::J :=
    congrArg (fun L : List Nat => L.drop 4) hWord42
  have hJ : bounded J := fun x hx => hD.preceding_bounded x
    (by change x∈A; rw [hAWord]; exact List.mem_cons_of_mem s2 hx)
  let j := exitCarry J.reverse 0
  have hj : j≤1 := exit_bound J.reverse 0 (by decide)
    (fun x hx => hJ x (List.mem_reverse.mp hx))
  have hSourceCell : s2%10+(8+(s2+j)/10)=10 := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hD.preceding_map
    change (paddedScan A 0 0 (8+exitCarry A.reverse 0) 2).headD 0=
      (((Q 43).drop 4)++[4]).headD 0 at hh
    have hSourceNe := hD.source_nonempty
    have hTargetHead : (((Q 43).drop 4)++[4]).headD 0=10 := by
      cases hTail : (Q 43).drop 4 with
      | nil => exact False.elim (hSourceNe hTail)
      | cons x R =>
        simpa only [hTail,List.cons_append,List.headD_cons] using hTen
    rw [hAWord,padded_scan_cons] at hh
    simpa only [List.headD_cons,List.reverse_cons,exit_append,exitCarry,
      j,Nat.add_zero,hTargetHead] using hh
  have hS2 : s2=s%10+(s+u1)%10 := by
    simp only [s2,hL1Zero,Nat.add_zero]
  have hTenEquation : (s%10+(s+u1)%10)%10+
      (8+(s%10+(s+u1)%10+j)/10)=10 := by
    simpa only [hS2] using hSourceCell
  have hSU := phase42_ten_forces_five s u1 j hU1 hj hEZero hSLower hTenEquation
  have hFive : s=5 := hSU.1
  have hTReverse : exitCarry T.reverse 1=1 := hSU.2
  have hAUpper : a≤12 :=
    (original_phase38_cell_bounds sigma tau rho zeta mu
      hSigmaOne hTau hRho hZeta hMu hCOne).1
  have hDFormula : d0=8+4*tau+2*rho+zeta := by
    simpa only [d0,hSigmaOne] using
      (rfl : 10-2*1+4*tau+2*rho+zeta=8+4*tau+2*rho+zeta)
  have hSFormula : s=(a+1)%10+2+v0 := by
    simpa only [s,hEllOne,hTwelve] using phase40_actual_fifth_eq a v0 hV0
  have hFifthEquation : (a+1)%10+2+(a+u0)/10=5 :=
    hSFormula.symm.trans hFive
  have hPredecessors := phase40_five_predecessor_cases
    d0 mu a u0 tau rho zeta hMu hU0 hTau hRho hZeta hDFormula
      hCOne rfl hAUpper hFifthEquation
  have hTNe : T≠[] := by
    intro hTNil
    have hSLengthZero : S.length=0 := by
      simpa only [hTNil,H,aligned_length,List.length_nil] using hLengthT.symm
    exact hSNe (List.length_eq_zero.mp hSLengthZero)
  rcases hPredecessors with
      ⟨hTwo,hTauZero,hRhoOne,hZetaZero,hMuOne⟩ |
      ⟨hElevenA,hTauOne,hRhoOne,hZetaOne,hMuZero⟩
  · have hK0One : k0=1 := by
      simpa only [k0,d0,hSigmaOne,hTauZero,hRhoOne,hZetaZero] using
        (rfl : ((10-2*1+4*0+2*1+0)+1)/10=1)
    have hF0Zero : f0=0 := by
      simpa only [f0,hTwo,hEllOne] using (rfl : (2+1)/10=0)
    have hP0Pad : p0=2+u0 := by
      have hSmall : 2+u0<10 :=
        Nat.lt_of_le_of_lt (Nat.add_le_add_left hU0 2) (by decide)
      simpa only [p0,hTwo] using Nat.mod_eq_of_lt hSmall
    have hImage : bounded (aligned S 1 1) := by
      simpa only [H,hK0One] using hH
    have hMap38 : phase38Scan (aligned ((Q 37).drop 6) 1 0) 0
        (2+exitCarry (aligned ((Q 37).drop 6) 1 0).reverse 0)=S := by
      have hh := hScan38
      change phase38Scan (aligned ((Q 37).drop 6) sigma 0) (1-sigma)
        (2*(1-sigma)+4*tau+2*rho+zeta+
          exitCarry (aligned ((Q 37).drop 6) sigma 0).reverse 0)=S at hh
      simpa only [hSigmaOne,hTauZero,hRhoOne,hZetaZero,
        Nat.reduceSub,Nat.reduceMul,Nat.reduceAdd,Nat.zero_add,Nat.add_zero]
        using hh
    have hNuActual : exitCarry (aligned ((Q 37).drop 6) 1 0).reverse 0≤1 := by
      have hh := hNu
      change exitCarry (aligned ((Q 37).drop 6) sigma 0).reverse 0≤1 at hh
      simpa only [hSigmaOne] using hh
    have hMap40 : paddedScan (aligned S 1 1) 0 1
        (2+exitCarry (aligned S 1 1).reverse 1) 4=T++[10] := by
      have hh := hTailMap
      change paddedScan H f0 1 p0 4=T++[10] at hh
      rw [hF0Zero,hP0Pad] at hh
      simpa only [H,hK0One,u0] using hh
    exact phase38_phase40_pad_two_positive_ports_impossible
      (aligned ((Q 37).drop 6) 1 0) S T
      (exitCarry (aligned ((Q 37).drop 6) 1 0).reverse 0)
      hS hT hImage hSNe hTNe hNuActual hMuOne hTReverse hMap38 hMap40
  · obtain ⟨V0,hWord31,hWord33,hDrop33,hTake33,hWBound,hWImage,
      hVBound,hLengthV,hVNe,hWNe,hSigma32,hImage32Bit,hWState,hVState,
      hFrame32,hMap32,hComplement,hOldCorrelation⟩ :=
      h36.earlier.earlier.late X hThree
    have hVCanonical : V0=(Q 33).drop 6 := hDrop33.symm
    subst V0
    obtain ⟨P0,Z0,hWord35,hDrop35,hTake35,hWord37,hDrop37,hTake37,
      hVBound36,hVImage,hPBound,hPImage,hZBound,
      hVNe36,hPNe,hZNe,hLengthP,hLengthZ,hSigma36,hTau36,hRho36,
      hImage34Bit,hImage36Bit,hVForward,hPForward,hVState36,hPState,hZState,
      hFrame34,hMap34,hFrame36,hMap36⟩ := h36.late X hThree
    have hPCanonical : P0=(Q 35).drop 6 := hDrop35.symm
    subst P0
    have h32Actual : paddedScan (aligned ((Q 31).drop 6) 0 0) 1 0
        (3+exitCarry (aligned ((Q 31).drop 6) 0 0).reverse 0) 8=
          (Q 33).drop 6++[16] := by
      change paddedScan (aligned ((Q 31).drop 6) 0 0) 1 0
        (2+sigma+exitCarry (aligned ((Q 31).drop 6) 0 0).reverse 0) 8=
          (Q 33).drop 6++[16] at hMap32
      simpa only [hSigmaOne,Nat.reduceAdd] using hMap32
    have h34Actual : paddedScan (aligned ((Q 33).drop 6) 1 1) 0 1
        (6+exitCarry (aligned ((Q 33).drop 6) 1 1).reverse 1) 4=
          (Q 35).drop 6++[10] := by
      change paddedScan (aligned ((Q 33).drop 6) 1 1) 0 1
        (3+2*sigma+tau+exitCarry (aligned ((Q 33).drop 6) 1 1).reverse 1) 4=
          (Q 35).drop 6++[10] at hMap34
      simpa only [hSigmaOne,hTauOne,Nat.reduceMul,Nat.reduceAdd] using hMap34
    exact phase32_phase34_positive_ports_impossible
      ((Q 31).drop 6) ((Q 33).drop 6) ((Q 35).drop 6)
      hWBound hVBound36 hPBound hWImage hVImage hVNe36 hPNe hWState
      hSigmaOne hTauOne hRhoOne h32Actual h34Actual

structure U9SevenDSourceTenExclusionOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenFourthElevenSourceTenFollowingOriginalData Q B
  phase42 : U9SevenPhaseFortyTwoOriginalData Q B
  fourth : U9SevenFourthCellOriginalData Q B
  phase36 : U9SevenLateThirtySixOriginalData Q B
  source_ten_excluded : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      ((Q 43).drop 3).headD 0=11 →
      exitCarry ((Q 45).drop 4).reverse 1=0 →
      exitCarry ((Q 47).drop 3).reverse 1=1 →
      ((Q 43).drop 4).headD 0≠10

theorem closing_b581_row107_u9_seven_d_source_ten_exclusion_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenDSourceTenExclusionOriginalData Q B := by
  have hKeep := closing_b581_row107_u9_seven_fourth_eleven_source_ten_following_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  have h42 := closing_b581_row107_u9_seven_phase42_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hFourth := closing_b581_row107_u9_seven_fourth_cell_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  have h36 := closing_b581_row107_u9_seven_late_thirty_six_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  refine ⟨hKeep.1,hKeep.2.1,
    { earlier := hKeep.2.2
      phase42 := h42.2.2
      fourth := hFourth.2.2
      phase36 := h36.2.2
      source_ten_excluded := ?_ }⟩
  intro X hThree hEleven hPZero hZOne hTen
  have hD := (hKeep.2.2.earlier.late X hThree hEleven hPZero hZOne).1
  exact source_ten_original_impossible Q B X h42.2.2 hFourth.2.2 h36.2.2
    hD hThree hEleven hTen

end B581Row107U9SevenDSourceTenExclusionPhysical
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581Row107U9SevenDSourceTenExclusionPhysical.closing_b581_row107_u9_seven_d_source_ten_exclusion_physical
