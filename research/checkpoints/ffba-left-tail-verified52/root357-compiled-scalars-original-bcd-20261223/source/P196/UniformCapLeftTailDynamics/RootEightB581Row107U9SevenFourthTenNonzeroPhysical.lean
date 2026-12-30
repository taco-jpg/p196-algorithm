import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenFourthTenElevenPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581FourthTenZeroSourcePortExclusion

/-! Remove the original fourth10/source0 arm using its SAME phase44/46 maps.
The complete original record and accepted remaining-row producer survive.
The earlier canonical cut and the target11/12 classification are adopted.
No MiddleTargets premise or additional top-level guard is introduced.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenPhaseFortyTwoLower
open PhaseFortyThreeSevenSevenEarlier PhaseFortyThreeSevenSevenSameJ
open PhaseFortyThreeSevenSevenSixtySources PhaseFortyThreeSevenSevenSixtyRefined
open PhaseFortyThreeSevenSevenOpeningRows PhaseFortyThreeSevenEvenOpening
open PhaseFortyThreeSevenEightOpeningSources PhaseFortyThreeSevenEightFollowingSources
open PhaseFortyThreeSevenEightLeadingSources PhaseFortyThreeSevenEightTenFollowing
open PhaseFortyThreeSevenEightSixRemainingRows
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
open B581Row107U9SevenAcceptedEightPhysical B581Row107U9SevenFourthCellPhysical
open B581U9SevenFourthNineLateContraction B581U9SevenFourthTenElevenLateContraction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
open PhaseFourteenThirtySmallOnePrefixInverse
open B581Row107U9SevenFourthTenElevenPhysical B581FourthTenZeroSourcePortExclusion
namespace B581Row107U9SevenFourthTenNonzeroPhysical

abbrev SevenEightFourthTenElevenReducedCarryCases (Q : Nat → List Nat) : Prop :=
  let g := ((Q 43).drop 3).headD 0
  let a := exitCarry ((Q 43).drop 4).reverse 0
  let b := exitCarry ((Q 45).drop 4).reverse 1
  let r := exitCarry ((Q 47).drop 3).reverse 1
  let t := exitCarry ((Q 48).drop 3).reverse 0
  let z := (Q 49).tail.tail.headD 0
  (g=10 ∧ a=1 ∧ b=0 ∧ r=0 ∧ t=0 ∧ z=12) ∨
  (g=11 ∧ a=1 ∧
    ((b=0 ∧ r=0 ∧ z=11) ∨
     (b=0 ∧ r=1 ∧ z=12) ∨
     (b=1 ∧ r=0 ∧ t=0 ∧ z=12)))

structure U9SevenFourthTenNonzeroOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenFourthTenElevenOriginalData Q B
  late : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      exitCarry ((Q 43).drop 4).reverse 0=1 ∧
      (((Q 43).drop 3).headD 0=10 →
        exitCarry ((Q 43).drop 4).reverse 0=1) ∧
      SevenEightFourthTenElevenReducedCarryCases Q

theorem closing_b581_row107_u9_seven_fourth_ten_nonzero_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenFourthTenNonzeroOriginalData Q B := by
  have hOld := closing_b581_row107_u9_seven_fourth_ten_eleven_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  refine ⟨hOld.1,hOld.2.1,
    { earlier := hOld.2.2
      late := ?_ }⟩
  intro X hThree
  have hEarlier : SevenSevenEarlierTrace Q :=
    (hOld.2.2.earlier.earlier.opening X hThree).1
  have hOpening : SevenEightOpeningFacts Q :=
    (hOld.2.2.earlier.late X hThree).2.2.2.2.2
  have hThird : (Q 43).tail.tail.headD 0=9 :=
    (hOld.2.2.earlier.earlier.late X hThree).1
  have hNoZero :
      ((Q 43).drop 3).headD 0=10 →
      exitCarry ((Q 43).drop 4).reverse 0=0 →
      exitCarry ((Q 45).drop 4).reverse 1=1 →
      exitCarry ((Q 47).drop 3).reverse 1=1 → False := by
    intro hTen hZero hOne hTargetOne
    have hFourth : ((Q 43).drop 3).headD 0=10 ∨
        ((Q 43).drop 3).headD 0=11 := Or.inl hTen
    obtain ⟨L,M,W,N,Z,Y,H,h43,h44,h45,h46,h47,h48,h49,
      hLb,hMb,hWb,hNb,hZb,hYb,hHb,hLNe,hMNe,hWNe,hNNe,
      hZLengthTwo,hYLengthTwo,hHLengthTwo,hLf,hLr,hWf,hWr,
      hZf,hZr,hHf,hHr,hMAligned,hNAligned,hYAligned,hMap44,hMap46,
      hMap48,hMLength,hWLength,hNLength,hZLength,hYLength,hHLength,
      hLHeadLower,hLHeadUpper,hHHeadLower⟩ := hEarlier
    obtain ⟨hWHeadIn,hLHeadsIn,hMHeadIn,hMReverseIn,hWTailReverseIn,
      hNHeadIn,hZHeadIn,hZTailReverseIn,hYHeadIn,hYReverseIn,
      hHTailReverseIn⟩ := hOpening
    have splitTwo : ∀ V : List Nat, 2≤V.length →
        ∃ v w R, V=v::w::R := by
      intro V hLen
      cases V with
      | nil =>
        have hBad : 2≤(0 : Nat) := hLen
        omega
      | cons v V =>
        cases V with
        | nil =>
          have hBad : 2≤(1 : Nat) := hLen
          omega
        | cons w R => exact ⟨v,w,R,rfl⟩
    have hLLengthTwo : 2≤L.length := by
      cases L with
      | nil => exact False.elim (hLNe rfl)
      | cons l L1 =>
        cases L1 with
        | nil =>
          have hZero : ((Q 43).drop 3).headD 0=0 :=
            congrArg (fun V : List Nat => (V.drop 3).headD 0) h43
          rcases hFourth with hTen | hEleven <;> omega
        | cons l1 S =>
          have hLen : 2≤S.length+1+1 := by omega
          simpa only [List.length_cons] using hLen
    obtain ⟨l0,g,S,rfl⟩ := splitTwo L hLLengthTwo
    have hl0 : l0=9 :=
      (congrArg (fun V : List Nat => V.tail.tail.headD 0) h43).symm.trans hThird
    subst l0
    have hGSource : ((Q 43).drop 3).headD 0=g :=
      congrArg (fun V : List Nat => (V.drop 3).headD 0) h43
    have hG : g=10 ∨ g=11 := by
      rcases hFourth with hTen | hEleven
      · exact Or.inl (hGSource.symm.trans hTen)
      · exact Or.inr (hGSource.symm.trans hEleven)
    have hMLengthTwo : 2≤M.length := by omega
    have hWLengthTwo : 2≤W.length := by omega
    have hNLengthTwo : 2≤N.length := by omega
    obtain ⟨m0,m,M2,rfl⟩ := splitTwo M hMLengthTwo
    have hm0 : m0=9 :=
      (congrArg (fun V : List Nat => V.tail.tail.headD 0) h44).symm.trans hMHeadIn
    subst m0
    obtain ⟨w0,w,P,rfl⟩ := splitTwo W hWLengthTwo
    have hw0 : w0=5 :=
      (congrArg (fun V : List Nat => V.tail.tail.headD 0) h45).symm.trans hWHeadIn
    subst w0
    obtain ⟨n0,n,N2,rfl⟩ := splitTwo N hNLengthTwo
    have hn0 : n0=11 :=
      (congrArg (fun V : List Nat => V.tail.headD 0) h46).symm.trans hNHeadIn
    subst n0
    obtain ⟨z0,j,Z2,rfl⟩ := splitTwo Z hZLengthTwo
    have hz0 : z0=11 :=
      (congrArg (fun V : List Nat => V.tail.headD 0) h47).symm.trans hZHeadIn
    subst z0
    have hS : bounded S := fun x hx => hLb x
      (List.mem_cons_of_mem 9 (List.mem_cons_of_mem g hx))
    have hM2 : bounded M2 := fun x hx => hMb x
      (List.mem_cons_of_mem 9 (List.mem_cons_of_mem m hx))
    have hP : bounded P := fun x hx => hWb x
      (List.mem_cons_of_mem 5 (List.mem_cons_of_mem w hx))
    have hN2 : bounded N2 := fun x hx => hNb x
      (List.mem_cons_of_mem 11 (List.mem_cons_of_mem n hx))
    have hZ2 : bounded Z2 := fun x hx => hZb x
      (List.mem_cons_of_mem 11 (List.mem_cons_of_mem j hx))
    let a := exitCarry S.reverse 0
    let b := exitCarry P.reverse 1
    let d := exitCarry N2.reverse 1
    have ha : a≤1 := exit_bound S.reverse 0 (by decide)
      (fun x hx => hS x (List.mem_reverse.mp hx))
    have hb : b≤1 := exit_bound P.reverse 1 (by decide)
      (fun x hx => hP x (List.mem_reverse.mp hx))
    have hd : d≤1 := exit_bound N2.reverse 1 (by decide)
      (fun x hx => hN2 x (List.mem_reverse.mp hx))
    have hAOuter : (9+(g+a)/10)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hLr
    have hGCarry : (g+a)/10=1 := by
      rcases hG with hTen | hEleven <;> omega
    have hTailLReverse : exitCarry (g::S).reverse 0=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hGCarry
    have hMCells :
        9::m::M2=9::(g%10+(g+a)%10)::aligned S (g/10) 0 := by
      simpa only [aligned_cons,hTailLReverse,Nat.reduceAdd,Nat.reduceDiv,
        Nat.reduceMod,Nat.add_zero] using hMAligned
    have hM : m=g%10+(g+a)%10 :=
      congrArg (fun V : List Nat => V.tail.headD 0) hMCells
    have hMImageTail : M2=aligned S (g/10) 0 :=
      congrArg (fun V : List Nat => V.tail.tail) hMCells
    have hMReverse : exitCarry (9::m::M2).reverse 0=0 :=
      Eq.mp (congrArg (fun V : List Nat =>
        exitCarry V.tail.tail.reverse 0=0) h44) hMReverseIn
    have hMTailReverse : exitCarry (m::M2).reverse 0=0 := by
      have hCarry : (9+exitCarry (m::M2).reverse 0)/10=0 := by
        simpa only [List.reverse_cons,exit_append,exitCarry] using hMReverse
      omega
    have hScan44 : paddedScan (9::m::M2) 1 0 5 8=(5::w::P)++[16] := by
      simpa only [sevenFollowingResidual,paddedScan,hMReverse,Nat.reduceAdd]
        using hMap44
    have hCell44 := (padded_scan_cons 9 (m::M2) 1 0 5 8).symm.trans hScan44
    have hRest44 : paddedScan (m::M2) 1 0 9 8=(w::P)++[16] := by
      simpa only [hMTailReverse,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
        using congrArg (fun V : List Nat => V.tail) hCell44
    have hCell44Second := (padded_scan_cons m M2 1 0 9 8).symm.trans hRest44
    have hW : w=(m+1)%10+9 :=
      (congrArg (fun V : List Nat => V.headD 0) hCell44Second).symm
    have hAfter44 : paddedScan M2 ((m+1)/10) 0
        ((m+exitCarry M2.reverse 0)%10) 8=P++[16] :=
      congrArg (fun V : List Nat => V.tail) hCell44Second
    have hWTailReverse : exitCarry (w::P).reverse 1=1 :=
      Eq.mp (congrArg (fun V : List Nat =>
        exitCarry V.tail.tail.tail.reverse 1=1) h45) hWTailReverseIn
    have hB : (w+b)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hWTailReverse
    have hNCells :
        11::n::N2=11::(w%10+(w+b)%10)::aligned P (w/10) 1 := by
      simpa only [aligned_cons,hWTailReverse,Nat.reduceAdd,Nat.reduceDiv,
        Nat.reduceMod,Nat.add_zero] using hNAligned
    have hN : n=w%10+(w+b)%10 :=
      congrArg (fun V : List Nat => V.tail.headD 0) hNCells
    have hNImageTail : N2=aligned P (w/10) 1 :=
      congrArg (fun V : List Nat => V.tail.tail) hNCells
    have hNTailBound : exitCarry (n::N2).reverse 1≤1 :=
      exit_bound (n::N2).reverse 1 (by decide)
        (fun x hx => hNb x (List.mem_cons_of_mem 11 (List.mem_reverse.mp hx)))
    have hNTailDef : exitCarry (n::N2).reverse 1=(n+d)/10 := by
      simp only [List.reverse_cons,exit_append,exitCarry]
    have hNReverse : exitCarry (11::n::N2).reverse 1=1 := by
      have hCarry :
          exitCarry (11::n::N2).reverse 1=
            (11+exitCarry (n::N2).reverse 1)/10 := by
        simp only [List.reverse_cons,exit_append,exitCarry]
      omega
    have hNPad :
        (11+exitCarry (n::N2).reverse 1)%10=
          1+exitCarry (n::N2).reverse 1 := by omega
    have hScan46 : paddedScan (11::n::N2) 1 1 9 4=11::j::Z2 := by
      simpa only [sevenPhase46Residual,paddedScan,hNReverse,
        Nat.reduceMul,Nat.reduceAdd] using hMap46.symm
    have hCell46 := (padded_scan_cons 11 (n::N2) 1 1 9 4).symm.trans hScan46
    have hRest46 : paddedScan (n::N2) 1 1
        (1+exitCarry (n::N2).reverse 1) 4=j::Z2 := by
      simpa only [hNPad,Nat.reduceAdd,Nat.reduceDiv]
        using congrArg (fun V : List Nat => V.tail) hCell46
    have hCell46Second :=
      (padded_scan_cons n N2 1 1 (1+exitCarry (n::N2).reverse 1) 4).symm.trans hRest46
    have hJ : j=(n+1)%10+1+(n+d)/10 := by
      have hHead := congrArg (fun V : List Nat => V.headD 0) hCell46Second
      change (n+1)%10+(1+exitCarry (n::N2).reverse 1)=j at hHead
      omega
    have hAfter46 : paddedScan N2 ((n+1)/10) 1 ((n+d)%10) 4=Z2 :=
      congrArg (fun V : List Nat => V.tail) hCell46Second
    have hSCanonical : (Q 43).drop 4=S :=
      congrArg (fun V : List Nat => V.drop 4) h43
    have hPCanonical : (Q 45).drop 4=P :=
      congrArg (fun V : List Nat => V.drop 4) h45
    have hZ2Canonical : (Q 47).drop 3=Z2 :=
      congrArg (fun V : List Nat => V.drop 3) h47
    have hg10 : g=10 := hGSource.symm.trans hTen
    have ha0 : a=0 :=
      (congrArg (fun V : List Nat => exitCarry V.reverse 0)
        hSCanonical).symm.trans hZero
    have hb1 : b=1 :=
      (congrArg (fun V : List Nat => exitCarry V.reverse 1)
        hPCanonical).symm.trans hOne
    have hZ2One : exitCarry Z2.reverse 1=1 :=
      (congrArg (fun V : List Nat => exitCarry V.reverse 1)
        hZ2Canonical).symm.trans hTargetOne
    have hm0 : m=0 := by
      simpa only [hg10,ha0,Nat.reduceAdd,Nat.reduceMod] using hM
    have hw10 : w=10 := by
      simpa only [hm0,Nat.reduceAdd,Nat.reduceMod] using hW
    have hn1 : n=1 := by
      simpa only [hw10,hb1,Nat.reduceAdd,Nat.reduceMod] using hN
    have hMImage : M2=aligned S 1 0 := by
      simpa only [hg10,Nat.reduceDiv] using hMImageTail
    have hNImage : N2=aligned P 1 1 := by
      simpa only [hw10,Nat.reduceDiv] using hNImageTail
    have hImage44 : bounded (aligned S 1 0) :=
      Eq.mp (congrArg bounded hMImage) hM2
    have hImage46 : bounded (aligned P 1 1) :=
      Eq.mp (congrArg bounded hNImage) hN2
    have hu44 : exitCarry M2.reverse 0≤1 :=
      exit_bound M2.reverse 0 (by decide)
        (fun x hx => hM2 x (List.mem_reverse.mp hx))
    have hPad44 : (0+exitCarry M2.reverse 0)%10=
        exitCarry M2.reverse 0 := by omega
    have hNormalized44 : paddedScan M2 0 0
        (exitCarry M2.reverse 0) 8=P++[16] := by
      have hh := hAfter44
      rw [hm0] at hh
      rw [hPad44] at hh
      simpa only [Nat.reduceAdd,Nat.reduceDiv] using hh
    have hPhase44 : paddedScan (aligned S 1 0) 0 0
        (exitCarry (aligned S 1 0).reverse 0) 8=P++[16] := by
      simpa only [hMImage] using hNormalized44
    have hPad46 : (1+d)%10=1+d := by omega
    have hNormalized46 : paddedScan N2 0 1
        (1+exitCarry N2.reverse 1) 4=Z2 := by
      have hh := hAfter46
      rw [hn1] at hh
      rw [hPad46] at hh
      simpa only [Nat.reduceAdd,Nat.reduceDiv] using hh
    have hPhase46 : paddedScan (aligned P 1 1) 0 1
        (1+exitCarry (aligned P 1 1).reverse 1) 4=Z2 := by
      simpa only [hNImage] using hNormalized46
    have hPSource : exitCarry P.reverse 1=1 := hb1
    have hZeroResult := phase44_zero_base_phase46_reverse_zero
      S P Z2 hP hZ2 hImage44 hImage46 hPSource hPhase44 hPhase46
    have hZ2Zero : exitCarry Z2.reverse 1=0 := hZeroResult.2
    omega
  have hCases : SevenEightFourthTenElevenCarryCases Q :=
    (hOld.2.2.late X hThree).2.2.2
  have hReduced : SevenEightFourthTenElevenReducedCarryCases Q := by
    dsimp only [SevenEightFourthTenElevenCarryCases] at hCases
    dsimp only [SevenEightFourthTenElevenReducedCarryCases]
    rcases hCases with ⟨hTen,hTenCases⟩ | ⟨hEleven,hAOne,hElevenCases⟩
    · rcases hTenCases with hZero | hOne
      · exact False.elim
          (hNoZero hTen hZero.1 hZero.2.1 hZero.2.2.1)
      · exact Or.inl ⟨hTen,hOne⟩
    · exact Or.inr ⟨hEleven,hAOne,hElevenCases⟩
  have hTenOne : ((Q 43).drop 3).headD 0=10 →
      exitCarry ((Q 43).drop 4).reverse 0=1 := by
    intro hTen
    rcases hReduced with hTenCase | hElevenCase
    · exact hTenCase.2.1
    · have hEleven : ((Q 43).drop 3).headD 0=11 := hElevenCase.1
      omega
  have hSourceOne : exitCarry ((Q 43).drop 4).reverse 0=1 := by
    rcases hReduced with hTenCase | hElevenCase
    · exact hTenCase.2.1
    · exact hElevenCase.2.1
  exact ⟨hSourceOne,hTenOne,hReduced⟩

#print axioms closing_b581_row107_u9_seven_fourth_ten_nonzero_physical
end B581Row107U9SevenFourthTenNonzeroPhysical
end UniformCapLeftTailDynamics
