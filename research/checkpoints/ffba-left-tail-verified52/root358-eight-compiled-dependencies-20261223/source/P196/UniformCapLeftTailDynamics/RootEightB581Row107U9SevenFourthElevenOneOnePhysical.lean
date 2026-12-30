import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenFourthTenElevenPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581PhaseFortyEightNineEighteenCut
import P196.UniformCapLeftTailDynamics.RootEightB581U9SevenTwelveEighteenFollowing
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixTenSourcePeeling

/-! Conditional original E-arm head and following refinement on the SAME D7 orbit.
The entire prior original record and caller block remain unchanged.
The g11/a1/b1/r0/t0 conditions remain under the existing D7 implication.
Reviewed complete extraction spans are reused; no scalar classification
or later Leading result is re-proved. SOURCE_ONLY_NATIVE_PENDING. -/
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
open B581Row107U9SevenFourthTenElevenPhysical
open B581PhaseFortyEightNineEighteenCut
open B581U9SevenTwelveEighteenFollowing
open PhaseFourteenThirtySmallOnePrefixInverse PhaseTwentyTwentyFourSixTenSourcePeeling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenFourthElevenOneOnePhysical

structure U9SevenFourthElevenOneOneOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenFourthTenElevenOriginalData Q B
  late : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      ((Q 43).drop 3).headD 0=11 →
      exitCarry ((Q 43).drop 4).reverse 0=1 →
      exitCarry ((Q 45).drop 4).reverse 1=1 →
      exitCarry ((Q 47).drop 3).reverse 1=0 →
      exitCarry ((Q 48).drop 3).reverse 0=0 →
      ((Q 49).tail.tail.headD 0=12 ∧
        ((Q 47).drop 3).headD 0=9 ∧
        exitCarry ((Q 47).drop 3).tail.reverse 1=0 ∧
        ((Q 48).drop 3).headD 0=9 ∧
        exitCarry ((Q 48).drop 3).tail.reverse 0=0 ∧
        ((Q 49).drop 3).headD 0=18 ∧
        exitCarry ((Q 49).drop 3).reverse 0=1) ∧
      (SevenEightLeadingTrace Q ∧
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 ∧
        (Q 50).tail.tail.headD 0=5 ∧
        (Q 51).tail.tail.headD 0=13 ∧
        ((Q 51).tail.tail.tail.headD 0=13 ∨
          (Q 51).tail.tail.tail.headD 0=14) ∧
        exitCarry (Q 51).tail.tail.tail.reverse 1=1 ∧
        (Q 53).tail.tail.headD 0=18)

theorem closing_b581_row107_u9_seven_fourth_eleven_one_one_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenFourthElevenOneOneOriginalData Q B := by
  have hKeep := closing_b581_row107_u9_seven_fourth_ten_eleven_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  refine ⟨hKeep.1,hKeep.2.1,
    { earlier := hKeep.2.2
      late := ?_ }⟩
  intro X hThree hGActual hAActual hBActual hRActual hTActual
  have hEarlier : SevenSevenEarlierTrace Q :=
    (hKeep.2.2.earlier.earlier.opening X hThree).1
  have hOpening : SevenEightOpeningFacts Q :=
    (hKeep.2.2.earlier.late X hThree).2.2.2.2.2
  have hThird : (Q 43).tail.tail.headD 0=9 :=
    (hKeep.2.2.earlier.earlier.late X hThree).1
  have hFrontier := hKeep.2.2.late X hThree
  have hFourth : ((Q 43).drop 3).headD 0=10 ∨
      ((Q 43).drop 3).headD 0=11 := hFrontier.2.1
  have hTarget12 : (Q 49).tail.tail.headD 0=12 := by
    have hCases := hFrontier.2.2.2
    dsimp only [SevenEightFourthTenElevenCarryCases] at hCases
    rcases hCases with hTen | hEleven
    · exact False.elim (by
        have h10 := hTen.1
        omega)
    · rcases hEleven.2.2 with hZero | hOne | hLast
      · exact False.elim (by
          have h0 := hZero.1
          omega)
      · exact hOne.2.2
      · exact hLast.2.2.2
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
  obtain ⟨y0,k,Y2,rfl⟩ := splitTwo Y hYLengthTwo
  have hy0 : y0=3 :=
    (congrArg (fun V : List Nat => V.tail.headD 0) h48).symm.trans hYHeadIn
  subst y0
  obtain ⟨h0,z,H2,rfl⟩ := splitTwo H hHLengthTwo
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
  have hY2 : bounded Y2 := fun x hx => hYb x
    (List.mem_cons_of_mem 3 (List.mem_cons_of_mem k hx))
  have hH2 : bounded H2 := fun x hx => hHb x
    (List.mem_cons_of_mem h0 (List.mem_cons_of_mem z hx))
  let a := exitCarry S.reverse 0
  let b := exitCarry P.reverse 1
  let d := exitCarry N2.reverse 1
  let r := exitCarry Z2.reverse 1
  let t := exitCarry Y2.reverse 0
  have ha : a≤1 := exit_bound S.reverse 0 (by decide)
    (fun x hx => hS x (List.mem_reverse.mp hx))
  have hb : b≤1 := exit_bound P.reverse 1 (by decide)
    (fun x hx => hP x (List.mem_reverse.mp hx))
  have hd : d≤1 := exit_bound N2.reverse 1 (by decide)
    (fun x hx => hN2 x (List.mem_reverse.mp hx))
  have hr : r≤1 := exit_bound Z2.reverse 1 (by decide)
    (fun x hx => hZ2 x (List.mem_reverse.mp hx))
  have ht : t≤1 := exit_bound Y2.reverse 0 (by decide)
    (fun x hx => hY2 x (List.mem_reverse.mp hx))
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
  have hZTailReverse : exitCarry (j::Z2).reverse 1=0 :=
    Eq.mp (congrArg (fun V : List Nat =>
      exitCarry V.tail.tail.reverse 1=0) h47) hZTailReverseIn
  have hJCarry : (j+r)/10=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hZTailReverse
  have hYCells :
      3::k::Y2=3::((j+1)%10+(j+r)%10)::aligned Z2 ((j+1)/10) 1 := by
    simpa only [aligned_cons,hZTailReverse,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod] using hYAligned
  have hK : k=(j+1)%10+(j+r)%10 :=
    congrArg (fun V : List Nat => V.tail.headD 0) hYCells
  have hYImageTail : Y2=aligned Z2 ((j+1)/10) 1 :=
    congrArg (fun V : List Nat => V.tail.tail) hYCells
  have hYReverse : exitCarry (3::k::Y2).reverse 0=0 :=
    Eq.mp (congrArg (fun V : List Nat =>
      exitCarry V.tail.reverse 0=0) h48) hYReverseIn
  have hScan48 : paddedScan (3::k::Y2) 1 0 4 2=(h0::z::H2)++[4] := by
    simpa only [sevenPhase48Residual,paddedScan,hYReverse,
      Nat.reduceAdd,Nat.reduceMod] using hMap48
  have hCell48 := (padded_scan_cons 3 (k::Y2) 1 0 4 2).symm.trans hScan48
  have hHHead : h0=8 :=
    (congrArg (fun V : List Nat => V.headD 0) hCell48).symm
  subst h0
  have hYTailBound : exitCarry (k::Y2).reverse 0≤1 :=
    exit_bound (k::Y2).reverse 0 (by decide)
      (fun x hx => hYb x (List.mem_cons_of_mem 3 (List.mem_reverse.mp hx)))
  have hYTailDef : exitCarry (k::Y2).reverse 0=(k+t)/10 := by
    simp only [List.reverse_cons,exit_append,exitCarry]
  have hYPad :
      (3+exitCarry (k::Y2).reverse 0)%10=
        3+exitCarry (k::Y2).reverse 0 := by omega
  have hRest48 : paddedScan (k::Y2) 0 0
      (3+exitCarry (k::Y2).reverse 0) 2=(z::H2)++[4] := by
    simpa only [hYPad,Nat.reduceAdd,Nat.reduceDiv]
      using congrArg (fun V : List Nat => V.tail) hCell48
  have hCell48Second :=
    (padded_scan_cons k Y2 0 0 (3+exitCarry (k::Y2).reverse 0) 2).symm.trans hRest48
  have hZ : z=k%10+3+(k+t)/10 := by
    have hHead := congrArg (fun V : List Nat => V.headD 0) hCell48Second
    change k%10+(3+exitCarry (k::Y2).reverse 0)=z at hHead
    omega
  have hAfter48 : paddedScan Y2 (k/10) 0 ((k+t)%10) 2=H2++[4] :=
    congrArg (fun V : List Nat => V.tail) hCell48Second
  have hThird49 : (Q 49).tail.tail.headD 0=z :=
    congrArg (fun V : List Nat => V.tail.tail.headD 0) h49
  have hSCanonical : (Q 43).drop 4=S :=
    congrArg (fun V : List Nat => V.drop 4) h43
  have hPCanonical : (Q 45).drop 4=P :=
    congrArg (fun V : List Nat => V.drop 4) h45
  have hZ2Canonical : (Q 47).drop 3=Z2 :=
    congrArg (fun V : List Nat => V.drop 3) h47
  have hY2Canonical : (Q 48).drop 3=Y2 :=
    congrArg (fun V : List Nat => V.drop 3) h48
  have hACanonical : exitCarry ((Q 43).drop 4).reverse 0=a :=
    congrArg (fun V : List Nat => exitCarry V.reverse 0) hSCanonical
  have hBCanonical : exitCarry ((Q 45).drop 4).reverse 1=b :=
    congrArg (fun V : List Nat => exitCarry V.reverse 1) hPCanonical
  have hRCanonical : exitCarry ((Q 47).drop 3).reverse 1=r :=
    congrArg (fun V : List Nat => exitCarry V.reverse 1) hZ2Canonical
  have hTCanonical : exitCarry ((Q 48).drop 3).reverse 0=t :=
    congrArg (fun V : List Nat => exitCarry V.reverse 0) hY2Canonical
  have hg11 : g=11 := hGSource.symm.trans hGActual
  have ha1 : a=1 := hACanonical.symm.trans hAActual
  have hb1 : b=1 := hBCanonical.symm.trans hBActual
  have hr0 : r=0 := hRCanonical.symm.trans hRActual
  have ht0 : t=0 := hTCanonical.symm.trans hTActual
  have hm3 : m=3 := by
    simpa only [hg11,ha1,Nat.reduceAdd,Nat.reduceMod] using hM
  have hw13 : w=13 := by
    simpa only [hm3,Nat.reduceAdd,Nat.reduceMod] using hW
  have hn7 : n=7 := by
    simpa only [hw13,hb1,Nat.reduceAdd,Nat.reduceMod] using hN
  have hd7Zero : (7+d)/10=0 := by omega
  have hj9 : j=9 := by
    simpa only [hn7,hd7Zero,Nat.reduceAdd,Nat.reduceMod] using hJ
  have hk9 : k=9 := by
    simpa only [hj9,hr0,Nat.reduceAdd,Nat.reduceMod] using hK
  have hNForwardZero : (n+1)/10=0 := by omega
  have hNextNPad : (n+d)%10=7+d := by omega
  have hTail46 : paddedScan N2 0 1 (7+d) 4=Z2 := by
    simpa only [hNForwardZero,hNextNPad] using hAfter46
  have hLowerHead : 7≤Z2.headD 0 := by
    have hLower := (scan4_head_bounds N2 0 1 (7+d) (by decide)).1
    rw [hTail46] at hLower
    omega
  have hZ2Ne : Z2≠[] := by
    intro hn
    have hBad : (7 : Nat)≤0 := by
      simpa only [hn,List.headD_nil] using hLowerHead
    omega
  have hActualImage : Y2=aligned Z2 1 1 := by
    simpa only [hj9,Nat.reduceAdd,Nat.reduceDiv] using hYImageTail
  have hActualSourcePort : exitCarry Z2.reverse 1=0 := by
    simpa only [r] using hr0
  have hActualImagePort : exitCarry Y2.reverse 0=0 := by
    simpa only [t] using ht0
  have hTail48 : paddedScan Y2 0 0 9 2=H2++[4] := by
    simpa only [hk9,ht0,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using hAfter48
  have hHeads := phase48_zero_ports_nine_eighteen Z2 Y2 H2
    hZ2 hH2 hZ2Ne hActualImage hActualSourcePort hActualImagePort
    hLowerHead hTail48
  have hH2Canonical : (Q 49).drop 3=H2 :=
    congrArg (fun V : List Nat => V.drop 3) h49
  have hActualHeads :
      ((Q 47).drop 3).headD 0=9 ∧
        exitCarry ((Q 47).drop 3).tail.reverse 1=0 ∧
        ((Q 48).drop 3).headD 0=9 ∧
        exitCarry ((Q 48).drop 3).tail.reverse 0=0 ∧
        ((Q 49).drop 3).headD 0=18 ∧
        exitCarry ((Q 49).drop 3).reverse 0=1 := by
    simpa only [hZ2Canonical,hY2Canonical,hH2Canonical] using hHeads
  have hRem := hKeep.2.2.remaining X hThree
  have hLeading : SevenEightLeadingTrace Q := hRem.1.1.1.2.1
  have hEighteen : (Q 49).tail.tail.tail.headD 0=18 := by
    simpa only [h49,List.tail_cons] using hHeads.2.2.2.2.1
  have hFollowing := seven_eight_twelve_eighteen_following
    Q hLeading hTarget12 hEighteen
  exact ⟨⟨hTarget12,hActualHeads⟩,hFollowing⟩

#print axioms closing_b581_row107_u9_seven_fourth_eleven_one_one_physical
end B581Row107U9SevenFourthElevenOneOnePhysical
end UniformCapLeftTailDynamics
