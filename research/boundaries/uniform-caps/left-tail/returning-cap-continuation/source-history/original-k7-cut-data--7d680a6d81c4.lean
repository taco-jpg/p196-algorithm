import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenFourthTenNonzeroPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581PhaseFortySixSixFortyEightEightCut

/-! Attach the D-arm phase46/48 refinement to the same original returning orbit.
The entire A02 record, four complete residual maps and all canonical words remain.
The fourth11/source1/phase45-port0/phase47-port1 arm has Q49 third12;
its fourth coefficient is between8 and17. The phase48 image port stays free.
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
open B581Row107U9SevenFourthTenElevenPhysical
open PhaseFourteenThirtySmallOnePrefixInverse PhaseTwentyTwentyFourSixTenSourcePeeling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
open B581Row107U9SevenFourthTenNonzeroPhysical
open PhaseSixteenTwentyPaddedTerminalStates
open B581PhaseFortySixSixFortyEightEightCut
namespace B581Row107U9SevenFourthElevenZeroOnePhysical

structure U9SevenFourthElevenZeroOneCutData (Q : Nat → List Nat) : Prop where
  source_bounded : bounded ((Q 43).drop 4)
  image44_bounded : bounded ((Q 44).drop 4)
  source45_bounded : bounded ((Q 45).drop 4)
  image46_bounded : bounded (aligned ((Q 45).drop 4) 1 1)
  source47_bounded : bounded ((Q 47).drop 3)
  image48_bounded : bounded ((Q 48).drop 3)
  target49_bounded : bounded ((Q 49).drop 3)
  source_nonempty : (Q 43).drop 4≠[]
  source45_nonempty : (Q 45).drop 4≠[]
  source47_nonempty : (Q 47).drop 3≠[]
  target49_nonempty : (Q 49).drop 3≠[]
  preceding_bounded : bounded ((Q 42).drop 4)
  preceding_coefficient : ((Q 42).drop 3).headD 0=8
  preceding_word : Q 42=[1,15,12,8]++(Q 42).drop 4
  preceding_map :
    paddedScan ((Q 42).drop 4) 0 0
      (8+exitCarry ((Q 42).drop 4).reverse 0) 2=(Q 43).drop 4++[4]
  source_state : Terminal16State ((Q 43).drop 4++[4,10]) 8
  source45_state : Terminal16State ((Q 45).drop 4++[16,16]) 3
  word43 : Q 43=[6,7,9,11]++(Q 43).drop 4
  word44 : Q 44=[12,15,9,3]++(Q 44).drop 4
  word45 : Q 45=[8,9,5,13]++(Q 45).drop 4
  word46 : Q 46=([18,11,6]++aligned ((Q 45).drop 4) 1 1)++[14]
  word47 : Q 47=[16,11,8]++(Q 47).drop 3
  word48 : Q 48=[14,3,18]++(Q 48).drop 3
  word49 : Q 49=[7,8,12]++(Q 49).drop 3
  image44 : (Q 44).drop 4=aligned ((Q 43).drop 4) 1 0
  image48 : (Q 48).drop 3=aligned ((Q 47).drop 3) 0 1
  source_reverse : exitCarry ((Q 43).drop 4).reverse 0=1
  source45_reverse : exitCarry ((Q 45).drop 4).reverse 1=0
  source47_reverse : exitCarry ((Q 47).drop 3).reverse 1=1
  image48_reverse_bit : exitCarry ((Q 48).drop 3).reverse 0≤1
  phase44_map :
    paddedScan ((Q 44).drop 4) 0 0
      (3+exitCarry ((Q 44).drop 4).reverse 0) 8=(Q 45).drop 4++[16]
  phase46_map :
    paddedScan (aligned ((Q 45).drop 4) 1 1) 0 1
      (6+exitCarry (aligned ((Q 45).drop 4) 1 1).reverse 1) 4=(Q 47).drop 3
  phase48_map :
    paddedScan ((Q 48).drop 3) 1 0
      (8+exitCarry ((Q 48).drop 3).reverse 0) 2=(Q 49).drop 3++[4]
  source47_state : Terminal16State ((Q 47).drop 3++[13]) 6
  target49_state : Terminal16State ((Q 49).drop 3++[4,10]) 9
  source47_head_lower : 9≤((Q 47).drop 3).headD 0
  source47_head_upper : ((Q 47).drop 3).headD 0≤16
  target49_head_lower : 8≤((Q 49).drop 3).headD 0
  target49_head_upper : ((Q 49).drop 3).headD 0≤17
  source47_excess_port :
    ((Q 47).drop 3).headD 0=16 →
      exitCarry ((Q 47).drop 3).tail.reverse 1=0

structure U9SevenFourthElevenZeroOneOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenFourthTenNonzeroOriginalData Q B
  late : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      ((Q 43).drop 3).headD 0=11 →
      exitCarry ((Q 45).drop 4).reverse 1=0 →
      exitCarry ((Q 47).drop 3).reverse 1=1 →
      U9SevenFourthElevenZeroOneCutData Q

theorem closing_b581_row107_u9_seven_fourth_eleven_zero_one_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenFourthElevenZeroOneOriginalData Q B := by
  have hKeep := closing_b581_row107_u9_seven_fourth_ten_nonzero_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  refine ⟨hKeep.1,hKeep.2.1,
    { earlier := hKeep.2.2
      late := ?_ }⟩
  intro X hThree hGActual hBActual hRActual
  have hEarlier : SevenSevenEarlierTrace Q :=
    (hKeep.2.2.earlier.earlier.earlier.opening X hThree).1
  have hOpening : SevenEightOpeningFacts Q :=
    (hKeep.2.2.earlier.earlier.late X hThree).2.2.2.2.2
  have hThird : (Q 43).tail.tail.headD 0=9 :=
    (hKeep.2.2.earlier.earlier.earlier.late X hThree).1
  have hFourth : ((Q 43).drop 3).headD 0=10 ∨
      ((Q 43).drop 3).headD 0=11 := Or.inr hGActual
  have hReduced := (hKeep.2.2.late X hThree).2.2
  have hArm :
      exitCarry ((Q 43).drop 4).reverse 0=1 ∧
      (Q 49).tail.tail.headD 0=12 := by
    dsimp only [SevenEightFourthTenElevenReducedCarryCases] at hReduced
    rcases hReduced with hTen | hEleven
    · have he := hTen.1
      omega
    · obtain ⟨_,ha,hCases⟩ := hEleven
      refine ⟨ha,?_⟩
      rcases hCases with hC | hD | hE
      · have he := hC.2.1
        omega
      · exact hD.2.2
      · have he := hE.2.1
        omega
  obtain ⟨hAActual,hTarget12⟩ := hArm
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
  have hM2Canonical : (Q 44).drop 4=M2 :=
    congrArg (fun V : List Nat => V.drop 4) h44
  have hH2Canonical : (Q 49).drop 3=H2 :=
    congrArg (fun V : List Nat => V.drop 3) h49
  have hg11 : g=11 := hGSource.symm.trans hGActual
  have ha1 : a=1 := hACanonical.symm.trans hAActual
  have hb0 : b=0 := hBCanonical.symm.trans hBActual
  have hr1 : r=1 := hRCanonical.symm.trans hRActual
  have hz12 : z=12 := hThird49.symm.trans hTarget12
  have hm3 : m=3 := by
    simpa only [hg11,ha1,Nat.reduceAdd,Nat.reduceMod] using hM
  have hw13 : w=13 := by
    simpa only [hm3,Nat.reduceAdd,Nat.reduceMod] using hW
  have hn6 : n=6 := by
    simpa only [hw13,hb0,Nat.reduceAdd,Nat.reduceMod] using hN
  have hd6Zero : (6+d)/10=0 := by omega
  have hj8 : j=8 := by
    simpa only [hn6,hd6Zero,Nat.reduceAdd,Nat.reduceMod] using hJ
  have hk18 : k=18 := by
    simpa only [hj8,hr1,Nat.reduceAdd,Nat.reduceMod] using hK
  have hMImage : M2=aligned S 1 0 := by
    simpa only [hg11,Nat.reduceDiv] using hMImageTail
  have hNImage : N2=aligned P 1 1 := by
    simpa only [hw13,Nat.reduceDiv] using hNImageTail
  have hYImage : Y2=aligned Z2 0 1 := by
    simpa only [hj8,Nat.reduceAdd,Nat.reduceDiv] using hYImageTail
  have hSOne : exitCarry S.reverse 0=1 := by
    simpa only [a] using ha1
  have hPZero : exitCarry P.reverse 1=0 := by
    simpa only [b] using hb0
  have hZ2One : exitCarry Z2.reverse 1=1 := by
    simpa only [r] using hr1
  have hM2PortBound : exitCarry M2.reverse 0≤1 := exit_bound M2.reverse 0
    (by decide) (fun x hx => hM2 x (List.mem_reverse.mp hx))
  have hPad44 : (3+exitCarry M2.reverse 0)%10=
      3+exitCarry M2.reverse 0 := by omega
  have hPhase44 : paddedScan M2 0 0
      (3+exitCarry M2.reverse 0) 8=P++[16] := by
    have hh := hAfter44
    rw [hm3] at hh
    rw [hPad44] at hh
    simpa only [Nat.reduceAdd,Nat.reduceDiv] using hh
  have hPad46 : (6+d)%10=6+d := by omega
  have hPhase46 : paddedScan N2 0 1
      (6+exitCarry N2.reverse 1) 4=Z2 := by
    have hh := hAfter46
    rw [hn6] at hh
    rw [hPad46] at hh
    simpa only [Nat.reduceAdd,Nat.reduceDiv] using hh
  have hPad48 : (18+t)%10=8+t := by omega
  have hPhase48 : paddedScan Y2 1 0
      (8+exitCarry Y2.reverse 0) 2=H2++[4] := by
    have hh := hAfter48
    rw [hk18] at hh
    rw [hPad48] at hh
    simpa only [t,Nat.reduceDiv] using hh
  have hRaw := phase46_six_phase48_eight_positive_cut P Z2 H2
    hZ2 hH2
    (by simpa only [hNImage] using hN2)
    (by simpa only [hYImage] using hY2)
    hZ2One
    (by simpa only [hNImage] using hPhase46)
    (by simpa only [hYImage] using hPhase48)
  obtain ⟨hZ2State,hH2State,hZ2Ne,hH2Ne,hZ2Lower,hZ2Upper,
    hH2Lower,hH2Upper,hZ2Excess⟩ := hRaw
  have hFourthCut := hKeep.2.2.earlier.fourth.late X hThree
  dsimp only [U9SevenFourthCellCutData] at hFourthCut
  obtain ⟨h42Sigma,h42C,h42E,h42U,h42Zbit,h42Nu,
    h42Y,h42A,h42Z,h42Ztail,h42Yne,h42Zne,h42Yform,h42Zform,
    h42Word,h43FourWord,h42R,h42B,h42BLo,h42BHi,h42NuDef,
    h43GDef,h43ZPort,h43GCarry,h42Map,h42Cut,h42SigmaOne,
    h42NuZero,h42B8,h42Outer,h42Rest,h42Cases⟩ := hFourthCut
  have hb42 : ((Q 42).drop 3).headD 0=8 := by omega
  have hS42 : ((Q 43).drop 3).tail=S :=
    congrArg (fun V : List Nat => (V.drop 3).tail) h43
  have hMap42 : paddedScan ((Q 42).drop 4) 0 0
      (8+exitCarry ((Q 42).drop 4).reverse 0) 2=S++[4] := by
    simpa only [hb42,hS42] using h42Rest
  have hEmbeddedState := padded_terminal16_state
    ((Q 42).drop 4) (S++[4]) 0 0
    (8+exitCarry ((Q 42).drop 4).reverse 0) 2 8
    h42A (by decide) (by decide) (by decide) (by omega) hMap42.symm
  have hSState : Terminal16State (S++[4,10]) 8 := by
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append]
      using hEmbeddedState
  have hEmbeddedP := padded_terminal16_state M2 (P++[16]) 0 0
    (3+exitCarry M2.reverse 0) 8 3
    hM2 (by decide) (by decide) (by decide) (by omega) hPhase44.symm
  have hPState : Terminal16State (P++[16,16]) 3 := by
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append]
      using hEmbeddedP
  have hSNe : S≠[] := by
    intro hn
    have hBad : (0 : Nat)=1 := by
      simpa only [hn,List.reverse_nil,exitCarry] using hSOne
    omega
  have hPNe : P≠[] := by
    intro hn
    have hl := congrArg List.length hPhase44
    rw [padded_scan_length,hMImage,
      PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at hl
    simp only [hn,List.length_append,List.length_cons,List.length_nil] at hl
    have hs : S.length=0 := by omega
    exact hSNe (List.length_eq_zero.mp hs)
  refine
    { source_bounded := ?_
      image44_bounded := ?_
      source45_bounded := ?_
      image46_bounded := ?_
      source47_bounded := ?_
      image48_bounded := ?_
      target49_bounded := ?_
      source_nonempty := ?_
      source45_nonempty := ?_
      source47_nonempty := ?_
      target49_nonempty := ?_
      preceding_bounded := h42A
      preceding_coefficient := hb42
      preceding_word := ?_
      preceding_map := ?_
      source_state := ?_
      source45_state := ?_
      word43 := ?_
      word44 := ?_
      word45 := ?_
      word46 := ?_
      word47 := ?_
      word48 := ?_
      word49 := ?_
      image44 := ?_
      image48 := ?_
      source_reverse := ?_
      source45_reverse := ?_
      source47_reverse := ?_
      image48_reverse_bit := ?_
      phase44_map := ?_
      phase46_map := ?_
      phase48_map := ?_
      source47_state := ?_
      target49_state := ?_
      source47_head_lower := ?_
      source47_head_upper := ?_
      target49_head_lower := ?_
      target49_head_upper := ?_
      source47_excess_port := ?_ }
  · simpa only [hSCanonical] using hS
  · simpa only [hM2Canonical] using hM2
  · simpa only [hPCanonical] using hP
  · simpa only [hPCanonical,hNImage] using hN2
  · simpa only [hZ2Canonical] using hZ2
  · simpa only [hY2Canonical] using hY2
  · simpa only [hH2Canonical] using hH2
  · simpa only [hSCanonical] using hSNe
  · simpa only [hPCanonical] using hPNe
  · simpa only [hZ2Canonical] using hZ2Ne
  · simpa only [hH2Canonical] using hH2Ne
  · simpa only [hb42] using h42Word
  · simpa only [hSCanonical] using hMap42
  · simpa only [hSCanonical] using hSState
  · simpa only [hPCanonical] using hPState
  · simpa only [hg11,hSCanonical,List.cons_append,List.nil_append] using h43
  · simpa only [hm3,hM2Canonical,List.cons_append,List.nil_append] using h44
  · simpa only [hw13,hPCanonical,List.cons_append,List.nil_append] using h45
  · simpa only [hn6,hPCanonical,hNImage,List.cons_append,List.nil_append] using h46
  · simpa only [hj8,hZ2Canonical,List.cons_append,List.nil_append] using h47
  · simpa only [hk18,hY2Canonical,List.cons_append,List.nil_append] using h48
  · simpa only [hz12,hH2Canonical,List.cons_append,List.nil_append] using h49
  · simpa only [hM2Canonical,hSCanonical] using hMImage
  · simpa only [hY2Canonical,hZ2Canonical] using hYImage
  · simpa only [hSCanonical] using hSOne
  · simpa only [hPCanonical] using hPZero
  · simpa only [hZ2Canonical] using hZ2One
  · simpa only [hY2Canonical,t] using ht
  · simpa only [hM2Canonical,hPCanonical] using hPhase44
  · simpa only [hPCanonical,hZ2Canonical,hNImage] using hPhase46
  · simpa only [hY2Canonical,hH2Canonical] using hPhase48
  · simpa only [hZ2Canonical] using hZ2State
  · simpa only [hH2Canonical] using hH2State
  · simpa only [hZ2Canonical] using hZ2Lower
  · simpa only [hZ2Canonical] using hZ2Upper
  · simpa only [hH2Canonical] using hH2Lower
  · simpa only [hH2Canonical] using hH2Upper
  · simpa only [hZ2Canonical] using hZ2Excess

#print axioms closing_b581_row107_u9_seven_fourth_eleven_zero_one_physical
end B581Row107U9SevenFourthElevenZeroOnePhysical
end UniformCapLeftTailDynamics
