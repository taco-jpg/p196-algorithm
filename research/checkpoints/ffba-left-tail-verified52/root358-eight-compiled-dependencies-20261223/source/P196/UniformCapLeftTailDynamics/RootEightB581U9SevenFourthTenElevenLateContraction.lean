import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightOpeningSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOnePrefixInverse
import P196.UniformCapLeftTailDynamics.RootEightB581U9SevenFourthTenElevenCarryScalar

/-! Correlated actual-word cases for fourth10/11.
The accepted earlier/opening records and complete map chain remain.
All suffix carries are canonical actual exits. The target11/12 alternative
is explicit; no old target classification or scalar body is rederived.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenSevenEarlier
open PhaseFortyThreeSevenEightOpeningSources
open B581U9SevenFourthTenElevenCarryScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581U9SevenFourthTenElevenLateContraction

abbrev SevenEightFourthTenElevenCarryCases (Q : Nat → List Nat) : Prop :=
  let g := ((Q 43).drop 3).headD 0
  let a := exitCarry ((Q 43).drop 4).reverse 0
  let b := exitCarry ((Q 45).drop 4).reverse 1
  let r := exitCarry ((Q 47).drop 3).reverse 1
  let t := exitCarry ((Q 48).drop 3).reverse 0
  let z := (Q 49).tail.tail.headD 0
  (g=10 ∧
    ((a=0 ∧ b=1 ∧ r=1 ∧ z=11) ∨
     (a=1 ∧ b=0 ∧ r=0 ∧ t=0 ∧ z=12))) ∨
  (g=11 ∧ a=1 ∧
    ((b=0 ∧ r=0 ∧ z=11) ∨
     (b=0 ∧ r=1 ∧ z=12) ∨
     (b=1 ∧ r=0 ∧ t=0 ∧ z=12)))

theorem seven_eight_fourth_ten_eleven_late_cases
    (Q : Nat → List Nat)
    (hEarlier : SevenSevenEarlierTrace Q)
    (hOpening : SevenEightOpeningFacts Q)
    (hThird : (Q 43).tail.tail.headD 0=9)
    (hFourth : ((Q 43).drop 3).headD 0=10 ∨
      ((Q 43).drop 3).headD 0=11)
    (hTarget : (Q 49).tail.tail.headD 0=11 ∨
      (Q 49).tail.tail.headD 0=12) :
    SevenSevenEarlierTrace Q ∧ SevenEightOpeningFacts Q ∧
      SevenEightFourthTenElevenCarryCases Q := by
  refine ⟨hEarlier,hOpening,?_⟩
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
  have hTargetZ : z=11 ∨ z=12 := by
    rcases hTarget with hEleven | hTwelve
    · exact Or.inl (hThird49.symm.trans hEleven)
    · exact Or.inr (hThird49.symm.trans hTwelve)
  have hCases := fourth_ten_eleven_positive_tail_cases
    g a b d r t m w n j k z ha hb hd hr ht hG hGCarry hM hW hB hN
      hJ hJCarry hK hZ hTargetZ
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
  simpa only [SevenEightFourthTenElevenCarryCases,hGSource,hACanonical,
    hBCanonical,hRCanonical,hTCanonical,hThird49] using hCases

#print axioms seven_eight_fourth_ten_eleven_late_cases
end B581U9SevenFourthTenElevenLateContraction
end UniformCapLeftTailDynamics
