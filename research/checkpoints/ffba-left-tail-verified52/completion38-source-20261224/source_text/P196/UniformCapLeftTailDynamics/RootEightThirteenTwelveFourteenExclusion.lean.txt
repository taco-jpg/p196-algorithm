import P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveFourteenPhaseTwelveFourth
import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenLargeFourth

/-! Exclude the phase7 fourth coefficient14 on the original head12 witness.
The full phase12 and phase14 maps and both actual reverse-tail carries
refer to the same Q and B. No replacement word or free carry is selected. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTenNineElevenSource PhaseTwelvePrefix PhaseFourteenPrefix
open PhaseEightSixteenPrefix PhaseNineTwoCellSource PhaseSevenTwelveOneSource
open PhaseFourteenHeadTwoThird PhaseFifteenTwelveOneSecond
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace ThirteenTwelveFourteenExclusion

private theorem same_head_two_four_eight_large_fourth_impossible
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (V B : List Nat) (htrace : PhaseTenTwelveOneTwoFourTrace Q V B)
    (hthird8 : (Q 13).tail.tail.headD 0=8)
    (hfourth7 : 7≤(Q 13).tail.tail.tail.headD 0)
    (hsecond15 : B.tail.headD 0=15) : False := by
  rcases htrace with
    ⟨hrow13,hrow14,hB12,htrace15,hlater,hearly,hthird,hhead2,hsecond4,hrest⟩
  have hVreverse : exitCarry (Q 13).tail.tail.tail.reverse 0=0 := by
    change HeadTwoThirdState ((Q 13).tail.headD 0)
      ((Q 13).tail.tail.headD 0)
      (exitCarry (Q 13).tail.tail.tail.reverse 0)
      ((Q 14).tail.tail.headD 0)
      (exitCarry (Q 14).tail.tail.reverse 0) (B.tail.headD 0) at hthird
    rcases hthird with ⟨_,hbase⟩|⟨h8,_⟩
    · simp only [ThirdBaseState] at hbase
      omega
    · omega
  have hBzero : exitCarry B.tail.tail.reverse 1=0 := by
    have hs := hlater.2.2.2.1
    simp only [TwelveOneSourceSecondState,List.mem_cons,List.not_mem_nil,
      or_false,Prod.mk.injEq] at hs
    omega
  rcases htrace15 with ⟨hends,h16,_⟩
  rcases hends with ⟨_,_,_,hmap14,_,_⟩
  rcases h16 with ⟨hB,_,hrow15,_⟩
  have hmap : phase14Prefix (Q 14)=(11::B)++[16] := by
    simpa only [hrow14,hrow15] using hmap14
  have h14 := h 14 (by decide)
  change Accept (leftFrame (tableFrame 14) 0 8 16)
    (Q 14++[8,8]) (Q 15++[16,16]) at h14
  have hU : bounded (Q 14) := by
    intro x hx
    exact h14.1 x (List.mem_append_left _ hx)
  have hUform :
      Q 14=N152CarrySeparation.NeutralRunInverse.aligned (Q 13) 0 0 := by
    simpa only [hrow13] using hrow14
  have hprefix : ∃ f H, Q 13=2::4::8::f::H ∧ 7≤f := by
    cases hword : Q 13 with
    | nil =>
      have hbad : (0:Nat)=2 := by
        simpa only [hword,List.headD_nil] using hhead2
      omega
    | cons a P =>
      have ha : a=2 := by
        simpa only [hword,List.headD_cons] using hhead2
      subst a
      cases P with
      | nil =>
        have hbad : (0:Nat)=4 := by
          simpa only [hword,List.tail_cons,List.headD_nil] using hsecond4
        omega
      | cons b L =>
        have hb : b=4 := by
          simpa only [hword,List.tail_cons,List.headD_cons] using hsecond4
        subst b
        cases L with
        | nil =>
          have hbad : (0:Nat)=8 := by
            simpa only [hword,List.tail_cons,List.headD_nil] using hthird8
          omega
        | cons c M =>
          have hc : c=8 := by
            simpa only [hword,List.tail_cons,List.headD_cons] using hthird8
          subst c
          cases M with
          | nil =>
            have hbad : 7≤(0:Nat) := by
              simpa only [hword,List.tail_cons,List.headD_nil] using hfourth7
            omega
          | cons f H =>
            have hf : 7≤f := by
              simpa only [hword,List.tail_cons,List.headD_cons] using hfourth7
            exact ⟨f,H,hword,hf⟩
  rcases hprefix with ⟨f,H,hVword,hf⟩
  have hr : exitCarry (f::H).reverse 0=0 := by
    simpa only [hVword,List.tail_cons] using hVreverse
  have hlarge :=
    PhaseFourteenLargeFourth.aligned_two_four_eight_large_fourth
      (Q 13) (Q 14) B f H hU hB hVword hf hr hUform hmap
  exact (by decide : (0:Nat)≠1) (hBzero.symm.trans hlarge.2)

end ThirteenTwelveFourteenExclusion

/-- Retain every prior witness and complete word while excluding its F14 arm. -/
theorem returning_phase10_twelve_one_fourteen_exclusion
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14])
    (V B : List Nat) (htrace : PhaseTenTwelveOneTwoFourTrace Q V B) :
    PhaseTenTwelveOneTwoFourTrace Q V B ∧
      bounded (Q 8) ∧ bounded (Q 9) ∧
      phase8Prefix (Q 8) 8=Q 9++[16] ∧
      Q 10=N152CarrySeparation.NeutralRunInverse.aligned (Q 9) 1 1 ∧
      exitCarry (Q 9) 1=1 ∧ exitCarry (Q 9).reverse 1=1 ∧
      ∃ r s A T D, bounded A ∧ A≠[] ∧ R=r::s::A ∧
        bounded T ∧ T≠[] ∧ exitCarry T 1=1 ∧
        exitCarry T.reverse 1=1 ∧ T=residualImage A s z ∧
        Q 11=(9::11::T)++[10] ∧
        Q 12=(0::4::N152CarrySeparation.NeutralRunInverse.aligned T 1 1)++[2] ∧
        HeadTwoFourThirdState ((Q 13).tail.tail.headD 0)
          (exitCarry (Q 13).tail.tail.tail.reverse 0)
          ((Q 14).tail.tail.headD 0)
          (exitCarry (Q 14).tail.tail.reverse 0) (B.tail.headD 0) ∧
        bounded D ∧ D≠[] ∧ D=(Q 9).tail.tail ∧
        PhaseNineThreeSourceFronts (Q 9) (A++[z,14]) D r s ∧
        ∃ p b a x E k U u v F l,
          Q 9=p::b::D ∧ bounded E ∧ E≠[] ∧ Q 8=a::x::E ∧
          k=(x+(a+1)/10)/10 ∧
          PhaseEightTwelveOneFront p b a x k (exitCarry (x::E).reverse 0) ∧
          phase8Residual E k x=D++[16] ∧
          (x=9 → exitCarry E.reverse 0=1) ∧
          bounded U ∧ U≠[] ∧ Q 7=8::U ∧
          exitCarry U.reverse 0=1 ∧ exitCarry U 0=0 ∧
          Q 8=N152CarrySeparation.NeutralRunInverse.aligned U 0 0++[8] ∧
          exitCarry (Q 8) 1=0 ∧
          bounded F ∧ F≠[] ∧ U=u::v::F ∧ l=(v+1)/10 ∧
          FirstAlignedCell a u (exitCarry (v::F).reverse 0) ∧
          SecondAlignedCell x (exitCarry (v::F).reverse 0) v
            (exitCarry F.reverse 0) l ∧
          exitCarry F l=0 ∧
          E=N152CarrySeparation.NeutralRunInverse.aligned F l 0++[8] ∧
          l=1 ∧
          PhaseSevenTwelveOneJoint.SixFronts p b a x k
            (exitCarry (x::E).reverse 0) u v
            (exitCarry (v::F).reverse 0) (exitCarry F.reverse 0) l ∧
          PhaseSevenNextFronts.FourB12Fronts p b a x k
            (exitCarry (x::E).reverse 0) u v
            (exitCarry (v::F).reverse 0) (exitCarry F.reverse 0) l ∧
          PhaseTenTwelveOneThirteenTwelveHeads.NineHeadSet (D.headD 0) ∧
          ThirteenTwelveFourthHeads.SevenFourthSet (F.headD 0) ∧
          ThirteenTwelveFourthHeads.SevenLinkedFronts (F.headD 0)
            (exitCarry F.tail.reverse 0) (E.headD 0)
            (exitCarry E.tail.reverse 0) (D.headD 0) ∧
          ThirteenTwelveLateReverseFronts.LateReverseFronts
            (D.headD 0) (exitCarry D.tail.reverse 1) ∧
          ThirteenTwelveLateHeadCorrelations.NineLateRows
            (D.headD 0) (exitCarry D.tail.reverse 1) (A.headD 0)
            (T.headD 0) (exitCarry T.tail.reverse 1)
            ((N152CarrySeparation.NeutralRunInverse.aligned T 1 1).headD 0)
            ((Q 13).tail.tail.headD 0) ∧
          ThirteenTwelveLateHeadCorrelations.LateBSecond (D.headD 0) (B.tail.headD 0) ∧
          (F.headD 0=14 →
            D.headD 0=15 ∧ D.tail≠[] ∧ 10≤D.tail.headD 0 ∧
            exitCarry D.tail.reverse 1=1 ∧ A.headD 0=12 ∧ T.headD 0=11 ∧
            ThirteenTwelveFourteenLateReverse.TwoFourteenRows
              (exitCarry T.tail.reverse 1)
              ((N152CarrySeparation.NeutralRunInverse.aligned T 1 1).headD 0)
              ((Q 13).tail.tail.headD 0) (B.tail.headD 0)) ∧
          (F.headD 0=14 → D.tail.headD 0=18 ∧
            (A.tail.headD 0=17 ∨ A.tail.headD 0=18) ∧
            exitCarry T.tail.reverse 1=1 ∧
            (T.tail.headD 0=11 ∨ T.tail.headD 0=12) ∧
            (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).headD 0=4 ∧
            (Q 13).tail.tail.headD 0=8 ∧ B.tail.headD 0=15) ∧
          (F.headD 0=14 → 7≤(Q 13).tail.tail.tail.headD 0) ∧
          F.headD 0≠14 := by
  obtain ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,
    hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,
    p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,
    hU,hUne,h7word,hUr,hUf,h8fromU,h8f,
    hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour,hset,hFset,hlinked,
    hlate,hcorrelation,hBsecond,hfourteen,hnew,hfourth⟩ :=
    returning_phase10_twelve_one_fourteen_phase12_fourth
      Q h R z hz hrow10 V B htrace
  have hnot : F.headD 0≠14 := by
    intro hF14
    have hs := hnew hF14
    exact ThirteenTwelveFourteenExclusion.same_head_two_four_eight_large_fourth_impossible
      Q h V B hold hs.2.2.2.2.2.1 (hfourth hF14) hs.2.2.2.2.2.2
  exact ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,
    hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,
    p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,
    hU,hUne,h7word,hUr,hUf,h8fromU,h8f,
    hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour,hset,hFset,hlinked,
    hlate,hcorrelation,hBsecond,hfourteen,hnew,hfourth,hnot⟩

/-- The actual phase7 fourth position is the same retained F head. -/
theorem returning_phase10_twelve_one_phase7_fourth_ne_fourteen
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14])
    (V B : List Nat) (htrace : PhaseTenTwelveOneTwoFourTrace Q V B) :
    (Q 7).tail.tail.tail.headD 0≠14 := by
  obtain ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,
    hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,
    p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,
    hU,hUne,h7word,hUr,hUf,h8fromU,h8f,
    hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour,hset,hFset,hlinked,
    hlate,hcorrelation,hBsecond,hfourteen,hnew,hfourth,hnot⟩ :=
    returning_phase10_twelve_one_fourteen_exclusion
      Q h R z hz hrow10 V B htrace
  intro hbad
  apply hnot
  simpa only [h7word,hUword,List.tail_cons] using hbad

#print axioms returning_phase10_twelve_one_fourteen_exclusion
#print axioms returning_phase10_twelve_one_phase7_fourth_ne_fourteen
end UniformCapLeftTailDynamics
