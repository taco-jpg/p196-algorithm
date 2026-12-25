import P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveSixteenTwelveOneHeadSeven
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyNineSecondTwo

/-! SAME head7 trace: a phase27 second cell9 or14 forces the actual
aligned following outlet1 and phase29 second cell3. The neutral9
phase28 residual retains its true low inlet1 and complete terminal10. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTenNineElevenSource PhaseTwelvePrefix PhaseFourteenPrefix
open PhaseSixteenPrefix PhaseEighteenPrefix PhaseTwentyPrefix
open PhaseTwentyFourPrefix PhaseTwentyEightPrefix PhaseTwentySevenNineNineSecond
open PhaseEightSixteenPrefix PhaseNineTwoCellSource PhaseSevenTwelveOneSource
open PhaseFourteenHeadTwoThird PhaseFifteenTwelveOneSecond
open ThirteenTwelveSixteenTwelveOneHeadSix
open ThirteenTwelveSixteenTwelveOneHeadSeven
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace ThirteenTwelveSixteenTwelveOneHeadSevenPorts

abbrev Phase27NeutralOutputWords (P W A : List Nat) : Prop :=
  ∃ p Z R V,
    P=5::p::Z ∧ (p=9 ∨ p=14) ∧ bounded Z ∧
    exitCarry Z.reverse 1=1 ∧
    R=N152CarrySeparation.NeutralRunInverse.aligned Z (p/10) 1 ∧
    bounded R ∧ exitCarry R.reverse 1=1 ∧
    W=12::9::R ∧ A=10::3::V ∧ bounded V ∧
    phase28AfterSecond R 9=V++[10]

/-- No new suffix is chosen: all four words are the witnesses already
carried by the complete phase27--29 result. The Q29 second-two exclusion
fixes the last actual carry, including the neutral9 low inlet1. -/
theorem phase27_nine_fourteen_output_port
    (P W A : List Nat) (hwords : Phase27FiveWords P W A)
    (hp : P.tail.headD 0=9 ∨ P.tail.headD 0=14)
    (hne2 : A.tail.headD 0≠2) :
    A.tail.headD 0=3 ∧ exitCarry W.tail.tail.reverse 1=1 ∧
      Phase27NeutralOutputWords P W A := by
  obtain ⟨p,Z,k,t,R,v,V,q,hPword,hZ,hkdef,hk,htdef,ht9,hRdef,hR,
    hWword,hAword,hV,hqdef,hq,hvdef,hv9,hv4,hvne9,hres28,
    hp13,hp10,hp14⟩ := hwords
  have hp' : p=9 ∨ p=14 := by
    simpa only [hPword,List.tail_cons,List.headD_cons] using hp
  have hk1 : k=1 := by
    rcases hp' with hp9|hp14'
    · rcases (show k=0 ∨ k=1 by omega) with hk0|hk1
      · have ht18 : t=18 := by
          simpa only [hp9,hk0,Nat.reduceAdd,Nat.reduceMod] using htdef
        omega
      · exact hk1
    · exact hp14 hp14'
  have ht : t=9 := by
    rcases hp' with hp9|hp14'
    · simpa only [hp9,hk1,Nat.reduceAdd,Nat.reduceMod] using htdef
    · simpa only [hp14',hk1,Nat.reduceAdd,Nat.reduceMod] using htdef
  have hvne2 : v≠2 := by
    simpa only [hAword,List.tail_cons,List.headD_cons] using hne2
  have hq1 : q=1 := by
    rcases (show q=0 ∨ q=1 by omega) with hq0|hq1
    · have hv2 : v=2 := by
        simpa only [ht,hq0,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hvdef
      exact False.elim (hvne2 hv2)
    · exact hq1
  have hv3 : v=3 := by
    simpa only [ht,hq1,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hvdef
  have hZr : exitCarry Z.reverse 1=1 := hkdef.symm.trans hk1
  have hRr : exitCarry R.reverse 1=1 := hqdef.symm.trans hq1
  have hW : W=12::9::R := by simpa only [ht] using hWword
  have hA : A=10::3::V := by simpa only [hv3] using hAword
  have hsecond : A.tail.headD 0=3 := by
    simp only [hA,List.tail_cons,List.headD_cons]
  have hport : exitCarry W.tail.tail.reverse 1=1 := by
    simpa only [hW,List.tail_cons] using hRr
  have hterminal : phase28AfterSecond R 9=V++[10] := by
    simpa only [ht] using hres28
  exact ⟨hsecond,hport,p,Z,R,V,hPword,hp',hZ,hZr,hRdef,hR,hRr,hW,hA,hV,hterminal⟩

end ThirteenTwelveSixteenTwelveOneHeadSevenPorts

theorem returning_phase10_twelve_one_head_seven_ports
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
          (F.headD 0=16 → F.tail≠[] ∧ D.headD 0=10 ∧ D.tail≠[] ∧
            ThirteenTwelveSixteenNextHead.NextHeadSet (F.tail.headD 0) ∧
            ThirteenTwelveSixteenNextHead.NineNextRows
              (F.tail.headD 0) (exitCarry F.tail.tail.reverse 0)
              (E.tail.headD 0) (exitCarry E.tail.reverse 0) (D.tail.headD 0) ∧
            (D.tail.headD 0=9 → exitCarry D.tail.tail.reverse 1=1)) ∧
          (F.headD 0=16 → D.tail.headD 0≠9) ∧
          (F.headD 0=16 → (D.tail.headD 0=11 ∨ D.tail.headD 0=13) →
            exitCarry D.tail.tail.reverse 1=0) ∧
          (F.headD 0=16 → D.tail.headD 0=12 →
            exitCarry D.tail.tail.reverse 1=0 →
            T.tail.headD 0=7 ∧ exitCarry T.tail.tail.reverse 1=1 ∧
            (Q 13).tail.tail.tail.headD 0=8 ∧
            exitCarry (Q 13).tail.tail.tail.tail.reverse 0=1 ∧
            B.tail.headD 0=9 ∧ B.tail.tail.headD 0=9 ∧
            exitCarry B.tail.tail.tail.reverse 1=1) ∧
          (F.headD 0=16 → D.tail.headD 0=12 →
            exitCarry D.tail.tail.reverse 1=1 →
            ∃ H A2 P, D=10::12::H ∧ exitCarry H.reverse 1=1 ∧
              A=2::6::A2 ∧
              A2++[z,14]=N152CarrySeparation.NeutralRunInverse.aligned H 1 1 ∧
              T=10::8::P ∧ P=residualImage A2 6 z ∧
              bounded P ∧ P≠[] ∧ exitCarry P 0=1 ∧ 6≤P.headD 0 ∧
              (Q 13).tail.tail.tail.headD 0=9+exitCarry P.reverse 1 ∧
              ((Q 13).tail.tail.tail.headD 0=9 ∨
                (Q 13).tail.tail.tail.headD 0=10) ∧
              ((Q 13).tail.tail.tail.headD 0=9 →
                11≤(Q 13).tail.tail.tail.tail.headD 0) ∧
              exitCarry (Q 13).tail.tail.tail.reverse 0=1 ∧
              (Q 14).tail.tail.headD 0=11 ∧
              ((Q 14).tail.tail.tail.headD 0=0 ∨
                (Q 14).tail.tail.tail.headD 0=1 ∨
                (Q 14).tail.tail.tail.headD 0=9) ∧
              B.tail.headD 0=10 ∧
              (B.tail.tail.headD 0=1 ∨
                B.tail.tail.headD 0=2 ∨ B.tail.tail.headD 0=3) ∧
              exitCarry B.tail.tail.reverse 1=0) ∧
          (F.headD 0=16 → D.tail.headD 0=12 →
            exitCarry D.tail.tail.reverse 1=1 →
            (Q 16).tail.headD 0=1 ∧ (Q 17).tail.headD 0=7 ∧
              exitCarry (Q 17).tail.tail.reverse 1=0 ∧
              (Q 19).tail.headD 0=5 ∧
              exitCarry (Q 19).tail.tail.reverse 0=1 ∧
              9≤(Q 19).tail.tail.headD 0 ∧
              (Q 20).tail.headD 0=12 ∧ (Q 21).tail.headD 0=10 ∧
              ((exitCarry (Q 21).tail.tail.reverse 1=0 ∧
                  (Q 22).tail.headD 0=0 ∧ (Q 23).headD 0=6) ∨
               (exitCarry (Q 21).tail.tail.reverse 1=1 ∧
                  (Q 22).tail.headD 0=1 ∧ (Q 23).headD 0=7))) ∧
          (F.headD 0=16 → D.tail.headD 0=12 →
            exitCarry D.tail.tail.reverse 1=1 →
            B.tail.tail.headD 0=2 ∨ B.tail.tail.headD 0=3) ∧
          (F.headD 0=16 → D.tail.headD 0=12 →
            exitCarry D.tail.tail.reverse 1=1 →
            ThirteenTwelveSixteenTwelveOneHeadSix.TwelveOneHeadSixWords Q B) ∧
          (F.headD 0=16 → D.tail.headD 0=12 →
            exitCarry D.tail.tail.reverse 1=1 → (Q 23).headD 0=7 →
            ThirteenTwelveSixteenTwelveOneHeadSeven.TwelveOneHeadSevenWords Q B) ∧
          (F.headD 0=16 → D.tail.headD 0=12 →
            exitCarry D.tail.tail.reverse 1=1 → (Q 23).headD 0=7 →
            ((Q 27).tail.headD 0=9 ∨ (Q 27).tail.headD 0=14) →
            (Q 29).tail.headD 0=3 ∧
            exitCarry (Q 28).tail.tail.reverse 1=1 ∧
            ThirteenTwelveSixteenTwelveOneHeadSevenPorts.Phase27NeutralOutputWords
              (Q 27) (Q 28) (Q 29)) := by
  obtain ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,hU,hUne,h7word,hUr,hUf,h8fromU,h8f,hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour,hset,hFset,hlinked,hlate,hcorrelation,hBsecond,hsixteen,hnotnine,hfollowing,htwelve0,htwelve1,hlater1,hthird23,hhead6,hhead7⟩ :=
    returning_phase10_twelve_one_sixteen_twelve_one_head_seven Q h R z hz hrow10 V B htrace
  have h29ne2 : (Q 29).tail.headD 0≠2 :=
    (returning_phase12_two_phase29_second_ne_two Q h
      (0::4::N152CarrySeparation.NeutralRunInverse.aligned T 1 1)
      h12).2.2.2.2.2.2
  have hports : (F.headD 0=16 → D.tail.headD 0=12 →
            exitCarry D.tail.tail.reverse 1=1 → (Q 23).headD 0=7 →
            ((Q 27).tail.headD 0=9 ∨ (Q 27).tail.headD 0=14) →
            (Q 29).tail.headD 0=3 ∧
            exitCarry (Q 28).tail.tail.reverse 1=1 ∧
            ThirteenTwelveSixteenTwelveOneHeadSevenPorts.Phase27NeutralOutputWords
              (Q 27) (Q 28) (Q 29)) := by
    intro hF16 hd12 hone h7 hp
    have hcopy := hhead7 hF16 hd12 hone h7
    obtain ⟨J7,g7,K7,G7,H7,Y7,t7,N7,hB7,hJ7,hJ7r,hK7def,hK7,
      h16,hG7def,hG7,h17,hg7def,hg7,hH7def,hH7,h18,h19,hY7,
      hres18,hwords19,h23word,hN7,hwords23,hwords27,hfive,
      hg0,hg1,h23trace,h27trace,h29head,h31head⟩ := hcopy
    exact ThirteenTwelveSixteenTwelveOneHeadSevenPorts.phase27_nine_fourteen_output_port
      (Q 27) (Q 28) (Q 29) hwords27 hp h29ne2
  exact ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,hU,hUne,h7word,hUr,hUf,h8fromU,h8f,hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour,hset,hFset,hlinked,hlate,hcorrelation,hBsecond,hsixteen,hnotnine,hfollowing,htwelve0,htwelve1,hlater1,hthird23,hhead6,hhead7,hports⟩

#print axioms ThirteenTwelveSixteenTwelveOneHeadSevenPorts.phase27_nine_fourteen_output_port
#print axioms returning_phase10_twelve_one_head_seven_ports
end UniformCapLeftTailDynamics
