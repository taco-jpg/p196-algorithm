import P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveSixteenTwelveOne
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyThreeSixPhysical

/-! Reuse the accepted phase23 support on the same Q to eliminate the
second-five / following-zero row after the D12/carry-one necessity. -/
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

namespace ThirteenTwelveSixteenTwelveOneLater

private theorem source_ten_zero_ports
    (x c r e g a : Nat) (hs : TwelveOneSourceSecondState x c r e g a)
    (hx : x=10) (hc : c=0) : r=1 ∧ e=7 ∧ g=0 ∧ a=5 := by
  simp only [TwelveOneSourceSecondState,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at hs
  rcases hs with ⟨h9,_,_,_,_,_⟩|⟨_,_,hr,he,hg,ha⟩|
    ⟨h14,_,_,_,_,_⟩|⟨_,hc1,_,_,_,_⟩|
    ⟨h15,_,_,_,_,_⟩|⟨_,hc1,_,_,_,_⟩|⟨h15,_,_,_,_,_⟩
  · omega
  · exact ⟨hr,he,hg,ha⟩
  · omega
  · omega
  · omega
  · omega
  · omega

/-- The accepted phase23 head-six support excludes precisely the existing
second-five / following-zero row. All remaining outputs are actual Q ports. -/
theorem phase19_five_later_second_ports
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (hstates : TwelveOneLaterSecondState ((Q 19).tail.headD 0)
      (exitCarry (Q 19).tail.tail.reverse 0) ((Q 20).tail.headD 0)
      ((Q 21).tail.headD 0) (exitCarry (Q 21).tail.tail.reverse 1)
      ((Q 22).tail.headD 0) ((Q 23).headD 0))
    (hfive : (Q 19).tail.headD 0=5) :
    exitCarry (Q 19).tail.tail.reverse 0=1 ∧
      (Q 20).tail.headD 0=12 ∧ (Q 21).tail.headD 0=10 ∧
      ((exitCarry (Q 21).tail.tail.reverse 1=0 ∧
          (Q 22).tail.headD 0=0 ∧ (Q 23).headD 0=6) ∨
       (exitCarry (Q 21).tail.tail.reverse 1=1 ∧
          (Q 22).tail.headD 0=1 ∧ (Q 23).headD 0=7)) := by
  simp only [TwelveOneLaterSecondState,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at hstates
  rcases hstates with ⟨h3,_,_,_,_,_,_⟩|⟨h3,_,_,_,_,_,_⟩|
    ⟨_,_,_,h9,_,_,h6⟩|⟨_,hc,hw,hs,hh,hv,hp⟩|
    ⟨_,hc,hw,hs,hh,hv,hp⟩|⟨h7,_,_,_,_,_,_⟩|⟨h8,_,_,_,_,_,_⟩
  · omega
  · omega
  · obtain ⟨B0,htrace0,hnot14,hnot9,hrows,h19head,h21head,h19tail,h21tail,
      h23,h27,h25,h31,h33,hq34,h31ne,hs31,h29ten,hs23,h25tail,htwo,hnew⟩ :=
      returning_phase12_two_phase23_six_second_trace Q h P hrow12 h6
    rcases hnew.2 with ⟨h10,_⟩|⟨h14,_,_⟩ <;> omega
  · exact ⟨hc,hw,hs,Or.inl ⟨hh,hv,hp⟩⟩
  · exact ⟨hc,hw,hs,Or.inr ⟨hh,hv,hp⟩⟩
  · omega
  · omega

private theorem reverse_zero_outlet_one_head_lower
    (X : List Nat) (hX : bounded X) (hr : exitCarry X.reverse 0=1) :
    9≤X.headD 0 := by
  cases X with
  | nil =>
    have hbad : (0:Nat)=1 := by
      simpa only [List.reverse_nil,exitCarry] using hr
    omega
  | cons x Y =>
    have hY : bounded Y := by
      intro y hy
      exact hX y (List.mem_cons_of_mem x hy)
    have hc : exitCarry Y.reverse 0≤1 :=
      exit_bound Y.reverse 0 (by decide)
        (fun y hy => hY y (List.mem_reverse.mp hy))
    have hq : (x+exitCarry Y.reverse 0)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hr
    have hx : 9≤x := by omega
    simpa only [List.headD_cons] using hx

private theorem same_source_ten_zero_later_ports
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (V B : List Nat) (htrace : PhaseTenTwelveOneTwoFourTrace Q V B)
    (hB10 : B.tail.headD 0=10)
    (hBzero : exitCarry B.tail.tail.reverse 1=0) :
    (Q 16).tail.headD 0=1 ∧ (Q 17).tail.headD 0=7 ∧
      exitCarry (Q 17).tail.tail.reverse 1=0 ∧
      (Q 19).tail.headD 0=5 ∧ exitCarry (Q 19).tail.tail.reverse 0=1 ∧
      9≤(Q 19).tail.tail.headD 0 ∧
      (Q 20).tail.headD 0=12 ∧ (Q 21).tail.headD 0=10 ∧
      ((exitCarry (Q 21).tail.tail.reverse 1=0 ∧
          (Q 22).tail.headD 0=0 ∧ (Q 23).headD 0=6) ∨
       (exitCarry (Q 21).tail.tail.reverse 1=1 ∧
          (Q 22).tail.headD 0=1 ∧ (Q 23).headD 0=7)) := by
  rcases htrace with ⟨_,_,_,htrace15,hlater,_⟩
  have hports := source_ten_zero_ports _ _ _ _ _ _
    hlater.2.2.2.1 hB10 hBzero
  have hlate := phase19_five_later_second_ports
    Q h P hrow12 hlater.2.2.2.2.1 hports.2.2.2
  rcases htrace15 with ⟨_,_,h19,_⟩
  rcases h19 with ⟨h18,_,_⟩
  rcases h18 with ⟨_,_,hQ19,_⟩
  have htail : bounded (Q 19).tail.tail := by
    intro x hx
    cases hword : Q 19 with
    | nil =>
      simp only [hword,List.tail_nil,List.not_mem_nil] at hx
    | cons a L =>
      cases L with
      | nil =>
        simp only [hword,List.tail_cons,List.tail_nil,List.not_mem_nil] at hx
      | cons b N =>
        have hmem : x∈N := by simpa only [hword,List.tail_cons] using hx
        apply hQ19 x
        rw [hword]
        exact List.mem_cons_of_mem a (List.mem_cons_of_mem b hmem)
  have hlow := reverse_zero_outlet_one_head_lower
    (Q 19).tail.tail htail hlate.1
  exact ⟨hports.1,hports.2.1,hports.2.2.1,hports.2.2.2,
    hlate.1,hlow,hlate.2.1,hlate.2.2.1,hlate.2.2.2⟩

end ThirteenTwelveSixteenTwelveOneLater


/-- Extend the original complete D12/carry-one result on the same B and Q. -/
theorem returning_phase10_twelve_one_sixteen_twelve_one_later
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
                  (Q 22).tail.headD 0=1 ∧ (Q 23).headD 0=7))) := by
  obtain ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,hU,hUne,h7word,hUr,hUf,h8fromU,h8f,hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour,hset,hFset,hlinked,hlate,hcorrelation,hBsecond,hsixteen,hnotnine,hfollowing,htwelve0,htwelve1⟩ :=
    returning_phase10_twelve_one_sixteen_twelve_one
      Q h R z hz hrow10 V B htrace
  have hlater1 : (F.headD 0=16 → D.tail.headD 0=12 →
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
                  (Q 22).tail.headD 0=1 ∧ (Q 23).headD 0=7))) := by
    intro hF16 hd12 hone
    obtain ⟨H,A2,P,hDword,hHr,hAword,hAfull,hTword,hPword,
      hP,hPne,hPf,hPlo,hphase12,hfourth,hfifth,h13r,hU3,hU4,
      hB10,hBsmall,hBzero⟩ := htwelve1 hF16 hd12 hone
    exact ThirteenTwelveSixteenTwelveOneLater.same_source_ten_zero_later_ports
      Q h (0::4::N152CarrySeparation.NeutralRunInverse.aligned T 1 1) h12
      V B hold hB10 hBzero
  exact ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,hU,hUne,h7word,hUr,hUf,h8fromU,h8f,hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour,hset,hFset,hlinked,hlate,hcorrelation,hBsecond,hsixteen,hnotnine,hfollowing,htwelve0,htwelve1,hlater1⟩

#print axioms ThirteenTwelveSixteenTwelveOneLater.phase19_five_later_second_ports
#print axioms returning_phase10_twelve_one_sixteen_twelve_one_later
end UniformCapLeftTailDynamics
