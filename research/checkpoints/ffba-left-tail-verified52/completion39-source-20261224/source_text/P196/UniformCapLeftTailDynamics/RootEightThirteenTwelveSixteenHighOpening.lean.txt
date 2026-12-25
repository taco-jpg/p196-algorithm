import P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveSixteenEarlyNext
import P196.UniformCapLeftTailDynamics.RootEightOpeningSixteenThreeNextBound

/-! The same early source N cannot satisfy both its phase4 upper bound
and the low sixteen phase6 rows. All prior opening data are retained. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseSixThirteenTwelveSixteenSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem low_source_rows_impossible (r n c b h : Nat)
    (hrows : ThirteenTwelveSixteenEarlyNext.NineSourceRows 0 r n c b h)
    (hupper : n≤12) : False := by
  rcases hrows with
    ⟨hi,hr,hn,hc,hb,hh⟩|
    ⟨hi,hr,hn,hc,hb,hh⟩|
    ⟨hi,hr,hn,hc,hb,hh⟩|
    ⟨hi,hr,hn,hc,hb,hh⟩|
    ⟨hi,hr,hn,hc,hb,hh⟩|
    ⟨hi,hr,hn,hc,hb,hh⟩|
    ⟨hi,hr,hn,hc,hb,hh⟩|
    ⟨hi,hr,hn,hc,hb,hh⟩|
    ⟨hi,hr,hn,hc,hb,hh⟩ <;> omega

/-- The complete common opening forces the high t7/m15/p13 arm
when the same Q7 suffix starts with16. -/
theorem returning_phase10_twelve_one_sixteen_high_opening
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (F7 : List Nat)
    (hrow7 : Q 7=8::13::12::F7)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14])
    (V B12 : List Nat) (htrace : PhaseTenTwelveOneTwoFourTrace Q V B12) :
    ∃ U a A b B v C u D x E q G y F, bounded U ∧ U≠[] ∧ Q 7=8::U ∧
      exitCarry U.reverse 0=1 ∧ exitCarry U 0=0 ∧
      Q 8=N152CarrySeparation.NeutralRunInverse.aligned U 0 0++[8] ∧
      exitCarry (Q 8) 1=0 ∧
      bounded A ∧ A≠[] ∧ Q 6=a::A ∧ (a=7 ∨ a=16) ∧
      PhaseSixSevenComplete.phase6Prefix (Q 6)=Q 7++[4] ∧
      PhaseSixSevenComplete.phase6Residual A a=U++[4] ∧
      exitCarry (Q 6) 0=exitCarry A (a/10) ∧
      exitCarry (Q 6).reverse 0=(a+exitCarry A.reverse 0)/10 ∧
      Q 6=N152CarrySeparation.NeutralRunInverse.aligned (Q 5) 1 1 ∧
      exitCarry (Q 5) 1=1 ∧ exitCarry (Q 5).reverse 1=0 ∧
      bounded B ∧ B≠[] ∧ Q 5=b::B ∧
      ((a=7 ∧ b=3 ∧ exitCarry B.reverse 1=0) ∨
       (a=16 ∧ b=7 ∧ exitCarry B.reverse 1=1)) ∧
      exitCarry B 0=1 ∧
      A=N152CarrySeparation.NeutralRunInverse.aligned B 0 1 ∧
      bounded C ∧ C≠[] ∧ Q 4=v::C ∧
      ((b=3 ∧ (v=2 ∨ v=11)) ∨ (b=7 ∧ (v=6 ∨ v=15))) ∧
      PhaseFourFiveComplete.phase4Prefix (Q 4)=Q 5++[10] ∧
      PhaseFourFiveComplete.phase4Residual C v=B++[10] ∧
      exitCarry (Q 4) 0=exitCarry C (v/10) ∧
      exitCarry (Q 4).reverse 1=(v+exitCarry C.reverse 1)/10 ∧
      Q 4=N152CarrySeparation.NeutralRunInverse.aligned (Q 3) 1 1 ∧
      exitCarry (Q 3) 1=1 ∧ exitCarry (Q 3).reverse 1=1 ∧
      bounded D ∧ D≠[] ∧ Q 3=u::D ∧
      ((v=2 ∧ u=10 ∧ exitCarry D.reverse 1=1) ∨
       (v=11 ∧ u=15 ∧ exitCarry D.reverse 1=0) ∨
       (v=6 ∧ u=12 ∧ exitCarry D.reverse 1=1) ∨
       (v=15 ∧ u=17 ∧ exitCarry D.reverse 1=0)) ∧
      exitCarry D 1=1 ∧
      C=N152CarrySeparation.NeutralRunInverse.aligned D 1 1 ∧
      bounded E ∧ E≠[] ∧ Q 2=x::E ∧
      ((u=10 ∧ v=2 ∧ b=3 ∧ a=7 ∧ (x=6 ∨ x=15)) ∨
       (u=12 ∧ v=6 ∧ b=7 ∧ a=16 ∧ (x=8 ∨ x=17))) ∧
      exitCarry D.reverse 1=1 ∧
      PhaseTwoThreeComplete.phase2Prefix (Q 2)=Q 3++[16] ∧
      PhaseTwoThreeComplete.phase2Residual E x=D++[16] ∧
      exitCarry (Q 2) 0=exitCarry E (x/10) ∧
      exitCarry (Q 2).reverse 0=(x+exitCarry E.reverse 0)/10 ∧
      bounded G ∧ G≠[] ∧ Q 0=q::G ∧ (q=8 ∨ q=17 ∨ q=18) ∧
      bounded F ∧ F≠[] ∧ Q 1=y::F ∧
      (((q=8 ∨ q=17) ∧ y=12 ∧ x=6 ∧ u=10 ∧ v=2 ∧ b=3 ∧ a=7) ∨
       (q=18 ∧ y=13 ∧ x=8 ∧ u=12 ∧ v=6 ∧ b=7 ∧ a=16)) ∧
      PhaseZeroOneTwoComplete.phase0Prefix (Q 0)=Q 1++[4] ∧
      PhaseZeroOneTwoComplete.phase0Residual G q=F++[4] ∧
      Q 2=N152CarrySeparation.NeutralRunInverse.aligned (Q 1) 1 0 ∧
      exitCarry (Q 1) 1=0 ∧ exitCarry (Q 1).reverse 0=1 ∧
      exitCarry F.reverse 0=1 ∧ exitCarry F 1=0 ∧
      E=N152CarrySeparation.NeutralRunInverse.aligned F 1 0 ∧
      exitCarry (Q 0) 1=exitCarry G ((q+1)/10) ∧
      exitCarry (Q 0).reverse 0=(q+exitCarry G.reverse 0)/10 ∧
      exitCarry (Q 2).reverse 0=0 ∧ exitCarry (Q 2) 0=exitCarry E 0 ∧
      U=13::12::F7 ∧ bounded F7 ∧
      ∃ m G0 t H n K p J,
        bounded G0 ∧ bounded H ∧ bounded K ∧ bounded J ∧
        K≠[] ∧ J≠[] ∧ F7≠[] ∧
        A=m::G0 ∧ B=t::H ∧ G0=n::K ∧ H=p::J ∧
        (m=6 ∨ m=15) ∧ (n=6 ∨ n=15) ∧
        PhaseFiveSevenNonneutralFront.EightFronts
          a b 6 m t (exitCarry H.reverse 1) ∧
        OpeningThirteenTwelve.SixFronts a b m n t p (exitCarry J.reverse 1) ∧
        exitCarry H (t/10)=1 ∧ exitCarry J ((p+t/10)/10)=1 ∧
        G0=N152CarrySeparation.NeutralRunInverse.aligned H (t/10) 1 ∧
        K=N152CarrySeparation.NeutralRunInverse.aligned J ((p+t/10)/10) 1 ∧
        PhaseSixSevenComplete.phase6Residual G0 m=(12::F7)++[4] ∧
        PhaseSixSevenComplete.phase6Residual K n=F7++[4] ∧
        (n+m/10)/10=n/10 ∧
        exitCarry G0.reverse 0=(n+exitCarry K.reverse 0)/10 ∧
        Q 6=a::m::n::K ∧ Q 5=b::t::p::J ∧
        exitCarry F7 1=0 ∧ F7.headD 0≤16 ∧ (n=15 → F7.headD 0≤15) ∧
        OpeningThirteenTwelvePhaseFour.FourOpeningRows
          a b m n t p (exitCarry J.reverse 1) ∧
        ∃ w C1 r D1 s E1,
          bounded C1 ∧ C1≠[] ∧ bounded D1 ∧ D1≠[] ∧
          bounded E1 ∧ E1≠[] ∧
          C=w::C1 ∧ D=r::D1 ∧ E=s::E1 ∧
          OpeningThirteenTwelvePhaseFour.PhaseFourCellRows v t w ∧
          OpeningThirteenTwelvePhaseFour.PhaseThreeCellRows
            v t w r (exitCarry D1.reverse 1) ∧
          OpeningThirteenTwelvePhaseFour.PhaseTwoCellRows
            x r s (exitCarry E1.reverse 0) ∧
          PhaseFourFiveComplete.phase4Residual C1 w=(p::J)++[10] ∧
          C1=N152CarrySeparation.NeutralRunInverse.aligned D1 1 1 ∧
          PhaseTwoThreeComplete.phase2Residual E1 s=D1++[16] ∧
          exitCarry D1 1=1 ∧
          exitCarry C 0=exitCarry C1 (w/10) ∧
          exitCarry C.reverse 1=(w+exitCarry C1.reverse 1)/10 ∧
          exitCarry E 0=exitCarry E1 (s/10) ∧
          exitCarry E.reverse 0=(s+exitCarry E1.reverse 0)/10 ∧
          Q 4=v::w::C1 ∧ Q 3=u::r::D1 ∧ Q 2=x::s::E1 ∧
          (F7.headD 0=16 →
            n=6 ∧ ∃ L j N, bounded L ∧ L≠[] ∧ bounded N ∧ N≠[] ∧
              K=9::L ∧ J=j::N ∧ exitCarry L.reverse 0=1 ∧
              PhaseSixSevenComplete.phase6Residual L 9=F7.tail++[4] ∧
              exitCarry F7.tail.reverse 0=0 ∧ F7.tail≠[] ∧
              L=N152CarrySeparation.NeutralRunInverse.aligned
                N ((j+(p+t/10)/10)/10) 1 ∧
              exitCarry N ((j+(p+t/10)/10)/10)=1 ∧
              exitCarry J.reverse 1=0 ∧
              ThreeOpeningSources a b m t p j (exitCarry N.reverse 1)) ∧
          (t=7 → OpeningThirteenTwelvePhaseFourPeel.SevenThirteenPeel C1 D1 E1 J w s) ∧
          (F7.headD 0=16 →
            n=6 ∧ ∃ L j N, bounded L ∧ L≠[] ∧ bounded N ∧ N≠[] ∧
              K=9::L ∧ J=j::N ∧ exitCarry L.reverse 0=1 ∧
              PhaseSixSevenComplete.phase6Residual L 9=F7.tail++[4] ∧
              exitCarry F7.tail.reverse 0=0 ∧ F7.tail≠[] ∧
              L=N152CarrySeparation.NeutralRunInverse.aligned
                N ((j+(p+t/10)/10)/10) 1 ∧
              exitCarry N ((j+(p+t/10)/10)/10)=1 ∧
              exitCarry J.reverse 1=0 ∧
              PhaseSixThirteenTwelveSixteenPeel.TwoOpeningSources a b m t p j (exitCarry N.reverse 1)) ∧
          (F7.headD 0=16 →
            n=6 ∧ ∃ L j N, bounded L ∧ L≠[] ∧ bounded N ∧ N≠[] ∧
              K=9::L ∧ J=j::N ∧ exitCarry L.reverse 0=1 ∧
              PhaseSixSevenComplete.phase6Residual L 9=F7.tail++[4] ∧
              exitCarry F7.tail.reverse 0=0 ∧ F7.tail≠[] ∧
              L=N152CarrySeparation.NeutralRunInverse.aligned
                N ((j+(p+t/10)/10)/10) 1 ∧
              exitCarry N ((j+(p+t/10)/10)/10)=1 ∧
              exitCarry J.reverse 1=0 ∧
              PhaseSixThirteenTwelveSixteenPeel.TwoOpeningSources a b m t p j (exitCarry N.reverse 1) ∧
              ThirteenTwelveSixteenEarlyNext.NineSourceRows
                ((j+(p+t/10)/10)/10) (exitCarry N.reverse 1)
                (N.headD 0) (exitCarry N.tail.reverse 1)
                (L.headD 0) (F7.tail.headD 0)) ∧
          (F7.headD 0=16 → t=7 ∧ m=15 ∧ p=13) := by
  obtain ⟨U,a,A,b,B,v,C,u,D,x,E,q,
    G,y,F,hU,hUne,h7,hUr,hUf,h8,h8f,hA,hAne,
    h6word,hfront,hmap6,hfull6,h6f,h6r,hmap5,h5f,h5r,hB,hBne,h5word,
    hfront5,hBf,hrest,hC,hCne,h4word,hfront4,hmap4,hfull4,h4f,h4r,hmap3,
    h3f,h3r,hD,hDne,h3word,hfront3,hDf,hrest3,hE,hEne,h2word,hjoined,
    hDr,hmap2,hfull2,h2f,h2r,hG,hGne,h0word,hq,hF,hFne,h1word,
    hjoined0,hmap0,hfull0,hmap1,h1f,h1r,hFr,hFf,hFalign,h0f',h0r',h2r0,
    h2f0,hUword,hF7,m,G0,t,H,n,K,p,J,hG0,
    hH,hK,hJ,hKne,hJne,hF7ne,hAword,hBword,hGword,hHword,hm6,hn,
    hfronts,hsix,hHf,hJf,hGimage,hKimage,hpeel12,hnext,hkin,hGrev,hQ6,hQ5,
    hF7f,hFbound,hFbound15,hfourOpen,w,C1,r,D1,s,E1,hC1,hC1ne,
    hD1,hD1ne,hE1,hE1ne,hCword,hDword,hEword,hfour,hthree,htwo,h4rest,hC1map,
    h2rest,hD1f,hCf,hCr,hEf,hEr,hQ4,hQ3,hQ2,hsixteen,hseven,hsixteen_two,
    hsixteen_next⟩ :=
    returning_phase10_twelve_one_sixteen_earlier_next
      Q h F7 hrow7 R z hz hrow10 V B12 htrace
  have hhigh : F7.headD 0=16 → t=7 ∧ m=15 ∧ p=13 := by
    intro h16
    obtain ⟨hn6,L,j,N,hL,hLne,hN,hNne,hKword,hJword,hLr,hLmap,
      hFtailr,hFtailne,hLimage,hNf,hJr,htwoRows,hrows⟩ := hsixteen_next h16
    rcases htwoRows with
      ⟨ha7,hb3,hm6,ht3,hp3,hj4,hc1⟩|⟨ha7,hb3,hm15,ht7,hp13,hj9,hc0⟩
    · have hw : w=1 ∨ w=10 := by
        rcases hfour with ⟨hv2,ht3',hw⟩|⟨hv2,ht7,hw⟩|⟨hv6,ht13,hw⟩
        · exact hw
        · omega
        · omega
      have hJ4 : J=4::N := by
        simpa only [hj4] using hJword
      have h4 : PhaseFourFiveComplete.phase4Residual C1 w=(3::4::N)++[10] := by
        simpa only [hp3,hJ4] using h4rest
      have hupper := (OpeningSixteenThreeNextBound.phase4_three_four_complete_tail
        C1 N w hC1 hw h4).2
      have hrows0 : ThirteenTwelveSixteenEarlyNext.NineSourceRows
          0 (exitCarry N.reverse 1) (N.headD 0)
          (exitCarry N.tail.reverse 1) (L.headD 0) (F7.tail.headD 0) := by
        simpa only [hj4,hp3,ht3,Nat.reduceDiv,Nat.reduceAdd] using hrows
      exact False.elim (low_source_rows_impossible
        (exitCarry N.reverse 1) (N.headD 0) (exitCarry N.tail.reverse 1)
        (L.headD 0) (F7.tail.headD 0) hrows0 hupper)
    · exact ⟨ht7,hm15,hp13⟩
  exact ⟨U,a,A,b,B,v,C,u,D,x,E,q,
    G,y,F,hU,hUne,h7,hUr,hUf,h8,h8f,hA,hAne,
    h6word,hfront,hmap6,hfull6,h6f,h6r,hmap5,h5f,h5r,hB,hBne,h5word,
    hfront5,hBf,hrest,hC,hCne,h4word,hfront4,hmap4,hfull4,h4f,h4r,hmap3,
    h3f,h3r,hD,hDne,h3word,hfront3,hDf,hrest3,hE,hEne,h2word,hjoined,
    hDr,hmap2,hfull2,h2f,h2r,hG,hGne,h0word,hq,hF,hFne,h1word,
    hjoined0,hmap0,hfull0,hmap1,h1f,h1r,hFr,hFf,hFalign,h0f',h0r',h2r0,
    h2f0,hUword,hF7,m,G0,t,H,n,K,p,J,hG0,
    hH,hK,hJ,hKne,hJne,hF7ne,hAword,hBword,hGword,hHword,hm6,hn,
    hfronts,hsix,hHf,hJf,hGimage,hKimage,hpeel12,hnext,hkin,hGrev,hQ6,hQ5,
    hF7f,hFbound,hFbound15,hfourOpen,w,C1,r,D1,s,E1,hC1,hC1ne,
    hD1,hD1ne,hE1,hE1ne,hCword,hDword,hEword,hfour,hthree,htwo,h4rest,hC1map,
    h2rest,hD1f,hCf,hCr,hEf,hEr,hQ4,hQ3,hQ2,hsixteen,hseven,hsixteen_two,
    hsixteen_next,hhigh⟩

#print axioms returning_phase10_twelve_one_sixteen_high_opening
end UniformCapLeftTailDynamics
