import P196.UniformCapLeftTailDynamics.RootEightPhaseSixThirteenTwelveFourthPullback
import P196.UniformCapLeftTailDynamics.RootEightOpeningThirteenTwelvePhaseFour

/-! The actual phase6 fourth cell 16 selects three earlier suffix states.
The neutral9 source is retained at its genuine inlet1. Complete opening
words, terminal4, and all true forward/reverse suffix carries remain. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseSixThirteenTwelveSixteenSources

abbrev NeutralSourceRows (l j c : Nat) : Prop :=
  (l=0 ∧ j=4 ∧ c=1) ∨
  (l=1 ∧ j=4 ∧ c=0) ∨
  (l=1 ∧ j=9 ∧ c=0)

abbrev ThreeOpeningSources (a b m t p j c : Nat) : Prop :=
  (a=7 ∧ b=3 ∧ m=6 ∧ t=3 ∧ p=3 ∧ j=4 ∧ c=1) ∨
  (a=7 ∧ b=3 ∧ m=15 ∧ t=7 ∧ p=13 ∧ j=4 ∧ c=0) ∨
  (a=7 ∧ b=3 ∧ m=15 ∧ t=7 ∧ p=13 ∧ j=9 ∧ c=0)

theorem aligned_nine_with_zero_reverse_sources
    (J L : List Nat) (l : Nat) (hJ : bounded J)
    (hl : l=0 ∨ l=1) (hJr : exitCarry J.reverse 1=0)
    (hJf : exitCarry J l=1)
    (himage : N152CarrySeparation.NeutralRunInverse.aligned J l 1=9::L)
    (hLr : exitCarry L.reverse 0=1) :
    ∃ j N, bounded N ∧ N≠[] ∧ J=j::N ∧
      NeutralSourceRows l j (exitCarry N.reverse 1) ∧
      L=N152CarrySeparation.NeutralRunInverse.aligned N ((j+l)/10) 1 ∧
      exitCarry N ((j+l)/10)=1 := by
  cases J with
  | nil =>
    simp only [List.reverse_nil,exitCarry] at hJr
    exact False.elim ((by decide : (1:Nat)≠0) hJr)
  | cons j N =>
    have hj : j≤18 := hJ j List.mem_cons_self
    have hN : bounded N := by
      intro x hx
      exact hJ x (List.mem_cons_of_mem j hx)
    let c := exitCarry N.reverse 1
    have hc : c≤1 := exit_bound N.reverse 1 (by decide)
      (fun x hx => hN x (List.mem_reverse.mp hx))
    have hout : (j+c)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,c] using hJr
    have hcell : (j+l)%10+(j+c)%10=9 := by
      have he := congrArg (fun W : List Nat => W.headD 0) himage
      simpa only [aligned_cons,List.headD_cons,c] using he
    have hlb : l≤1 := by rcases hl with rfl|rfl <;> decide
    have hneutral := (neutral_cell j l c hj hlb hc).mp hcell
    have hrows : NeutralSourceRows l j c := by
      rcases hl with hl0|hl1
      · subst l
        rcases hneutral with hhold|hmove
        · have hbad : False := by
            simpa [hout,state,canHold] using hhold.2.1
          exact False.elim hbad
        · have hj4 : j=4 := by
            simpa [hout,state,tile] using hmove.1
          have hm : (4+c)%10=4+c := Nat.mod_eq_of_lt (by omega)
          have hc1 : c=1 := by
            rw [hj4] at hcell
            simp only [Nat.add_zero,Nat.reduceMod,hm] at hcell
            omega
          exact Or.inl ⟨rfl,hj4,hc1⟩
      · subst l
        rcases hneutral with hhold|hmove
        · have hj9 : j=9 := hhold.1
          have hc0 : c=0 := by
            rw [hj9] at hout
            omega
          exact Or.inr (Or.inr ⟨rfl,hj9,hc0⟩)
        · have hj4 : j=4 := by
            simpa [hout,state,tile] using hmove.1
          have hm : (4+c)%10=4+c := Nat.mod_eq_of_lt (by omega)
          have hc0 : c=0 := by
            rw [hj4] at hcell
            simp only [Nat.reduceAdd,Nat.reduceMod,hm] at hcell
            omega
          exact Or.inr (Or.inl ⟨rfl,hj4,hc0⟩)
    have hLimage :
        L=N152CarrySeparation.NeutralRunInverse.aligned N ((j+l)/10) 1 := by
      have he := congrArg (fun W : List Nat => W.tail) himage
      simpa only [aligned_cons,List.tail_cons] using he.symm
    have hNf : exitCarry N ((j+l)/10)=1 := by
      change exitCarry N ((j+l)/10)=1 at hJf
      exact hJf
    have hNne : N≠[] := by
      intro hnil
      have hLnil : L=[] := by
        simpa [hnil,N152CarrySeparation.NeutralRunInverse.aligned,digits] using hLimage
      simp only [hLnil,List.reverse_nil,exitCarry] at hLr
      exact ((by decide : (0:Nat)≠1) hLr)
    exact ⟨j,N,hN,hNne,rfl,hrows,hLimage,hNf⟩

end PhaseSixThirteenTwelveSixteenSources
open PhaseSixThirteenTwelveSixteenSources

theorem returning_phase0_seven_thirteen_twelve_sixteen_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (F7 : List Nat)
    (hrow7 : Q 7=8::13::12::F7) :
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
              ThreeOpeningSources a b m t p j (exitCarry N.reverse 1)) := by
  obtain ⟨U,a,A,b,B,v,C,u,D,x,E,q,G,y,F,hU,hUne,h7,hUr,hUf,h8,h8f,
    hA,hAne,h6word,hfront,hmap6,hfull6,h6f,h6r,
    hmap5,h5f,h5r,hB,hBne,h5word,hfront5,hBf,hrest,
    hC,hCne,h4word,hfront4,hmap4,hfull4,h4f,h4r,
    hmap3,h3f,h3r,hD,hDne,h3word,hfront3,hDf,hrest3,
    hE,hEne,h2word,hjoined,hDr,hmap2,hfull2,h2f,h2r,
    hG,hGne,h0word,hq,hF,hFne,h1word,hjoined0,hmap0,hfull0,
    hmap1,h1f,h1r,hFr,hFf,hFalign,h0f',h0r',h2r0,h2f0,
    hUword,hF7,m,G0,t,H,n,K,p,J,hG0,hH,hK,hJ,hKne,hJne,hF7ne,
    hAword,hBword,hGword,hHword,hm6,hn,hfronts,hsix,hHf,hJf,hGimage,
    hKimage,hpeel12,hnext,hkin,hGrev,hQ6,hQ5,hF7f,hFbound,hFbound15,hfourOpen,w,C1,r,D1,s,E1,
    hC1,hC1ne,hD1,hD1ne,hE1,hE1ne,hCword,hDword,hEword,
    hfour,hthree,htwo,h4rest,hC1map,h2rest,hD1f,hCf,hCr,hEf,hEr,hQ4,hQ3,hQ2⟩ :=
    returning_phase0_seven_thirteen_twelve_phase4_front Q h F7 hrow7

  have hsixteen :
      F7.headD 0=16 →
        n=6 ∧ ∃ L j N, bounded L ∧ L≠[] ∧ bounded N ∧ N≠[] ∧
          K=9::L ∧ J=j::N ∧ exitCarry L.reverse 0=1 ∧
          PhaseSixSevenComplete.phase6Residual L 9=F7.tail++[4] ∧
          exitCarry F7.tail.reverse 0=0 ∧ F7.tail≠[] ∧
          L=N152CarrySeparation.NeutralRunInverse.aligned
            N ((j+(p+t/10)/10)/10) 1 ∧
          exitCarry N ((j+(p+t/10)/10)/10)=1 ∧
          exitCarry J.reverse 1=0 ∧
          ThreeOpeningSources a b m t p j (exitCarry N.reverse 1) := by
    intro h16
    obtain ⟨hn6,L,hL,hLne,hKword,hLr,hLmap,hFtailr,hFtailne⟩ :=
      PhaseSixThirteenTwelveFourthPullback.phase6_six_fifteen_sixteen_reverse_zero
        K F7 n hK hF7 hn hnext h16
    have htwo :
        (a=7 ∧ b=3 ∧ m=6 ∧ t=3 ∧ p=3 ∧ exitCarry J.reverse 1=0) ∨
        (a=7 ∧ b=3 ∧ m=15 ∧ t=7 ∧ p=13 ∧ exitCarry J.reverse 1=0) := by
      rcases hfourOpen with
        ⟨ha,hb,hm,hn',ht,hp,hc⟩|⟨ha,hb,hm,hn',ht,hp,hc⟩|
        ⟨ha,hb,hm,hn',ht,hp,hc⟩|⟨ha,hb,hm,hn',ht,hp,hc⟩
      · exact Or.inl ⟨ha,hb,hm,ht,hp,hc⟩
      · exact False.elim ((by decide : (6:Nat)≠15) (hn6.symm.trans hn'))
      · exact Or.inr ⟨ha,hb,hm,ht,hp,hc⟩
      · exact False.elim ((by decide : (6:Nat)≠15) (hn6.symm.trans hn'))
    have hports :
        exitCarry J.reverse 1=0 ∧ ((p+t/10)/10=0 ∨ (p+t/10)/10=1) := by
      rcases htwo with ⟨_,_,_,ht,hp,hc⟩|⟨_,_,_,ht,hp,hc⟩
      · exact ⟨hc,Or.inl (by simp only [hp,ht,Nat.reduceDiv,Nat.reduceAdd])⟩
      · exact ⟨hc,Or.inr (by simp only [hp,ht,Nat.reduceDiv,Nat.reduceAdd])⟩
    have himage :
        N152CarrySeparation.NeutralRunInverse.aligned J ((p+t/10)/10) 1=9::L :=
      hKimage.symm.trans hKword
    obtain ⟨j,N,hN,hNne,hJword,hneutral,hLimage,hNf⟩ :=
      aligned_nine_with_zero_reverse_sources J L ((p+t/10)/10)
        hJ hports.2 hports.1 hJf himage hLr
    have hthree : ThreeOpeningSources a b m t p j (exitCarry N.reverse 1) := by
      rcases htwo with ⟨ha,hb,hm,ht,hp,hc⟩|⟨ha,hb,hm,ht,hp,hc⟩
      · have hneutral0 : NeutralSourceRows 0 j (exitCarry N.reverse 1) := by
          simpa only [hp,ht,Nat.reduceDiv,Nat.reduceAdd] using hneutral
        rcases hneutral0 with ⟨_,hj,hcN⟩|⟨hbad,_,_⟩|⟨hbad,_,_⟩
        · exact Or.inl ⟨ha,hb,hm,ht,hp,hj,hcN⟩
        · exact False.elim ((by decide : (0:Nat)≠1) hbad)
        · exact False.elim ((by decide : (0:Nat)≠1) hbad)
      · have hneutral1 : NeutralSourceRows 1 j (exitCarry N.reverse 1) := by
          simpa only [hp,ht,Nat.reduceDiv,Nat.reduceAdd] using hneutral
        rcases hneutral1 with ⟨hbad,_,_⟩|⟨_,hj,hcN⟩|⟨_,hj,hcN⟩
        · exact False.elim ((by decide : (1:Nat)≠0) hbad)
        · exact Or.inr (Or.inl ⟨ha,hb,hm,ht,hp,hj,hcN⟩)
        · exact Or.inr (Or.inr ⟨ha,hb,hm,ht,hp,hj,hcN⟩)
    exact ⟨hn6,L,j,N,hL,hLne,hN,hNne,hKword,hJword,hLr,hLmap,
      hFtailr,hFtailne,hLimage,hNf,hports.1,hthree⟩
  exact ⟨U,a,A,b,B,v,C,u,D,x,E,q,G,y,F,hU,hUne,h7,hUr,hUf,h8,h8f,
    hA,hAne,h6word,hfront,hmap6,hfull6,h6f,h6r,
    hmap5,h5f,h5r,hB,hBne,h5word,hfront5,hBf,hrest,
    hC,hCne,h4word,hfront4,hmap4,hfull4,h4f,h4r,
    hmap3,h3f,h3r,hD,hDne,h3word,hfront3,hDf,hrest3,
    hE,hEne,h2word,hjoined,hDr,hmap2,hfull2,h2f,h2r,
    hG,hGne,h0word,hq,hF,hFne,h1word,hjoined0,hmap0,hfull0,
    hmap1,h1f,h1r,hFr,hFf,hFalign,h0f',h0r',h2r0,h2f0,
    hUword,hF7,m,G0,t,H,n,K,p,J,hG0,hH,hK,hJ,hKne,hJne,hF7ne,
    hAword,hBword,hGword,hHword,hm6,hn,hfronts,hsix,hHf,hJf,hGimage,
    hKimage,hpeel12,hnext,hkin,hGrev,hQ6,hQ5,hF7f,hFbound,hFbound15,hfourOpen,w,C1,r,D1,s,E1,
    hC1,hC1ne,hD1,hD1ne,hE1,hE1ne,hCword,hDword,hEword,
    hfour,hthree,htwo,h4rest,hC1map,h2rest,hD1f,hCf,hCr,hEf,hEr,hQ4,hQ3,hQ2,hsixteen⟩

#print axioms PhaseSixThirteenTwelveSixteenSources.aligned_nine_with_zero_reverse_sources
#print axioms returning_phase0_seven_thirteen_twelve_sixteen_sources

end UniformCapLeftTailDynamics
