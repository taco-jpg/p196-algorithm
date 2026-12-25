import P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveSixteenNextHead
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixThirteenTwelveSixteenPeel

/-! Correlate the actual early source N with the late sixteen next-head
restriction. The complete phase6 residual and terminal4 remain explicit. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseSixThirteenTwelveSixteenSources
open PhaseSixSevenComplete ThirteenTwelveSixteenNextHead
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace ThirteenTwelveSixteenEarlyNext

abbrev EarlyPorts (i r : Nat) : Prop :=
  (i=0 ∧ r=1) ∨ (i=1 ∧ r=0)

abbrev NineSourceRows (i r n c b h : Nat) : Prop :=
  (i=0 ∧ r=1 ∧ n=16 ∧ c=0 ∧ b=12 ∧ h=2) ∨
  (i=0 ∧ r=1 ∧ n=16 ∧ c=1 ∧ b=13 ∧ h=3) ∨
  (i=0 ∧ r=1 ∧ n=18 ∧ c=0 ∧ b=16 ∧ h=6) ∨
  (i=0 ∧ r=1 ∧ n=18 ∧ c=1 ∧ b=17 ∧ h=7) ∨
  (i=1 ∧ r=0 ∧ n=5 ∧ c=1 ∧ b=12 ∧ h=2) ∨
  (i=1 ∧ r=0 ∧ n=6 ∧ c=0 ∧ b=13 ∧ h=3) ∨
  (i=1 ∧ r=0 ∧ n=7 ∧ c=1 ∧ b=16 ∧ h=6) ∨
  (i=1 ∧ r=0 ∧ n=8 ∧ c=0 ∧ b=17 ∧ h=7) ∨
  (i=1 ∧ r=0 ∧ n=8 ∧ c=1 ∧ b=18 ∧ h=8)

private theorem scalar_source_rows (n c i r b h : Nat)
    (hn : n≤18) (hc : c≤1) (hports : EarlyPorts i r)
    (hr : r=(n+c)/10) (hb : b=(n+i)%10+(n+c)%10)
    (hb9 : 9≤b) (hh : h=b%10) (hset : NextHeadSet h) :
    NineSourceRows i r n c b h := by
  have hi : i≤1 := by
    rcases hports with ⟨hi,hr⟩|⟨hi,hr⟩ <;> omega
  have hf : ∀ n : Fin 19, ∀ c i : Fin 2,
      EarlyPorts i.val ((n.val+c.val)/10) →
      9≤(n.val+i.val)%10+(n.val+c.val)%10 →
      NextHeadSet (((n.val+i.val)%10+(n.val+c.val)%10)%10) →
      NineSourceRows i.val ((n.val+c.val)/10) n.val c.val
        ((n.val+i.val)%10+(n.val+c.val)%10)
        (((n.val+i.val)%10+(n.val+c.val)%10)%10) := by
    decide +kernel
  subst r
  subst b
  subst h
  exact hf ⟨n,by omega⟩ ⟨c,by omega⟩ ⟨i,by omega⟩ hports hb9 hset

/-- The actual complete residual identifies H.head with L.head modulo10.
The same aligned N and its actual reverse carry give nine correlated rows. -/
theorem phase6_next_source_rows
    (L N H : List Nat) (i : Nat) (hL : bounded L) (hN : bounded N)
    (hHne : H≠[]) (hLr : exitCarry L.reverse 0=1)
    (hfull : phase6Residual L 9=H++[4])
    (himage : L=N152CarrySeparation.NeutralRunInverse.aligned N i 1)
    (hports : EarlyPorts i (exitCarry N.reverse 1))
    (hset : NextHeadSet (H.headD 0)) :
    NineSourceRows i (exitCarry N.reverse 1) (N.headD 0)
      (exitCarry N.tail.reverse 1) (L.headD 0) (H.headD 0) := by
  cases L with
  | nil => simp only [List.reverse_nil,exitCarry] at hLr
  | cons b P =>
    have hP : bounded P := by
      intro x hx
      exact hL x (List.mem_cons_of_mem b hx)
    have hq : exitCarry P.reverse 0≤1 :=
      exit_bound P.reverse 0 (by decide)
        (fun x hx => hP x (List.mem_reverse.mp hx))
    have hrev : (b+exitCarry P.reverse 0)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hLr
    have hb9 : 9≤b := by omega
    cases N with
    | nil => simp [N152CarrySeparation.NeutralRunInverse.aligned,digits] at himage
    | cons n M =>
      have hn : n≤18 := hN n List.mem_cons_self
      have hM : bounded M := by
        intro x hx
        exact hN x (List.mem_cons_of_mem n hx)
      let c := exitCarry M.reverse 1
      have hc : c≤1 := exit_bound M.reverse 1 (by decide)
        (fun x hx => hM x (List.mem_reverse.mp hx))
      have hr : exitCarry (n::M).reverse 1=(n+c)/10 := by
        simp only [List.reverse_cons,exit_append,exitCarry,c]
      have hb : b=(n+i)%10+(n+c)%10 := by
        have he := congrArg (fun W : List Nat => W.headD 0) himage
        simpa only [aligned_cons,List.headD_cons,c] using he
      cases H with
      | nil => exact False.elim (hHne rfl)
      | cons h T =>
        have hh : h=b%10 := by
          have he := congrArg (fun W : List Nat => W.headD 0) hfull
          simpa only [phase6Residual,digits,List.cons_append,
            List.zipWith_cons_cons,List.headD_cons,hLr,
            Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] using he.symm
        have hset' : NextHeadSet h := by
          simpa only [List.headD_cons] using hset
        have hrows := scalar_source_rows n c i (exitCarry (n::M).reverse 1) b h
          hn hc hports hr hb hb9 hh hset'
        simpa only [List.headD_cons,List.tail_cons,c] using hrows

end ThirteenTwelveSixteenEarlyNext

private theorem original_sixteen_next_head_set
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14])
    (V B : List Nat) (htrace : PhaseTenTwelveOneTwoFourTrace Q V B)
    (F7 : List Nat) (hrow7 : Q 7=8::13::12::F7)
    (h16 : F7.headD 0=16) : NextHeadSet (F7.tail.headD 0) := by
  obtain ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,
    hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,
    p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,
    hU,hUne,h7word,hUr,hUf,h8fromU,h8f,
    hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour,hset,hFset,hlinked,hlate,hcorrelation,hBsecond,hsixteen⟩ :=
    returning_phase10_twelve_one_sixteen_next_head Q h R z hz hrow10 V B htrace
  have hid : F=F7 := by
    have he := congrArg (fun W : List Nat => W.tail.tail.tail)
      (h7word.symm.trans hrow7)
    simpa only [hUword,List.tail_cons] using he
  have hF16 : F.headD 0=16 := by
    simpa only [hid] using h16
  have hnext := hsixteen hF16
  simpa only [hid] using hnext.2.2.2.1

theorem returning_phase10_twelve_one_sixteen_earlier_next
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
                (L.headD 0) (F7.tail.headD 0)) := by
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
    hfour,hthree,htwo,h4rest,hC1map,h2rest,hD1f,hCf,hCr,hEf,hEr,hQ4,hQ3,hQ2,hsixteen,hseven,hsixteen_two⟩ :=
    returning_phase0_seven_thirteen_twelve_sixteen_two_sources Q h F7 hrow7
  have hsixteen_next : (F7.headD 0=16 →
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
                (L.headD 0) (F7.tail.headD 0)) := by
    intro h16
    obtain ⟨hn6,L,j,N,hL,hLne,hN,hNne,hKword,hJword,hLr,hLmap,
      hFtailr,hFtailne,hLimage,hNf,hJr,htwo⟩ := hsixteen_two h16
    have hheadset := original_sixteen_next_head_set
      Q h R z hz hrow10 V B12 htrace F7 hrow7 h16
    have hports : ThirteenTwelveSixteenEarlyNext.EarlyPorts
        ((j+(p+t/10)/10)/10) (exitCarry N.reverse 1) := by
      rcases htwo with hlo|hhi
      · obtain ⟨ha,hb,hm,ht,hp,hj,hc⟩ := hlo
        refine Or.inl ⟨?_,hc⟩
        simp only [ht,hp,hj,Nat.reduceDiv,Nat.reduceAdd]
      · obtain ⟨ha,hb,hm,ht,hp,hj,hc⟩ := hhi
        refine Or.inr ⟨?_,hc⟩
        simp only [ht,hp,hj,Nat.reduceDiv,Nat.reduceAdd]
    have hnew := ThirteenTwelveSixteenEarlyNext.phase6_next_source_rows
      L N F7.tail ((j+(p+t/10)/10)/10) hL hN hFtailne hLr
      hLmap hLimage hports hheadset
    exact ⟨hn6,L,j,N,hL,hLne,hN,hNne,hKword,hJword,hLr,hLmap,
      hFtailr,hFtailne,hLimage,hNf,hJr,htwo,hnew⟩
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
    hfour,hthree,htwo,h4rest,hC1map,h2rest,hD1f,hCf,hCr,hEf,hEr,hQ4,hQ3,hQ2,hsixteen,hseven,hsixteen_two,hsixteen_next⟩

#print axioms ThirteenTwelveSixteenEarlyNext.phase6_next_source_rows
#print axioms returning_phase10_twelve_one_sixteen_earlier_next
end UniformCapLeftTailDynamics
