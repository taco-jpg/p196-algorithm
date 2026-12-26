import P196.UniformCapLeftTailDynamics.RootEightPhaseSixThirteenTwelveSixteenPeel

/-! Complete early phase4 restriction in the t3/p3 low sixteen opening.
Both true low quotients and the entire terminal10 image are retained.
The physical producer keeps every earlier phase3/2 word and actual port. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace OpeningSixteenThreeNextBound
open PhaseFourFiveComplete

macro "ffba_three_four_phase4_cons" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightOpeningThirteenTwelvePhaseFourPeel
    `UniformCapLeftTailDynamics.OpeningThirteenTwelvePhaseFourPeel.phase4_cons_stable))

abbrev ThreeFourPhaseFourTail (C N : List Nat) (w : Nat) : Prop :=
  ∃ k z T, bounded T ∧ T≠[] ∧ C=k::z::T ∧
    (k=2 ∨ k=11) ∧ (z=2 ∨ z=11) ∧
    (k+w/10)/10=k/10 ∧ (z+k/10)/10=z/10 ∧
    phase4Residual T z=N++[10] ∧
    exitCarry C (w/10)=exitCarry T (z/10) ∧
    exitCarry C.reverse 1=(k+(z+exitCarry T.reverse 1)/10)/10 ∧
    (z=11 → N.headD 0≤11)

private theorem offset_two_preimage
    (k c v d : Nat) (hk : k≤18) (hc : c≤1)
    (hd1 : 1≤d) (hd2 : d≤2) (hv : v=d ∨ v=d+9)
    (hcell : (k+v/10)%10+(v+(k+c)/10)%10=d+2) :
    k=2 ∨ k=11 := by
  have hq : (k+c)/10≤1 := by omega
  rcases hv with hveq|hveq
  · rw [hveq] at hcell
    have hlow : d/10=0 := by omega
    have hmod : (d+(k+c)/10)%10=d+(k+c)/10 :=
      Nat.mod_eq_of_lt (by omega)
    simp only [hlow,Nat.add_zero,hmod] at hcell
    exact ffba_opening_phase4_preimage k c 2 hk hc (by decide)
      (Or.inl (by omega))
  · rw [hveq] at hcell
    have hlow : (d+9)/10=1 := by omega
    have hmod : (d+9+(k+c)/10)%10=d-1+(k+c)/10 := by omega
    simp only [hlow,hmod] at hcell
    exact ffba_opening_phase4_preimage k c 2 hk hc (by decide)
      (Or.inr (by omega))

private theorem two_eleven_residual_head_upper
    (T : List Nat) (z : Nat) (hT : bounded T) (hz : z=2 ∨ z=11) :
    (phase4Residual T z).headD 0≤12 ∧
      (z=11 → (phase4Residual T z).headD 0≤11) := by
  cases T with
  | nil =>
    rcases hz with rfl|rfl <;> simp [phase4Residual,digits,exitCarry]
  | cons a A =>
    have hc : exitCarry (a::A).reverse 1≤1 :=
      exit_bound (a::A).reverse 1 (by decide)
        (fun x hx => hT x (List.mem_reverse.mp hx))
    have hdigit : (a+z/10)%10≤9 := by
      have hb := Nat.mod_lt (a+z/10) (by decide : 0<10)
      omega
    have hpad : (z+exitCarry (a::A).reverse 1)%10≤3 := by
      rcases hz with rfl|rfl <;> omega
    constructor
    · change (a+z/10)%10+(z+exitCarry (a::A).reverse 1)%10≤12
      omega
    · intro he
      have hpad11 : (z+exitCarry (a::A).reverse 1)%10≤2 := by
        rw [he]
        omega
      change (a+z/10)%10+(z+exitCarry (a::A).reverse 1)%10≤11
      omega

/-- Two complete phase4 cells retain the same terminal10 residual and
bound the following target head without a later-phase premise. -/
theorem phase4_three_four_complete_tail
    (C N : List Nat) (w : Nat) (hC : bounded C) (hw : w=1 ∨ w=10)
    (hfull : phase4Residual C w=(3::4::N)++[10]) :
    ThreeFourPhaseFourTail C N w ∧ N.headD 0≤12 := by
  cases C with
  | nil =>
    rcases hw with rfl|rfl <;> simp [phase4Residual,digits,exitCarry] at hfull
  | cons k C2 =>
    have hk18 : k≤18 := hC k List.mem_cons_self
    have hC2 : bounded C2 := by
      intro x hx
      exact hC x (List.mem_cons_of_mem k hx)
    have hc : exitCarry C2.reverse 1≤1 :=
      exit_bound C2.reverse 1 (by decide)
        (fun x hx => hC2 x (List.mem_reverse.mp hx))
    have hrev : exitCarry (k::C2).reverse 1=
        (k+exitCarry C2.reverse 1)/10 := by
      simp only [List.reverse_cons,exit_append,exitCarry]
    have hcell : (k+w/10)%10+(w+(k+exitCarry C2.reverse 1)/10)%10=3 := by
      have he := congrArg (fun W : List Nat => W.headD 0) hfull
      have he' : (phase4Residual (k::C2) w).headD 0=3 := by
        simpa only [List.cons_append,List.headD_cons] using he
      change (k+w/10)%10+(w+exitCarry (k::C2).reverse 1)%10=3 at he'
      simpa only [hrev] using he'
    have hk : k=2 ∨ k=11 :=
      offset_two_preimage k (exitCarry C2.reverse 1) w 1 hk18 hc
        (by decide) (by decide)
        (by simpa only [Nat.reduceAdd] using hw) hcell
    have hlow1 : (k+w/10)/10=k/10 := by
      rcases hw with rfl|rfl <;> rcases hk with rfl|rfl <;> decide
    have hraw := ffba_three_four_phase4_cons C2 k w hlow1
    have htwo : phase4Residual C2 k=(4::N)++[10] := by
      have he := congrArg List.tail hfull
      simpa only [hraw,List.cons_append,List.tail_cons] using he
    cases C2 with
    | nil =>
      rcases hk with rfl|rfl <;> simp [phase4Residual,digits,exitCarry] at htwo
    | cons z T =>
      have hz18 : z≤18 := hC2 z List.mem_cons_self
      have hT : bounded T := by
        intro x hx
        exact hC2 x (List.mem_cons_of_mem z hx)
      have hd : exitCarry T.reverse 1≤1 :=
        exit_bound T.reverse 1 (by decide)
          (fun x hx => hT x (List.mem_reverse.mp hx))
      have hrev2 : exitCarry (z::T).reverse 1=
          (z+exitCarry T.reverse 1)/10 := by
        simp only [List.reverse_cons,exit_append,exitCarry]
      have hcell2 : (z+k/10)%10+(k+(z+exitCarry T.reverse 1)/10)%10=4 := by
        have he := congrArg (fun W : List Nat => W.headD 0) htwo
        have he' : (phase4Residual (z::T) k).headD 0=4 := by
          simpa only [List.cons_append,List.headD_cons] using he
        change (z+k/10)%10+(k+exitCarry (z::T).reverse 1)%10=4 at he'
        simpa only [hrev2] using he'
      have hz : z=2 ∨ z=11 :=
        offset_two_preimage z (exitCarry T.reverse 1) k 2 hz18 hd
          (by decide) (by decide)
          (by simpa only [Nat.reduceAdd] using hk) hcell2
      have hlow2 : (z+k/10)/10=z/10 := by
        rcases hk with rfl|rfl <;> rcases hz with rfl|rfl <;> decide
      have hraw2 := ffba_three_four_phase4_cons T z k hlow2
      have hrest : phase4Residual T z=N++[10] := by
        have he := congrArg List.tail htwo
        simpa only [hraw2,List.cons_append,List.tail_cons] using he
      have hTne : T≠[] := by
        intro hnil
        have he := congrArg (fun W : List Nat => W.getLastD 0) hrest
        rw [hnil] at he
        rcases hz with rfl|rfl <;>
          simp [phase4Residual,digits,exitCarry,List.getLastD_concat] at he
      have hb := two_eleven_residual_head_upper T z hT hz
      have hNbound : N.headD 0≤12 ∧ (z=11 → N.headD 0≤11) := by
        rw [hrest] at hb
        cases N with
        | nil => simp
        | cons a A =>
          simpa only [List.cons_append,List.headD_cons] using hb
      have hf : exitCarry (k::z::T) (w/10)=exitCarry T (z/10) := by
        simp only [exitCarry,hlow1,hlow2]
      have hr : exitCarry (k::z::T).reverse 1=
          (k+(z+exitCarry T.reverse 1)/10)/10 := by
        simp only [List.reverse_cons,exit_append,exitCarry]
      exact ⟨⟨k,z,T,hT,hTne,rfl,hk,hz,hlow1,hlow2,hrest,hf,hr,hNbound.2⟩,
        hNbound.1⟩

end OpeningSixteenThreeNextBound

open PhaseSixThirteenTwelveSixteenSources

/-- Keep the entire same opening witness and constrain the low sixteen arm. -/
theorem returning_phase0_seven_thirteen_twelve_sixteen_three_next_bound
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
          (F7.headD 0=16 → t=3 →
            ∃ L N, bounded L ∧ L≠[] ∧ bounded N ∧ N≠[] ∧
              K=9::L ∧ J=4::N ∧ exitCarry L.reverse 0=1 ∧
              PhaseSixSevenComplete.phase6Residual L 9=F7.tail++[4] ∧
              exitCarry F7.tail.reverse 0=0 ∧ F7.tail≠[] ∧
              L=N152CarrySeparation.NeutralRunInverse.aligned N 0 1 ∧
              exitCarry N 0=1 ∧ exitCarry N.reverse 1=1 ∧
              OpeningSixteenThreeNextBound.ThreeFourPhaseFourTail C1 N w ∧
              N.headD 0≤12) := by
  obtain ⟨U,a,A,b,B,v,C,u,D,x,E,q,G,y,
    F,hU,hUne,h7,hUr,hUf,h8,h8f,hA,hAne,h6word,hfront,hmap6,hfull6,
    h6f,h6r,hmap5,h5f,h5r,hB,hBne,h5word,hfront5,hBf,hrest,hC,hCne,h4word,
    hfront4,hmap4,hfull4,h4f,h4r,hmap3,h3f,h3r,hD,hDne,h3word,hfront3,hDf,hrest3,
    hE,hEne,h2word,hjoined,hDr,hmap2,hfull2,h2f,h2r,hG,hGne,h0word,hq,hF,
    hFne,h1word,hjoined0,hmap0,hfull0,hmap1,h1f,h1r,hFr,hFf,hFalign,h0f',h0r',h2r0,
    h2f0,hUword,hF7,m,G0,t,H,n,K,p,J,hG0,hH,hK,
    hJ,hKne,hJne,hF7ne,hAword,hBword,hGword,hHword,hm6,hn,hfronts,hsix,hHf,hJf,
    hGimage,hKimage,hpeel12,hnext,hkin,hGrev,hQ6,hQ5,hF7f,hFbound,hFbound15,hfourOpen,w,C1,
    r,D1,s,E1,hC1,hC1ne,hD1,hD1ne,hE1,hE1ne,hCword,hDword,hEword,hfour,
    hthree,htwo,h4rest,hC1map,h2rest,hD1f,hCf,hCr,hEf,hEr,hQ4,hQ3,hQ2,hsixteen,
    hseven,hsixteen_two⟩ :=
    returning_phase0_seven_thirteen_twelve_sixteen_two_sources Q h F7 hrow7

  have hthree_next :
      F7.headD 0=16 → t=3 →
        ∃ L N, bounded L ∧ L≠[] ∧ bounded N ∧ N≠[] ∧
          K=9::L ∧ J=4::N ∧ exitCarry L.reverse 0=1 ∧
          PhaseSixSevenComplete.phase6Residual L 9=F7.tail++[4] ∧
          exitCarry F7.tail.reverse 0=0 ∧ F7.tail≠[] ∧
          L=N152CarrySeparation.NeutralRunInverse.aligned N 0 1 ∧
          exitCarry N 0=1 ∧ exitCarry N.reverse 1=1 ∧
          OpeningSixteenThreeNextBound.ThreeFourPhaseFourTail C1 N w ∧
          N.headD 0≤12 := by
    intro h16 ht
    obtain ⟨hn6,L,j,N,hL,hLne,hN,hNne,hKword,hJword,hLr,hLmap,
      hFtailr,hFtailne,hLimage,hNf,hJr,htwoRows⟩ := hsixteen_two h16
    have hdata : p=3 ∧ j=4 ∧ exitCarry N.reverse 1=1 := by
      rcases htwoRows with
        ⟨ha7,hb3,hm6,ht3,hp3,hj4,hc1⟩|⟨ha7,hb3,hm15,ht7,hp13,hj9,hc0⟩
      · exact ⟨hp3,hj4,hc1⟩
      · omega
    have hw : w=1 ∨ w=10 := by
      rcases hfour with ⟨hv2,ht3,hw⟩|⟨hv2,ht7,hw⟩|⟨hv6,ht13,hw⟩
      · exact hw
      · omega
      · omega
    have hJ4 : J=4::N := by
      simpa only [hdata.2.1] using hJword
    have h4 : PhaseFourFiveComplete.phase4Residual C1 w=(3::4::N)++[10] := by
      simpa only [hdata.1,hJ4] using h4rest
    have hbound := OpeningSixteenThreeNextBound.phase4_three_four_complete_tail
      C1 N w hC1 hw h4
    have hL01 : L=N152CarrySeparation.NeutralRunInverse.aligned N 0 1 := by
      simpa only [hdata.2.1,hdata.1,ht,Nat.reduceDiv,Nat.reduceAdd] using hLimage
    have hN0 : exitCarry N 0=1 := by
      simpa only [hdata.2.1,hdata.1,ht,Nat.reduceDiv,Nat.reduceAdd] using hNf
    exact ⟨L,N,hL,hLne,hN,hNne,hKword,hJ4,hLr,hLmap,hFtailr,hFtailne,
      hL01,hN0,hdata.2.2,hbound.1,hbound.2⟩
  exact ⟨U,a,A,b,B,v,C,u,D,x,E,q,G,y,
    F,hU,hUne,h7,hUr,hUf,h8,h8f,hA,hAne,h6word,hfront,hmap6,hfull6,
    h6f,h6r,hmap5,h5f,h5r,hB,hBne,h5word,hfront5,hBf,hrest,hC,hCne,h4word,
    hfront4,hmap4,hfull4,h4f,h4r,hmap3,h3f,h3r,hD,hDne,h3word,hfront3,hDf,hrest3,
    hE,hEne,h2word,hjoined,hDr,hmap2,hfull2,h2f,h2r,hG,hGne,h0word,hq,hF,
    hFne,h1word,hjoined0,hmap0,hfull0,hmap1,h1f,h1r,hFr,hFf,hFalign,h0f',h0r',h2r0,
    h2f0,hUword,hF7,m,G0,t,H,n,K,p,J,hG0,hH,hK,
    hJ,hKne,hJne,hF7ne,hAword,hBword,hGword,hHword,hm6,hn,hfronts,hsix,hHf,hJf,
    hGimage,hKimage,hpeel12,hnext,hkin,hGrev,hQ6,hQ5,hF7f,hFbound,hFbound15,hfourOpen,w,C1,
    r,D1,s,E1,hC1,hC1ne,hD1,hD1ne,hE1,hE1ne,hCword,hDword,hEword,hfour,
    hthree,htwo,h4rest,hC1map,h2rest,hD1f,hCf,hCr,hEf,hEr,hQ4,hQ3,hQ2,hsixteen,
    hseven,hsixteen_two,hthree_next⟩

#print axioms OpeningSixteenThreeNextBound.phase4_three_four_complete_tail
#print axioms returning_phase0_seven_thirteen_twelve_sixteen_three_next_bound
end UniformCapLeftTailDynamics
