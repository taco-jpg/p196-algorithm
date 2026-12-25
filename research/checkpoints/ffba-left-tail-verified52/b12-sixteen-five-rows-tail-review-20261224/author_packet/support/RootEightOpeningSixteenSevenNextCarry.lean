import P196.UniformCapLeftTailDynamics.RootEightOpeningSixteenHighPhaseFourRows

/-! The surviving F-next-head7 arm has reverse carry1 on its actual
following suffix. The complete early phase4 and phase6 maps identify
that same suffix, and the late producer then fixes the original D.second11. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseSixThirteenTwelveSixteenSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace OpeningSixteenSevenNextCarry
open PhaseFourFiveComplete PhaseSixSevenComplete OpeningSixteenHighPhaseFourRows

private theorem phase4_seven_sixteen_head_lower
    (C : List Nat) (c : Nat) (hC : bounded C) (hc : c=7 ∨ c=16) :
    6≤(phase4Residual C c).headD 0 := by
  cases C with
  | nil =>
    rcases hc with rfl|rfl <;> simp [phase4Residual,digits,exitCarry]
  | cons a T =>
    have hr : exitCarry (a::T).reverse 1≤1 :=
      exit_bound (a::T).reverse 1 (by decide)
        (fun x hx => hC x (List.mem_reverse.mp hx))
    have hpad : 6≤(c+exitCarry (a::T).reverse 1)%10 := by
      rcases hc with rfl|rfl <;> omega
    change 6≤(a+c/10)%10+(c+exitCarry (a::T).reverse 1)%10
    omega

private theorem aligned_six_to_nine_head
    (M : List Nat) (hM : bounded M) (hMr : exitCarry M.reverse 1=0)
    (hm : 6≤M.headD 0) :
    12≤(N152CarrySeparation.NeutralRunInverse.aligned M 0 1).headD 0 ∧
      (N152CarrySeparation.NeutralRunInverse.aligned M 0 1).headD 0≤18 := by
  cases M with
  | nil => simp at hm
  | cons m P =>
    have hP : bounded P := by
      intro x hx
      exact hM x (List.mem_cons_of_mem m hx)
    let r := exitCarry P.reverse 1
    have hr : r≤1 := exit_bound P.reverse 1 (by decide)
      (fun x hx => hP x (List.mem_reverse.mp hx))
    have hcarry : (m+r)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,r] using hMr
    have hm6 : 6≤m := by simpa only [List.headD_cons] using hm
    have hm9 : m+r<10 := by omega
    have hmod : m%10=m := Nat.mod_eq_of_lt (by omega)
    have hmodr : (m+r)%10=m+r := Nat.mod_eq_of_lt hm9
    have hhead : (N152CarrySeparation.NeutralRunInverse.aligned (m::P) 0 1).headD 0=
        m+(m+r) := by
      simp only [aligned_cons,List.headD_cons,Nat.add_zero,r,hmod,hmodr]
    simp only [hhead]
    constructor <;> omega

private theorem phase6_seventeen_tail_reverse_one
    (V O : List Nat) (hV : bounded V) (hO : bounded O)
    (hv : 12≤V.headD 0 ∧ V.headD 0≤18)
    (hmap : phase6Residual V 17=O++[4]) :
    exitCarry O.reverse 0=1 := by
  have htarget : 10≤(O++[4]).headD 0 := by
    rw [← hmap]
    cases V with
    | nil => simp at hv
    | cons v W =>
      have hv12 : 12≤v := by simpa only [List.headD_cons] using hv.1
      have hv18 : v≤18 := by simpa only [List.headD_cons] using hv.2
      have hr : exitCarry (v::W).reverse 0≤1 :=
        exit_bound (v::W).reverse 0 (by decide)
          (fun x hx => hV x (List.mem_reverse.mp hx))
      have hpad : (17+exitCarry (v::W).reverse 0)%10=
          7+exitCarry (v::W).reverse 0 := by omega
      have hmod : (v+1)%10+9=v := by omega
      change 10≤(v+1)%10+(17+exitCarry (v::W).reverse 0)%10
      rw [hpad]
      omega
  cases O with
  | nil => simp at htarget
  | cons o Z =>
    have ho10 : 10≤o := by
      simpa only [List.cons_append,List.headD_cons] using htarget
    have ho18 : o≤18 := hO o List.mem_cons_self
    have hZ : bounded Z := by
      intro x hx
      exact hO x (List.mem_cons_of_mem o hx)
    have hz : exitCarry Z.reverse 0≤1 :=
      exit_bound Z.reverse 0 (by decide)
        (fun x hx => hZ x (List.mem_reverse.mp hx))
    have hout : (o+exitCarry Z.reverse 0)/10=1 := by omega
    simpa only [List.reverse_cons,exit_append,exitCarry] using hout

private theorem source_seven_ports
    (n c b v : Nat)
    (hrows : ThirteenTwelveSixteenEarlyNext.NineSourceRows 1 0 n c b v)
    (hv : v=7) : n=8 ∧ c=0 := by
  rcases hrows with hh|hh|hh|hh|hh|hh|hh|hh|hh
  all_goals rcases hh with ⟨hi,hr,hn,hc,hb,hv⟩
  all_goals constructor <;> omega

private theorem source_eight_phase4_heads
    (n c d r : Nat) (hrows : SevenHighRows n c d r) (hn : n=8) :
    c=7 ∨ c=16 := by
  rcases hrows with hh|hh|hh|hh|hh|hh|hh
  all_goals rcases hh with ⟨hn,hc,hd,hr⟩
  all_goals omega

private theorem late_seven_one_eleven
    (h c g k j : Nat)
    (hrows : ThirteenTwelveSixteenNextHead.NineNextRows h c g k j)
    (hh : h=7) (hc : c=1) : j=11 := by
  rcases hrows with hs|hs|hs|hs|hs|hs|hs|hs|hs
  all_goals rcases hs with ⟨hh,hc,hg,hk,hj⟩
  all_goals omega

/-- At the actual high source8/carry0 row, the complete phase4 residual
forces the next N head into6..9. The same phase6 residual consequently
has a next target head at least10 and reverse outlet1. -/
theorem eight_opening_phase6_seven_next_carry_one
    (C N L H : List Nat)
    (hC : bounded C) (hN : bounded N) (hL : bounded L) (hH : bounded H)
    (hc : C.headD 0=7 ∨ C.headD 0=16) (hn : N.headD 0=8)
    (hNr : exitCarry N.tail.reverse 1=0)
    (hfour : phase4Residual C 10=N++[10])
    (hLimage : L=N152CarrySeparation.NeutralRunInverse.aligned N 1 1)
    (hLr : exitCarry L.reverse 0=1)
    (hsix : phase6Residual L 9=H++[4]) :
    H.headD 0=7 ∧ exitCarry H.tail.reverse 0=1 := by
  cases N with
  | nil => simp at hn
  | cons n M =>
    have hn8 : n=8 := by simpa only [List.headD_cons] using hn
    subst n
    have hM : bounded M := by
      intro x hx
      exact hN x (List.mem_cons_of_mem 8 hx)
    have hMr : exitCarry M.reverse 1=0 := by
      simpa only [List.tail_cons] using hNr
    have hMne : M≠[] := by
      intro hempty
      simp [hempty,exitCarry] at hMr
    cases C with
    | nil => simp at hc
    | cons c W =>
      have hc716 : c=7 ∨ c=16 := by simpa only [List.headD_cons] using hc
      have hW : bounded W := by
        intro x hx
        exact hC x (List.mem_cons_of_mem c hx)
      have hstable : (c+10/10)/10=c/10 := by
        rcases hc716 with rfl|rfl <;> decide
      have hraw4 := ffba_sixteen_high_phase4_cons W c 10 hstable
      have hWmap : phase4Residual W c=M++[10] := by
        have hh := congrArg List.tail hfour
        simpa only [hraw4,List.cons_append,List.tail_cons] using hh
      have hm6 : 6≤M.headD 0 := by
        have hh := phase4_seven_sixteen_head_lower W c hW hc716
        rw [hWmap] at hh
        cases M with
        | nil => exact False.elim (hMne rfl)
        | cons m P =>
          simpa only [List.cons_append,List.headD_cons] using hh
      let V := N152CarrySeparation.NeutralRunInverse.aligned M 0 1
      have hVheads : 12≤V.headD 0 ∧ V.headD 0≤18 :=
        aligned_six_to_nine_head M hM hMr hm6
      have hLword : L=17::V := by
        simpa only [aligned_cons,hMr,Nat.reduceAdd,Nat.reduceDiv,
          Nat.reduceMod,V] using hLimage
      have hV : bounded V := by
        intro x hx
        apply hL x
        rw [hLword]
        exact List.mem_cons_of_mem 17 hx
      have hrev : exitCarry (17::V).reverse 0=1 := by
        simpa only [hLword] using hLr
      have hhi : (digits (17::V).reverse 0).reverse=
          (17+exitCarry V.reverse 0)%10::(digits V.reverse 0).reverse := by
        simp only [List.reverse_cons,digits_append,digits,List.reverse_append,
          List.reverse_nil,List.nil_append,List.singleton_append]
      have hraw6 : phase6Residual (17::V) 9=7::phase6Residual V 17 := by
        simp only [phase6Residual,hrev,hhi,digits,exitCarry,List.cons_append,
          List.zipWith_cons_cons,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
          Nat.add_zero]
      have hfull : 7::phase6Residual V 17=H++[4] := by
        simpa only [hLword,hraw6] using hsix
      cases H with
      | nil =>
        have hh := congrArg (fun S : List Nat => S.headD 0) hfull
        simp at hh
      | cons h O =>
        have hh7 : h=7 := by
          have hh := congrArg (fun S : List Nat => S.headD 0) hfull
          simpa only [List.cons_append,List.headD_cons] using hh.symm
        have hO : bounded O := by
          intro x hx
          exact hH x (List.mem_cons_of_mem h hx)
        have hOmap : phase6Residual V 17=O++[4] := by
          have hh := congrArg List.tail hfull
          simpa only [List.cons_append,List.tail_cons] using hh
        have hOr := phase6_seventeen_tail_reverse_one V O hV hO hVheads hOmap
        exact ⟨hh7,hOr⟩

end OpeningSixteenSevenNextCarry

private theorem original_sixteen_seven_phase9_fourth_eleven
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14])
    (V B : List Nat) (htrace : PhaseTenTwelveOneTwoFourTrace Q V B)
    (F7 : List Nat) (hrow7 : Q 7=8::13::12::F7)
    (h16 : F7.headD 0=16) (hseven : F7.tail.headD 0=7)
    (hcarry : exitCarry F7.tail.tail.reverse 0=1) :
    (Q 9).tail.tail.tail.headD 0=11 := by
  obtain ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,
    hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,
    p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,
    hU,hUne,h7word,hUr,hUf,h8fromU,h8f,
    hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour,hset,hFset,
    hlinked,hlate,hcorrelation,hBsecond,hsixteen⟩ :=
    returning_phase10_twelve_one_sixteen_next_head
      Q h R z hz hrow10 V B htrace
  have hid : F=F7 := by
    have hh := congrArg (fun S : List Nat => S.tail.tail.tail)
      (h7word.symm.trans hrow7)
    simpa only [hUword,List.tail_cons] using hh
  have hf16 : F.headD 0=16 := by simpa only [hid] using h16
  have hf7 : F.tail.headD 0=7 := by simpa only [hid] using hseven
  have hfc : exitCarry F.tail.tail.reverse 0=1 := by
    simpa only [hid] using hcarry
  obtain ⟨hFtailne,hDten,hDtailne,hnext,hrows,hDcarry⟩ := hsixteen hf16
  have hd11 : D.tail.headD 0=11 :=
    OpeningSixteenSevenNextCarry.late_seven_one_eleven
      (F.tail.headD 0) (exitCarry F.tail.tail.reverse 0)
      (E.tail.headD 0) (exitCarry E.tail.reverse 0) (D.tail.headD 0)
      hrows hf7 hfc
  simpa only [hDid] using hd11

theorem returning_phase10_twelve_one_sixteen_seven_next_carry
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
          (F7.headD 0=16 → t=7 ∧ m=15 ∧ p=13) ∧
          (F7.headD 0=16 → ∃ L N, bounded L ∧ L≠[] ∧ bounded N ∧ N≠[] ∧
            K=9::L ∧ J=9::N ∧ exitCarry L.reverse 0=1 ∧
            PhaseSixSevenComplete.phase6Residual L 9=F7.tail++[4] ∧
            exitCarry F7.tail.reverse 0=0 ∧ F7.tail≠[] ∧
            L=N152CarrySeparation.NeutralRunInverse.aligned N 1 1 ∧
            exitCarry N 1=1 ∧ exitCarry N.reverse 1=0 ∧
            ThirteenTwelveSixteenEarlyNext.NineSourceRows
              1 0 (N.headD 0) (exitCarry N.tail.reverse 1)
              (L.headD 0) (F7.tail.headD 0) ∧
            OpeningSixteenHighPhaseFour.HighPhaseFourPeel C1 D1 E1 J N w s) ∧
          (F7.headD 0=16 → ∃ L N, bounded L ∧ L≠[] ∧ bounded N ∧ N≠[] ∧
            K=9::L ∧ J=9::N ∧ exitCarry L.reverse 0=1 ∧
            PhaseSixSevenComplete.phase6Residual L 9=F7.tail++[4] ∧
            exitCarry F7.tail.reverse 0=0 ∧ F7.tail≠[] ∧
            L=N152CarrySeparation.NeutralRunInverse.aligned N 1 1 ∧
            exitCarry N 1=1 ∧ exitCarry N.reverse 1=0 ∧
            ThirteenTwelveSixteenEarlyNext.NineSourceRows
              1 0 (N.headD 0) (exitCarry N.tail.reverse 1)
              (L.headD 0) (F7.tail.headD 0) ∧
            OpeningSixteenHighPhaseFourRows.HighPhaseFourSevenRows C1 D1 E1 J N w s) ∧
          (F7.headD 0=16 → F7.tail.headD 0=7 →
            exitCarry F7.tail.tail.reverse 0=1 ∧
              (Q 9).tail.tail.tail.headD 0=11) := by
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
    hsixteen_next,hhigh,hhigh_peel,hhigh_rows⟩ :=
    returning_phase10_twelve_one_sixteen_high_phase4_rows
      Q h F7 hrow7 R z hz hrow10 V B12 htrace
  have hF7tail : bounded F7.tail := by
    intro x hx
    cases F7 with
    | nil => simp at hx
    | cons f P => exact hF7 x (List.mem_cons_of_mem f hx)
  have hnext_carry : (F7.headD 0=16 → F7.tail.headD 0=7 →
            exitCarry F7.tail.tail.reverse 0=1 ∧
              (Q 9).tail.tail.tail.headD 0=11) := by
    intro h16 hf7
    obtain ⟨L,N,hL,hLne,hN,hNne,hKword,hJword,hLr,hLmap,hFtailr,hFtailne,
      hLimage,hNf,hNr,hrows,hpeel⟩ := hhigh_rows h16
    have hNports : N.headD 0=8 ∧ exitCarry N.tail.reverse 1=0 :=
      OpeningSixteenSevenNextCarry.source_seven_ports
        (N.headD 0) (exitCarry N.tail.reverse 1)
        (L.headD 0) (F7.tail.headD 0) hrows hf7
    obtain ⟨hJ9,hw5,hs,C2,D2,k,E2,hC2,hC2ne,hD2,hD2ne,hE2,hE2ne,
      hC1word,hD1word,hE1word,hk,hmap4,hmap3,hmap2,hD2r,hD2f,htail⟩ := hpeel
    obtain ⟨C3,D3,e,E3,hC3,hC3ne,hD3,hD3ne,hE3,hE3ne,
      hC2word,hD2word,hE2word,he,hmap4tail,hmap3tail,hmap2tail,
      hD3r,hD3f,hC2f,hC2r,hlow,hE2f,hE2r,hsevenrows⟩ := htail
    have hCheads : C3.headD 0=7 ∨ C3.headD 0=16 :=
      OpeningSixteenSevenNextCarry.source_eight_phase4_heads
        (N.headD 0) (C3.headD 0) (D3.headD 0)
        (exitCarry D3.tail.reverse 1) hsevenrows hNports.1
    obtain ⟨hseven,hcarry1⟩ :=
      OpeningSixteenSevenNextCarry.eight_opening_phase6_seven_next_carry_one
        C3 N L F7.tail hC3 hN hL hF7tail hCheads hNports.1 hNports.2
        hmap4tail hLimage hLr hLmap
    have hlate := original_sixteen_seven_phase9_fourth_eleven
      Q h R z hz hrow10 V B12 htrace F7 hrow7 h16 hseven hcarry1
    exact ⟨hcarry1,hlate⟩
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
    hsixteen_next,hhigh,hhigh_peel,hhigh_rows,hnext_carry⟩

#print axioms OpeningSixteenSevenNextCarry.eight_opening_phase6_seven_next_carry_one
#print axioms returning_phase10_twelve_one_sixteen_seven_next_carry
end UniformCapLeftTailDynamics
