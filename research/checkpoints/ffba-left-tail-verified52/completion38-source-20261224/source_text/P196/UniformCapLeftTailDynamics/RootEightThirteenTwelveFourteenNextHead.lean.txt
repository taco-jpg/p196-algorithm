import P196.UniformCapLeftTailDynamics.RootEightOpeningThirteenTwelveFourteenSevenFront
import P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveFourteenLateReverse

namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTenNineElevenSource PhaseTwelvePrefix PhaseEightSixteenPrefix
open PhaseNineTwoCellSource PhaseSevenTwelveOneSource PhaseSixSevenComplete
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace ThirteenTwelveFourteenNextHead

macro "ffba_fourteen_next_source_head" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightOpeningThirteenTwelveFourteenPeel
    `UniformCapLeftTailDynamics.OpeningThirteenTwelveFourteenPeel.phase6_fourteen_source_head))

private theorem eight_seventeen_residual_head_lower
    (L : List Nat) (k : Nat) (hL : bounded L) (hk : k=8 ∨ k=17) :
    7≤(phase6Residual L k).headD 0 := by
  cases L with
  | nil =>
    rcases hk with rfl|rfl <;> simp [phase6Residual,digits,exitCarry]
  | cons b P =>
    have hc : exitCarry (b::P).reverse 0≤1 :=
      exit_bound (b::P).reverse 0 (by decide)
        (fun x hx => hL x (List.mem_reverse.mp hx))
    have hpad : 7≤(k+exitCarry (b::P).reverse 0)%10 := by
      rcases hk with rfl|rfl <;> omega
    change 7≤(b+k/10)%10+(k+exitCarry (b::P).reverse 0)%10
    omega

/-- Keep terminal4 while deriving a nonempty tail and its lower bound. -/
theorem phase6_fourteen_tail_lower
    (K F : List Nat) (n : Nat) (hK : bounded K) (hn : n=6 ∨ n=15)
    (hfull : phase6Residual K n=F++[4]) (h14 : F.headD 0=14) :
    F.tail≠[] ∧ 7≤F.tail.headD 0 := by
  obtain ⟨k,L,hL,hKword,hk⟩ :=
    ffba_fourteen_next_source_head K F n hK hn hfull h14
  have hlow : (k+n/10)/10=k/10 := by
    rcases hk with rfl|rfl <;> rcases hn with rfl|rfl <;> decide
  have hraw := ffba_next_head_residual_cons L k n hlow
  have htarget : (F++[4]).tail=F.tail++[4] := by
    cases F with
    | nil => simp at h14
    | cons f H => rfl
  have hrest : phase6Residual L k=F.tail++[4] := by
    have he := congrArg List.tail hfull
    simpa only [hKword,hraw,List.tail_cons,htarget] using he
  have hbound := eight_seventeen_residual_head_lower L k hL hk
  rw [hrest] at hbound
  have hne : F.tail≠[] := by
    intro hnil
    simp only [hnil,List.nil_append,List.headD_cons] at hbound
    omega
  have hhead : (F.tail++[4]).headD 0=F.tail.headD 0 := by
    cases htail : F.tail with
    | nil => exact False.elim (hne htail)
    | cons f H => rfl
  exact ⟨hne,by simpa only [hhead] using hbound⟩

/-- Both reverse outlets belong to the same complete late aligned image. -/
theorem fourteen_next_head
    (F E : List Nat) (h14 : F.headD 0=14)
    (hFr : exitCarry F.tail.reverse 0=0)
    (hEr : exitCarry E.tail.reverse 0=0)
    (hEfull : E=N152CarrySeparation.NeutralRunInverse.aligned F 1 0++[8])
    (hlower : 7≤F.tail.headD 0) :
    F.tail.headD 0=9 ∧ exitCarry F.tail.tail.reverse 0=0 := by
  cases F with
  | nil => simp at h14
  | cons f H =>
    have hf : f=14 := by simpa only [List.headD_cons] using h14
    subst f
    have hHr : exitCarry H.reverse 0=0 := by
      simpa only [List.tail_cons] using hFr
    have hHlow : 7≤H.headD 0 := by
      simpa only [List.tail_cons] using hlower
    let G := N152CarrySeparation.NeutralRunInverse.aligned H 1 0++[8]
    have hEword : E=9::G := by
      simpa only [aligned_cons,hHr,Nat.reduceAdd,Nat.reduceDiv,
        Nat.reduceMod,List.cons_append,G] using hEfull
    have hGr : exitCarry G.reverse 0=0 := by
      simpa only [hEword,List.tail_cons] using hEr
    have hGbound : G.headD 0≤9 := by
      cases hGw : G with
      | nil => simp
      | cons g P =>
        have hr : (g+exitCarry P.reverse 0)/10=0 := by
          simpa only [hGw,List.reverse_cons,exit_append,exitCarry] using hGr
        simp only [List.headD_cons]
        omega
    cases H with
    | nil => simp at hHlow
    | cons f T =>
      have hrev : (f+exitCarry T.reverse 0)/10=0 := by
        simpa only [List.reverse_cons,exit_append,exitCarry] using hHr
      have hsmall : f+exitCarry T.reverse 0<10 := by omega
      have hf7 : 7≤f := by simpa only [List.headD_cons] using hHlow
      have hscalar : (f+1)%10+(f+exitCarry T.reverse 0)%10≤9 := by
        simpa only [G,aligned_cons,List.cons_append,List.headD_cons] using hGbound
      have hf9 : f=9 := by
        by_cases heq : f=9
        · exact heq
        · have hfirst : f+1<10 := by omega
          rw [Nat.mod_eq_of_lt hfirst,Nat.mod_eq_of_lt hsmall] at hscalar
          omega
      have hnext : exitCarry T.reverse 0=0 := by omega
      exact ⟨by simpa only [List.tail_cons,List.headD_cons] using hf9,
        by simpa only [List.tail_cons] using hnext⟩

end ThirteenTwelveFourteenNextHead


private theorem same_physical_fourteen_next_head
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14])
    (V B12 : List Nat) (htrace : PhaseTenTwelveOneTwoFourTrace Q V B12)
    (F7 : List Nat) (hrow7 : Q 7=8::13::12::F7)
    (h14 : F7.headD 0=14) (hlower : 7≤F7.tail.headD 0) :
    F7.tail.headD 0=9 ∧ exitCarry F7.tail.tail.reverse 0=0 := by
  obtain ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,
    hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,
    hDne,hDid,hfront9,p,b,a,x,E,k,U,u,v,
    F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,hU,hUne,
    h7word,hUr,hUf,h8fromU,h8f,hF,hFne,hUword,hl,hfirst,hsecond,hFf,
    hEfull,hl1,hjoint,hfour,hset,hFset,hlinked,hlate,hcorrelation,hBsecond,hfourteen⟩ :=
    returning_phase10_twelve_one_fourteen_late_reverse
      Q h R z hz hrow10 V B12 htrace
  have hid : F=F7 := by
    have he := congrArg (fun W : List Nat => W.tail.tail.tail)
      (h7word.symm.trans hrow7)
    simpa only [hUword,List.tail_cons] using he
  have hF14 : F.headD 0=14 := by simpa only [hid] using h14
  have hboundary : exitCarry F.tail.reverse 0=0 ∧ exitCarry E.tail.reverse 0=0 := by
    have hrows := hlinked
    simp only [ThirteenTwelveFourthHeads.SevenLinkedFronts] at hrows
    omega
  have hEfull1 : E=N152CarrySeparation.NeutralRunInverse.aligned F 1 0++[8] := by
    simpa only [hl1] using hEfull
  have hFlo : 7≤F.tail.headD 0 := by simpa only [hid] using hlower
  have hnew := ThirteenTwelveFourteenNextHead.fourteen_next_head
    F E hF14 hboundary.1 hboundary.2 hEfull1 hFlo
  simpa only [hid] using hnew

/-- Retain the complete common opening and refine its F14 arm. -/
theorem returning_phase10_twelve_one_fourteen_next_head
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
          (t=7 → OpeningThirteenTwelvePhaseFourPeel.SevenThirteenPeel
            C1 D1 E1 J w s) ∧
          (t=13 → OpeningThirteenTwelvePhaseFourPeel.ThirteenSevenPeel
            C1 D1 J w) ∧
          (t=7 → F7.headD 0=14 →
            ∃ C2 D2 k E2, C1=17::C2 ∧ D1=8::D2 ∧ E1=k::E2 ∧
              OpeningThirteenTwelveFourteenPeel.FourteenPhaseFourTail
                C2 D2 E2 J K F7 k) ∧
          (F7.headD 0=14 → t≠7) ∧
          (F7.headD 0=14 → F7.tail≠[] ∧ F7.tail.headD 0=9 ∧
            exitCarry F7.tail.tail.reverse 0=0) := by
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
    h2rest,hD1f,hCf,hCr,hEf,hEr,hQ4,hQ3,hQ2,hseven,hthirteen,hfourteen,
    hnotseven⟩ :=
    returning_phase10_twelve_one_fourteen_seven_opening
      Q h F7 hrow7 R z hz hrow10 V B12 htrace
  have hfourteen_next : F7.headD 0=14 → F7.tail≠[] ∧ F7.tail.headD 0=9 ∧
      exitCarry F7.tail.tail.reverse 0=0 := by
    intro h14
    have hlow := ThirteenTwelveFourteenNextHead.phase6_fourteen_tail_lower
      K F7 n hK hn hnext h14
    have hlate := same_physical_fourteen_next_head
      Q h R z hz hrow10 V B12 htrace F7 hrow7 h14 hlow.2
    exact ⟨hlow.1,hlate.1,hlate.2⟩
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
    h2rest,hD1f,hCf,hCr,hEf,hEr,hQ4,hQ3,hQ2,hseven,hthirteen,hfourteen,
    hnotseven,hfourteen_next⟩

#print axioms ThirteenTwelveFourteenNextHead.phase6_fourteen_tail_lower
#print axioms ThirteenTwelveFourteenNextHead.fourteen_next_head
#print axioms returning_phase10_twelve_one_fourteen_next_head
end UniformCapLeftTailDynamics
