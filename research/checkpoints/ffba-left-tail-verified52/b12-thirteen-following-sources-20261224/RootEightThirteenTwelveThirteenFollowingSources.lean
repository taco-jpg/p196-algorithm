import P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveSixteenFollowingCarry

/-! Restrict the actual following source of the F16/next8/reverse1 branch.
The complete phase8 terminal and the same F/E/D witnesses are retained. -/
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

namespace ThirteenTwelveThirteenFollowingSources

abbrev FollowingSourceRows (o r e : Nat) : Prop :=
  (o=9 ∧ r=1 ∧ e=9) ∨
  (o=10 ∧ r=0 ∧ e=0) ∨
  (o=14 ∧ r=1 ∧ e=9)

abbrev FollowingWords (F E D : List Nat) : Prop :=
  ∃ O G D2, bounded O ∧ O≠[] ∧ bounded G ∧ G≠[] ∧
    bounded D2 ∧ D2≠[] ∧
    F=16::8::O ∧ E=13::18::G ∧ D=10::13::D2 ∧
    G=N152CarrySeparation.NeutralRunInverse.aligned O 0 0++[8] ∧
    phase8Residual G 1 18=D2++[16] ∧
    exitCarry O 0=0 ∧ exitCarry O.reverse 0=1 ∧
    exitCarry D2.reverse 1=0 ∧
    FollowingSourceRows (O.headD 0) (exitCarry O.tail.reverse 0) (G.headD 0)

private theorem eighteen_zero_source_head (e r d : Nat)
    (he : e≤18) (hr : r≤1) (hd : d≤9)
    (hcell : d=(e+1)%10+(18+(e+r)/10)%10) :
    e=0 ∨ e=9 := by
  have hq0 : 0≤(e+r)/10 := Nat.zero_le _
  have hq : (e+r)/10≤1 := by omega
  have hpad : (18+(e+r)/10)%10=8+(e+r)/10 := by omega
  rw [hpad] at hcell
  by_cases hten : 10≤e
  · have hdiv : (e+r)/10=1 := by omega
    have hmod : (e+1)%10=e+1-10 := by omega
    rw [hdiv,hmod] at hcell
    omega
  · by_cases hnine : e=9
    · exact Or.inr hnine
    · have hsmall : e+1<10 := by omega
      have hmod : (e+1)%10=e+1 := Nat.mod_eq_of_lt hsmall
      rw [hmod] at hcell
      exact Or.inl (by omega)

private theorem aligned_zero_nine_source (o r e : Nat)
    (ho : o≤18) (hr : r≤1) (hout : (o+r)/10=1)
    (he : e=o%10+(o+r)%10) (hecase : e=0 ∨ e=9) :
    FollowingSourceRows o r e := by
  have hlo : 9≤o := by omega
  by_cases hnine : o=9
  · have hr1 : r=1 := by omega
    subst o
    subst r
    have he9 : e=9 := by
      simpa only [Nat.reduceMod,Nat.reduceAdd] using he
    exact Or.inl ⟨rfl,rfl,he9⟩
  · have hten : 10≤o := by omega
    have hmod0 : o%10=o-10 := by omega
    have hmod1 : (o+r)%10=o+r-10 := by omega
    rw [hmod0,hmod1] at he
    rcases hecase with he0|he9
    · right
      left
      exact ⟨by omega,by omega,he0⟩
    · right
      right
      exact ⟨by omega,by omega,he9⟩

/-- The actual reverse-zero target bounds the next full phase8 source;
the aligned preimage retains its genuine reverse inlet zero. -/
theorem phase8_eighteen_following_sources
    (O G D2 : List Nat) (hO : bounded O) (hG : bounded G)
    (hOr : exitCarry O.reverse 0=1)
    (hDr : exitCarry D2.reverse 1=0)
    (himage : G=N152CarrySeparation.NeutralRunInverse.aligned O 0 0++[8])
    (hmap : phase8Residual G 1 18=D2++[16]) :
    FollowingSourceRows (O.headD 0) (exitCarry O.tail.reverse 0) (G.headD 0) := by
  cases O with
  | nil =>
    have hbad : (0:Nat)=1 := by
      simpa only [List.reverse_nil,exitCarry] using hOr
    omega
  | cons o P =>
    have ho : o≤18 := hO o (by simp)
    have hP : bounded P := by
      intro y hy
      exact hO y (List.mem_cons_of_mem o hy)
    have hp : exitCarry P.reverse 0≤1 :=
      exit_bound P.reverse 0 (by decide)
        (fun y hy => hP y (List.mem_reverse.mp hy))
    have hout : (o+exitCarry P.reverse 0)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hOr
    let e := o%10+(o+exitCarry P.reverse 0)%10
    let W := N152CarrySeparation.NeutralRunInverse.aligned P (o/10) 0++[8]
    have hGword : G=e::W := by
      simpa only [aligned_cons,Nat.add_zero,List.cons_append,e,W] using himage
    have he : e≤18 := by
      apply hG e
      rw [hGword]
      exact List.mem_cons_self
    have hW : bounded W := by
      intro y hy
      apply hG y
      rw [hGword]
      exact List.mem_cons_of_mem e hy
    have hr : exitCarry W.reverse 0≤1 :=
      exit_bound W.reverse 0 (by decide)
        (fun y hy => hW y (List.mem_reverse.mp hy))
    have hGrev : exitCarry (e::W).reverse 0=
        (e+exitCarry W.reverse 0)/10 := by
      simp only [List.reverse_cons,exit_append,exitCarry]
    cases D2 with
    | nil =>
      have hbad : (1:Nat)=0 := by
        simpa only [List.reverse_nil,exitCarry] using hDr
      omega
    | cons d Z =>
      have htarget : (d+exitCarry Z.reverse 1)/10=0 := by
        simpa only [List.reverse_cons,exit_append,exitCarry] using hDr
      have hd : d≤9 := by omega
      have hraw := ffba_sixteen_next_phase8_cons W e 1 18
      have hcell : d=(e+1)%10+(18+(e+exitCarry W.reverse 0)/10)%10 := by
        have hh := congrArg (fun L : List Nat => L.headD 0) hmap
        simpa only [hGword,hraw,hGrev,List.cons_append,List.headD_cons] using hh.symm
      have hecase : e=0 ∨ e=9 :=
        eighteen_zero_source_head e (exitCarry W.reverse 0) d he hr hd hcell
      have hrows := aligned_zero_nine_source o (exitCarry P.reverse 0) e
        ho hp hout rfl hecase
      simpa only [List.headD_cons,List.tail_cons,hGword] using hrows

private theorem next_eight_one_thirteen (g k j : Nat)
    (hrows : ThirteenTwelveSixteenNextHead.NineNextRows 8 1 g k j) :
    j=13 := by
  simp only [ThirteenTwelveSixteenNextHead.NineNextRows] at hrows
  omega

private theorem fixed_phase8_inputs (p b a x k c u v r s l : Nat)
    (hrows : PhaseSevenNextFronts.FourB12Fronts p b a x k c u v r s l)
    (hu : u=13) (hv : v=12) :
    x=6 ∧ k=0 := by
  simp only [PhaseSevenNextFronts.FourB12Fronts] at hrows
  constructor <;> omega



private theorem full_eight_one_following_words
    (F E D : List Nat) (hF : bounded F) (hE : bounded E) (hD : bounded D)
    (h16 : F.headD 0=16) (h8 : F.tail.headD 0=8)
    (hc : exitCarry F.tail.tail.reverse 0=1)
    (hFf : exitCarry F 1=0)
    (hEfull : E=N152CarrySeparation.NeutralRunInverse.aligned F 1 0++[8])
    (hfull : phase8Residual E 0 6=D++[16])
    (hD10 : D.headD 0=10) (hD13 : D.tail.headD 0=13)
    (hDcarry : exitCarry D.tail.tail.reverse 1=0) :
    FollowingWords F E D := by
  cases F with
  | nil =>
    have hbad : (0:Nat)=16 := by
      simpa only [List.headD_nil] using h16
    omega
  | cons f P =>
    have hf : f=16 := by
      simpa only [List.headD_cons] using h16
    subst f
    cases P with
    | nil =>
      have hbad : (0:Nat)=8 := by
        simpa only [List.tail_cons,List.headD_nil] using h8
      omega
    | cons f O =>
      have hf : f=8 := by
        simpa only [List.tail_cons,List.headD_cons] using h8
      subst f
      have hO : bounded O := by
        intro y hy
        exact hF y (List.mem_cons_of_mem 16 (List.mem_cons_of_mem 8 hy))
      have hOr : exitCarry O.reverse 0=1 := by
        simpa only [List.tail_cons] using hc
      have hOf : exitCarry O 0=0 := by
        simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hFf
      have hOne : O≠[] := by
        intro hn
        have hbad : (0:Nat)=1 := by
          simpa only [hn,List.reverse_nil,exitCarry] using hOr
        omega
      have h8r : exitCarry (8::O).reverse 0=0 := by
        have hq : (8+exitCarry O.reverse 0)/10=0 := by
          simp only [hOr,Nat.reduceAdd,Nat.reduceDiv]
        simpa only [List.reverse_cons,exit_append,exitCarry] using hq
      let G := N152CarrySeparation.NeutralRunInverse.aligned O 0 0++[8]
      have hEword : E=13::18::G := by
        simpa only [aligned_cons,h8r,hOr,Nat.reduceAdd,Nat.reduceDiv,
          Nat.reduceMod,List.cons_append,G] using hEfull
      have hG : bounded G := by
        intro y hy
        apply hE y
        rw [hEword]
        exact List.mem_cons_of_mem 13 (List.mem_cons_of_mem 18 hy)
      have hGne : G≠[] := by
        intro hn
        have hlen := congrArg List.length hn
        simp only [G,List.length_append,List.length_cons,List.length_nil] at hlen
        omega
      cases D with
      | nil =>
        have hbad : (0:Nat)=10 := by
          simpa only [List.headD_nil] using hD10
        omega
      | cons d P =>
        have hd : d=10 := by
          simpa only [List.headD_cons] using hD10
        subst d
        cases P with
        | nil =>
          have hbad : (0:Nat)=13 := by
            simpa only [List.tail_cons,List.headD_nil] using hD13
          omega
        | cons d D2 =>
          have hd : d=13 := by
            simpa only [List.tail_cons,List.headD_cons] using hD13
          subst d
          have hD2 : bounded D2 := by
            intro y hy
            exact hD y (List.mem_cons_of_mem 10 (List.mem_cons_of_mem 13 hy))
          have hD2r : exitCarry D2.reverse 1=0 := by
            simpa only [List.tail_cons] using hDcarry
          have hD2ne : D2≠[] := by
            intro hn
            have hbad : (1:Nat)=0 := by
              simpa only [hn,List.reverse_nil,exitCarry] using hD2r
            omega
          have hraw13 := ffba_sixteen_next_phase8_cons (18::G) 13 0 6
          have hraw18 := ffba_sixteen_next_phase8_cons G 18 1 13
          have hmap : phase8Residual G 1 18=D2++[16] := by
            have hh := congrArg (fun L : List Nat => L.tail.tail) hfull
            simpa only [hEword,hraw13,hraw18,Nat.reduceAdd,Nat.reduceDiv,
              List.cons_append,List.tail_cons] using hh
          have hrows := phase8_eighteen_following_sources O G D2 hO hG
            hOr hD2r rfl hmap
          exact ⟨O,G,D2,hO,hOne,hG,hGne,hD2,hD2ne,rfl,hEword,rfl,rfl,
            hmap,hOf,hOr,hD2r,hrows⟩

end ThirteenTwelveThirteenFollowingSources

theorem returning_phase10_twelve_one_sixteen_next_eight_sources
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
          (F.headD 0=16 → F.tail.headD 0=8 →
            exitCarry F.tail.tail.reverse 0=1 →
              ThirteenTwelveThirteenFollowingSources.FollowingWords F E D) := by
  obtain ⟨hs,hv⟩ := returning_phase10_twelve_one_phase7_thirteen_twelve
    Q h R z hz hrow10 V B htrace
  obtain ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,hU,hUne,h7word,hUr,hUf,h8fromU,h8f,hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour,hset,hFset,hlinked,hlate,hcorrelation,hBsecond,hsixteen,hnotnine,hfollowing⟩ :=
    returning_phase10_twelve_one_sixteen_following_carry
      Q h R z hz hrow10 V B htrace
  have hu13 : u=13 := by
    simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hs
  have hv12 : v=12 := by
    simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hv
  have hinputs := ThirteenTwelveThirteenFollowingSources.fixed_phase8_inputs
    p b a x k (exitCarry (x::E).reverse 0) u v
    (exitCarry (v::F).reverse 0) (exitCarry F.reverse 0) l hfour hu13 hv12
  have hfollowing_sources : F.headD 0=16 → F.tail.headD 0=8 →
      exitCarry F.tail.tail.reverse 0=1 →
        ThirteenTwelveThirteenFollowingSources.FollowingWords F E D := by
    intro h16 h8next hc
    obtain ⟨hFtail,hD10,hDtail,hnextset,hrows,hj9⟩ := hsixteen h16
    have hrows8 : ThirteenTwelveSixteenNextHead.NineNextRows 8 1
        (E.tail.headD 0) (exitCarry E.tail.reverse 0) (D.tail.headD 0) := by
      simpa only [h8next,hc] using hrows
    have hD13 : D.tail.headD 0=13 :=
      ThirteenTwelveThirteenFollowingSources.next_eight_one_thirteen
        _ _ _ hrows8
    have hDcarry : exitCarry D.tail.tail.reverse 1=0 :=
      hfollowing h16 (Or.inr hD13)
    have hFf1 : exitCarry F 1=0 := by
      simpa only [hl1] using hFf
    have hEfull1 : E=N152CarrySeparation.NeutralRunInverse.aligned F 1 0++[8] := by
      simpa only [hl1] using hEfull
    have hfull06 : phase8Residual E 0 6=D++[16] := by
      simpa only [hinputs.1,hinputs.2] using hfull
    exact ThirteenTwelveThirteenFollowingSources.full_eight_one_following_words
      F E D hF hE hD h16 h8next hc hFf1 hEfull1 hfull06 hD10 hD13 hDcarry
  exact ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,hU,hUne,h7word,hUr,hUf,h8fromU,h8f,hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour,hset,hFset,hlinked,hlate,hcorrelation,hBsecond,hsixteen,hnotnine,hfollowing,hfollowing_sources⟩

#print axioms ThirteenTwelveThirteenFollowingSources.phase8_eighteen_following_sources
#print axioms returning_phase10_twelve_one_sixteen_next_eight_sources
end UniformCapLeftTailDynamics
