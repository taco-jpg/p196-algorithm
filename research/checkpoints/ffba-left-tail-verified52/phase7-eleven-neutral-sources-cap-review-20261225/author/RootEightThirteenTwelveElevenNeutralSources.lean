import P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveElevenNeutralNext

/-! Continue the SAME lower F11/next14 branch. The complete late map fixes the
next D carry, then the existing neutral-cell inverse fixes the next source cell.
All complete residuals, original terminals and actual scan inlets are retained. -/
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

namespace ThirteenTwelveElevenNeutralSources

macro "ffba_eleven_neutral_reverse_zero_upper" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveSixteenFollowingCarry
    `UniformCapLeftTailDynamics.ThirteenTwelveSixteenFollowingCarry.reverse_zero_head_upper))

private theorem small_head_high_exit (x c : Nat)
    (hx : x≤9) (hc : c≤1) (hq : (x+c)/10=1) : x=9 ∧ c=1 := by
  omega

private theorem bounded_nine_mod (x : Nat) (hx : x≤18)
    (hm : x%10=9) : x=9 := by
  omega

private theorem neutral_high_exit (c : Nat) (hc : c≤1)
    (hq : (9+c)/10=1) : c=1 := by
  omega

/-- Reuse the complete neutral-cell inverse with the actual low inlet1 and
actual reverse outlet0. Both neutral hold9 and transition4 remain. -/
private theorem neutral_one_zero_sources (n c : Nat)
    (hn : n≤18) (hc : c≤1) (hq : (n+c)/10=0)
    (hcell : (n+1)%10+(n+c)%10=9) : (n=4 ∨ n=9) ∧ c=0 := by
  have hinv := (neutral_cell n 1 c hn (by decide) hc).mp hcell
  have hn49 : n=4 ∨ n=9 := by
    rcases hinv with ⟨hn9,_,_⟩|⟨hn4,_⟩
    · exact Or.inr hn9
    · left
      simpa [hq,state,tile] using hn4
  have hc0 : c=0 := by
    rcases hn49 with hn4|hn9
    · subst n
      have hm : (4+c)%10=4+c := Nat.mod_eq_of_lt (by omega)
      simp only [Nat.reduceAdd,Nat.reduceMod,hm] at hcell
      omega
    · subst n
      omega
  exact ⟨hn49,hc0⟩

private theorem residual_two_nine_second_lower
    (A2 T : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hA2 : bounded A2)
    (hTword : T=residualImage (2::9::A2) 8 z) :
    11≤T.tail.headD 0 := by
  have hzbit : (z+1)/10≤1 := by rcases hz with rfl|rfl <;> decide
  have h9A : bounded (9::A2) := by
    intro x hx
    rcases List.mem_cons.mp hx with hx|hx
    · subst x
      decide
    · exact hA2 x hx
  have hc : exitCarry (9::A2).reverse ((z+1)/10)≤1 :=
    exit_bound (9::A2).reverse ((z+1)/10) hzbit
      (fun x hx => h9A x (List.mem_reverse.mp hx))
  have hm : (2+exitCarry (9::A2).reverse ((z+1)/10))%10=
      2+exitCarry (9::A2).reverse ((z+1)/10) :=
    Nat.mod_eq_of_lt (by omega)
  have hhi : (digits (2::9::A2).reverse ((z+1)/10)).reverse=
      (2+exitCarry (9::A2).reverse ((z+1)/10))%10::
        (digits (9::A2).reverse ((z+1)/10)).reverse :=
    ffba_sixteen_following_reverse_digits_cons 2 (9::A2) ((z+1)/10)
  have hsecond : T.tail.headD 0=
      9+(2+exitCarry (9::A2).reverse ((z+1)/10)) := by
    simp only [hTword,residualImage,digits,hhi,hm,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,
      List.cons_append,List.zipWith_cons_cons,List.tail_cons,List.headD_cons]
  omega

private theorem ten_fourteen_zero_impossible
    (L A T : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hA : bounded A) (hLr : exitCarry L.reverse 1=0)
    (hAword : A++[z,14]=
      N152CarrySeparation.NeutralRunInverse.aligned (10::14::L) 1 1)
    (hTword : T=residualImage A 8 z)
    (hTr : exitCarry T.tail.reverse 1=0) : False := by
  have h14r : exitCarry (14::L).reverse 1=1 := by
    have hr : exitCarry (14::L).reverse 1=(14+exitCarry L.reverse 1)/10 := by
      simp only [List.reverse_cons,exit_append,exitCarry]
    simpa only [hLr,Nat.reduceAdd,Nat.reduceDiv] using hr
  have hword : A++[z,14]=2::9::
      N152CarrySeparation.NeutralRunInverse.aligned L 1 1 := by
    simpa only [aligned_cons,h14r,hLr,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod] using hAword
  cases A with
  | nil =>
    have hh := congrArg (fun W : List Nat => W.headD 0) hword
    simp only [List.nil_append,List.headD_cons] at hh
    omega
  | cons a A1 =>
    have ha : a=2 := by
      have hh := congrArg (fun W : List Nat => W.headD 0) hword
      simpa only [List.cons_append,List.headD_cons] using hh
    subst a
    cases A1 with
    | nil =>
      have hh := congrArg (fun W : List Nat => W.tail.headD 0) hword
      simp only [List.cons_append,List.nil_append,List.tail_cons,List.headD_cons] at hh
      omega
    | cons a A2 =>
      have ha : a=9 := by
        have hh := congrArg (fun W : List Nat => W.tail.headD 0) hword
        simpa only [List.cons_append,List.tail_cons,List.headD_cons] using hh
      subst a
      have hA2 : bounded A2 := by
        intro x hx
        exact hA x (List.mem_cons_of_mem 2 (List.mem_cons_of_mem 9 hx))
      have hlo := residual_two_nine_second_lower A2 T z hz hA2 hTword
      have hhi := ffba_eleven_neutral_reverse_zero_upper T.tail hTr
      omega

abbrev NeutralContinuation (F E D : List Nat) : Prop :=
  exitCarry D.tail.tail.reverse 1=1 ∧
  ∃ n S M H,
    F=11::14::n::S ∧ E=4::9::9::M ∧ D=10::14::9::H ∧
    (n=4 ∨ n=9) ∧ bounded S ∧ bounded M ∧ bounded H ∧ S≠[] ∧
    exitCarry S.reverse 0=0 ∧ exitCarry S ((n+1)/10)=0 ∧
    exitCarry M.reverse 0=1 ∧ exitCarry H.reverse 1=1 ∧
    M=N152CarrySeparation.NeutralRunInverse.aligned S ((n+1)/10) 0++[8] ∧
    phase8Residual M 0 9=H++[16]

/-- Same original suffixes: the neutral E-next9 cell forces a further neutral9
cell, whose source is4 or9 with reverse outlet0. The full terminal8/16 maps remain. -/
theorem eleven_neutral_next_sources
    (F E D A T : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hA : bounded A)
    (hbranch : ThirteenTwelveElevenNextHead.ElevenBranch F E D)
    (h14 : F.tail.headD 0=14)
    (hupper : exitCarry F.tail.tail.reverse 0=0 ∧ E.tail.headD 0=9 ∧
      exitCarry E.tail.reverse 0=1 ∧ D.tail.headD 0=14)
    (hAword : A++[z,14]=N152CarrySeparation.NeutralRunInverse.aligned D 1 1)
    (hTword : T=residualImage A 8 z)
    (hTr : exitCarry T.tail.reverse 1=0) : NeutralContinuation F E D := by
  obtain ⟨hF1,hF2,hd10,hD1,hnext,hrows,hNf0,
    j,N,g,K,d,L,hFword,hEword,hDword,hN,hK,hL,hNne,
    hjr,hNf,hKword,hfull,hDr⟩ := hbranch
  have hj14 : j=14 := by
    simpa only [hFword,List.tail_cons,List.headD_cons] using h14
  subst j
  have hg9 : g=9 := by
    simpa only [hEword,List.tail_cons,List.headD_cons] using hupper.2.1
  subst g
  have hd14 : d=14 := by
    simpa only [hDword,List.tail_cons,List.headD_cons] using hupper.2.2.2
  subst d
  have hNr : exitCarry N.reverse 0=0 := by
    simpa only [hFword,List.tail_cons] using hupper.1
  have hKfull : K=N152CarrySeparation.NeutralRunInverse.aligned N 1 0++[8] := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv] using hKword
  have h9Kr : exitCarry (9::K).reverse 0=1 := by
    simpa only [hEword,List.tail_cons] using hupper.2.2.1
  have hKbit : exitCarry K.reverse 0≤1 :=
    exit_bound K.reverse 0 (by decide)
      (fun x hx => hK x (List.mem_reverse.mp hx))
  have hKquot : (9+exitCarry K.reverse 0)/10=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using h9Kr
  have hKr : exitCarry K.reverse 0=1 := neutral_high_exit _ hKbit hKquot
  have hLbit : exitCarry L.reverse 1≤1 :=
    exit_bound L.reverse 1 (by decide)
      (fun x hx => hL x (List.mem_reverse.mp hx))
  have hLr : exitCarry L.reverse 1=1 := by
    by_cases hzero : exitCarry L.reverse 1=0
    · have hlate : A++[z,14]=
          N152CarrySeparation.NeutralRunInverse.aligned (10::14::L) 1 1 := by
        simpa only [hDword] using hAword
      exact False.elim (ten_fourteen_zero_impossible L A T z hz hA hzero hlate hTword hTr)
    · omega
  have hDrr : exitCarry D.tail.tail.reverse 1=1 := by
    simpa only [hDword,List.tail_cons] using hLr
  have hrest : phase8Residual K 0 9=L++[16] := by
    have hh := congrArg List.tail hfull
    have hraw := ffba_sixteen_next_phase8_cons K 9 0 4
    simpa only [hraw,h9Kr,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      List.cons_append,List.tail_cons] using hh
  cases N with
  | nil => exact False.elim (hNne rfl)
  | cons n S =>
    have hn : n≤18 := hN n List.mem_cons_self
    have hS : bounded S := by
      intro x hx
      exact hN x (List.mem_cons_of_mem n hx)
    have hSc : exitCarry S.reverse 0≤1 :=
      exit_bound S.reverse 0 (by decide)
        (fun x hx => hS x (List.mem_reverse.mp hx))
    have hNq : (n+exitCarry S.reverse 0)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hNr
    have hSf : exitCarry S ((n+1)/10)=0 := by
      simpa only [exitCarry] using hNf
    cases K with
    | nil =>
      have hbad : ([] : List Nat)=
          ((n+1)%10+(n+exitCarry S.reverse 0)%10)::
            (N152CarrySeparation.NeutralRunInverse.aligned S ((n+1)/10) 0++[8]) := by
        simpa only [aligned_cons,List.cons_append] using hKfull
      cases hbad
    | cons g M =>
      have hg : g≤18 := hK g List.mem_cons_self
      have hM : bounded M := by
        intro x hx
        exact hK x (List.mem_cons_of_mem g hx)
      have hMc : exitCarry M.reverse 0≤1 :=
        exit_bound M.reverse 0 (by decide)
          (fun x hx => hM x (List.mem_reverse.mp hx))
      have hcell : g=(n+1)%10+(n+exitCarry S.reverse 0)%10 := by
        have hh := congrArg (fun W : List Nat => W.headD 0) hKfull
        simpa only [aligned_cons,List.cons_append,List.headD_cons] using hh
      have hMword : M=
          N152CarrySeparation.NeutralRunInverse.aligned S ((n+1)/10) 0++[8] := by
        have hh := congrArg List.tail hKfull
        simpa only [aligned_cons,List.cons_append,List.tail_cons] using hh
      have hfirst : (phase8Residual (g::M) 0 9).headD 0=g%10 := by
        have hraw := ffba_sixteen_next_phase8_cons M g 0 9
        simp only [hraw,hKr,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,List.headD_cons]
      cases L with
      | nil =>
        have hh := congrArg (fun W : List Nat => W.headD 0) hrest
        have hbad : g%10=16 := by
          simpa only [hfirst,List.nil_append,List.headD_cons] using hh
        have hlt := Nat.mod_lt g (by decide : 0<10)
        omega
      | cons l H =>
        have hl : l=g%10 := by
          have hh := congrArg (fun W : List Nat => W.headD 0) hrest
          simpa only [hfirst,List.cons_append,List.headD_cons] using hh.symm
        have hH : bounded H := by
          intro x hx
          exact hL x (List.mem_cons_of_mem l hx)
        have hHc : exitCarry H.reverse 1≤1 :=
          exit_bound H.reverse 1 (by decide)
            (fun x hx => hH x (List.mem_reverse.mp hx))
        have hl9 : l≤9 := by
          have hlt := Nat.mod_lt g (by decide : 0<10)
          omega
        have hLq : (l+exitCarry H.reverse 1)/10=1 := by
          simpa only [List.reverse_cons,exit_append,exitCarry] using hLr
        obtain ⟨hlEq,hHr⟩ := small_head_high_exit l _ hl9 hHc hLq
        rcases hlEq with rfl
        have hg9 : g=9 := bounded_nine_mod g hg hl.symm
        rcases hg9 with rfl
        have hMq : (9+exitCarry M.reverse 0)/10=1 := by
          simpa only [List.reverse_cons,exit_append,exitCarry] using hKr
        have hMr : exitCarry M.reverse 0=1 := neutral_high_exit _ hMc hMq
        obtain ⟨hn49,hSr⟩ := neutral_one_zero_sources n _ hn hSc hNq hcell.symm
        have hSne : S≠[] := by
          intro hnil
          have hM8 : M=[8] := by
            simpa [hnil,N152CarrySeparation.NeutralRunInverse.aligned,digits] using hMword
          have hbad : (0:Nat)=1 := by
            simpa only [hM8,List.reverse_cons,List.reverse_nil,
              List.nil_append,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hMr
          exact (by decide : (0:Nat)≠1) hbad
        have hlast : phase8Residual M 0 9=H++[16] := by
          have hh := congrArg List.tail hrest
          have hraw := ffba_sixteen_next_phase8_cons M 9 0 9
          simpa only [hraw,hKr,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
            List.cons_append,List.tail_cons] using hh
        exact ⟨hDrr,n,S,M,H,hFword,hEword,hDword,hn49,
          hS,hM,hH,hSne,hSr,hSf,hMr,hHr,hMword,hlast⟩

end ThirteenTwelveElevenNeutralSources

/-- Retain all73 previous physical fields and the same original Q/B witnesses,
then append the complete conditional neutral suffix with its actual ports. -/
theorem returning_phase10_twelve_one_eleven_neutral_next_sources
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
           (F.headD 0=11 → ThirteenTwelveElevenNextHead.ElevenBranch F E D) ∧
           (F.headD 0=11 → (D.tail.headD 0=11 ∨ D.tail.headD 0=13) →
             exitCarry D.tail.tail.reverse 1=0) ∧
           (F.headD 0=11 → F.tail.headD 0=14 →
             exitCarry F.tail.tail.reverse 0=0 ∧ E.tail.headD 0=9 ∧
             exitCarry E.tail.reverse 0=1 ∧ D.tail.headD 0=14) ∧
           (F.headD 0=11 → F.tail.headD 0=14 →
             ThirteenTwelveElevenNeutralSources.NeutralContinuation F E D) := by
  obtain ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,
    hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,
    p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,
    hU,hUne,h7word,hUr,hUf,h8fromU,h8f,
    hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour,hset,
    hFset,hlinked,hlate,hcorrelation,hBsecond,hbranch,hfollowing,hneutralNext⟩ :=
    returning_phase10_twelve_one_eleven_neutral_next Q h R z hz hrow10 V B htrace
  obtain ⟨hs,hv⟩ := returning_phase10_twelve_one_phase7_thirteen_twelve
    Q h R z hz hrow10 V B htrace
  have hu13 : u=13 := by
    simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hs
  have hv12 : v=12 := by
    simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hv
  have hp15 := ffba_sixteen_following_thirteen_twelve_front_first
    _ _ _ _ _ _ _ _ _ _ _ hfour hu13 hv12
  have h9head : (Q 9).headD 0=15 := by
    simpa only [h9word,List.headD_cons] using hp15
  have hports := ffba_sixteen_following_fifteen_source_front
    (Q 9) (A++[z,14]) D r s hfront9 h9head
  have hTi8 : T=residualImage A 8 z := by
    simpa only [hports.1] using hTi
  have hcontinuation : F.headD 0=11 → F.tail.headD 0=14 →
      ThirteenTwelveElevenNeutralSources.NeutralContinuation F E D := by
    intro hF11 h14
    have hd10 : D.headD 0=10 := (hbranch hF11).2.2.1
    have hlate10 := ffba_sixteen_following_late_ten_ports
      _ _ _ _ _ _ _ hcorrelation hd10
    exact ThirteenTwelveElevenNeutralSources.eleven_neutral_next_sources
      F E D A T z hz hA (hbranch hF11) h14 (hneutralNext hF11 h14)
      hports.2 hTi8 hlate10.2.1
  exact ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,
    hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,
    p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,
    hU,hUne,h7word,hUr,hUf,h8fromU,h8f,
    hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour,hset,
    hFset,hlinked,hlate,hcorrelation,hBsecond,hbranch,hfollowing,hneutralNext,hcontinuation⟩

#print axioms ThirteenTwelveElevenNeutralSources.eleven_neutral_next_sources
#print axioms returning_phase10_twelve_one_eleven_neutral_next_sources
end UniformCapLeftTailDynamics
