import P196.UniformCapLeftTailDynamics.RootEightOpeningSixteenHighPhaseFourRows
import P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveSixteenNineExclusion

/-! The remaining early head5 row forces a zero reverse carry on the
identical next F suffix. The late head2 row requires carry1 after the
already reviewed D.second9 exclusion. All phase2/4/6 terminals remain. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseSixThirteenTwelveSixteenSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace OpeningSixteenFiveExclusion
open PhaseFourFiveComplete PhaseTwoThreeComplete PhaseSixSevenComplete
open OpeningSixteenHighPhaseFourRows

private theorem phase2_three_twelve_head_upper
    (E : List Nat) (e : Nat) (hE : bounded E) (he : e=3 ∨ e=12) :
    (phase2Residual E e).headD 0≤13 := by
  cases E with
  | nil =>
    rcases he with rfl|rfl <;> simp [phase2Residual,digits,exitCarry]
  | cons a T =>
    have hr : exitCarry (a::T).reverse 0≤1 :=
      exit_bound (a::T).reverse 0 (by decide)
        (fun x hx => hE x (List.mem_reverse.mp hx))
    have hm : (a+e/10)%10<10 := Nat.mod_lt _ (by decide)
    have hpad : (e+exitCarry (a::T).reverse 0)%10≤4 := by
      rcases he with rfl|rfl <;> omega
    change (a+e/10)%10+(e+exitCarry (a::T).reverse 0)%10≤13
    omega

private theorem phase2_six_tail_head_upper
    (E D : List Nat) (e : Nat) (hE : bounded E) (he : e=3 ∨ e=12)
    (hmap : phase2Residual E e=(6::D)++[16]) :
    D.headD 0≤13 := by
  cases E with
  | nil =>
    have hh := congrArg (fun W : List Nat => W.headD 0) hmap
    rcases he with rfl|rfl <;>
      simp [phase2Residual,digits,exitCarry] at hh
  | cons a T =>
    have ha : a≤18 := hE a List.mem_cons_self
    have hT : bounded T := by
      intro x hx
      exact hE x (List.mem_cons_of_mem a hx)
    let r := exitCarry T.reverse 0
    have hr : r≤1 := exit_bound T.reverse 0 (by decide)
      (fun x hx => hT x (List.mem_reverse.mp hx))
    have hq : (a+r)/10≤1 := by omega
    have hcell : (a+e/10)%10+(e+(a+r)/10)%10=6 := by
      have hh := congrArg (fun W : List Nat => W.headD 0) hmap
      simpa only [phase2Residual,digits,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,
        exit_append,exitCarry,r] using hh
    have ha312 : a=3 ∨ a=12 := by
      rcases he with rfl|rfl
      · have hpad : (3+(a+r)/10)%10=3+(a+r)/10 :=
          Nat.mod_eq_of_lt (by omega)
        simp only [Nat.reduceDiv,Nat.add_zero,hpad] at hcell
        exact ffba_opening_phase4_preimage a r 3 ha hr (by decide)
          (Or.inl (by omega))
      · have hpad : (12+(a+r)/10)%10=2+(a+r)/10 := by omega
        simp only [Nat.reduceDiv,hpad] at hcell
        exact ffba_opening_phase4_preimage a r 3 ha hr (by decide)
          (Or.inr (by omega))
    have hstable : (a+e/10)/10=a/10 := by
      rcases ha312 with rfl|rfl <;> rcases he with rfl|rfl <;> decide
    have hraw := ffba_sixteen_high_phase2_cons T a e hstable
    have hrest : phase2Residual T a=D++[16] := by
      have hh := congrArg List.tail hmap
      simpa only [hraw,List.cons_append,List.tail_cons] using hh
    have hb := phase2_three_twelve_head_upper T a hT ha312
    rw [hrest] at hb
    cases D with
    | nil => simp
    | cons d V =>
      simpa only [List.cons_append,List.headD_cons] using hb

private theorem phase4_thirteen_tail_head
    (C D M : List Nat) (hC : bounded C) (hD : bounded D)
    (hM : bounded M) (hDf : exitCarry D 0=1)
    (hDr : exitCarry D.reverse 1=1)
    (hMr : exitCarry M.reverse 1=1) (hd13 : D.headD 0≤13)
    (himage : C=N152CarrySeparation.NeutralRunInverse.aligned D 0 1)
    (hmap : phase4Residual C 13=M++[10]) :
    M≠[] ∧ (M.headD 0=9 ∨ M.headD 0=10 ∨ M.headD 0=11) := by
  cases D with
  | nil => simp [exitCarry] at hDf
  | cons d T =>
    have hT : bounded T := by
      intro x hx
      exact hD x (List.mem_cons_of_mem d hx)
    let r := exitCarry T.reverse 1
    have hr : r≤1 := exit_bound T.reverse 1 (by decide)
      (fun x hx => hT x (List.mem_reverse.mp hx))
    have hcarry : (d+r)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,r] using hDr
    have hd : d≤13 := by simpa only [List.headD_cons] using hd13
    have hd9 : 9≤d := by omega
    cases C with
    | nil => simp [aligned_cons] at himage
    | cons c W =>
      have hW : bounded W := by
        intro x hx
        exact hC x (List.mem_cons_of_mem c hx)
      have hc : c≤18 := hC c List.mem_cons_self
      have hcformula : c=d%10+(d+r)%10 := by
        have hh := congrArg (fun V : List Nat => V.headD 0) himage
        simpa only [aligned_cons,Nat.add_zero,List.headD_cons,r] using hh
      have hMne : M≠[] := by
        intro hm
        have hh := congrArg List.length hmap
        rw [hm] at hh
        have hh' : W.length+1+1=1 := by
          simpa [phase4Residual,digits_length] using hh
        omega
      refine ⟨hMne,?_⟩
      cases M with
      | nil => exact False.elim (hMne rfl)
      | cons m P =>
        have hP : bounded P := by
          intro x hx
          exact hM x (List.mem_cons_of_mem m hx)
        have hp : exitCarry P.reverse 1≤1 :=
          exit_bound P.reverse 1 (by decide)
            (fun x hx => hP x (List.mem_reverse.mp hx))
        have hmr : (m+exitCarry P.reverse 1)/10=1 := by
          simpa only [List.reverse_cons,exit_append,exitCarry] using hMr
        have hm9 : 9≤m := by omega
        let q := exitCarry W.reverse 1
        have hq : q≤1 := exit_bound W.reverse 1 (by decide)
          (fun x hx => hW x (List.mem_reverse.mp hx))
        have hquot : (c+q)/10≤1 := by omega
        have hpad : (13+(c+q)/10)%10=3+(c+q)/10 := by omega
        have hcell : (c+1)%10+(3+(c+q)/10)=m := by
          have hh := congrArg (fun V : List Nat => V.headD 0) hmap
          simpa only [phase4Residual,digits,List.cons_append,
            List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,
            exit_append,exitCarry,q,Nat.reduceDiv,hpad] using hh
        have hc7 : c≤7 := by
          by_cases hdnine : d=9
          · have hrone : r=1 := by omega
            have hcnine : c=9 := by
              simpa only [hdnine,hrone,Nat.reduceAdd,Nat.reduceMod] using hcformula
            simp only [hcnine,Nat.reduceAdd,Nat.reduceMod] at hcell
            omega
          · have hd10 : 10≤d := by omega
            have hdmod : d%10+10=d := by omega
            have hdrmod : (d+r)%10+10=d+r := by omega
            omega
        have hzero : (c+q)/10=0 := by omega
        have hmod : (c+1)%10=c+1 := Nat.mod_eq_of_lt (by omega)
        simp only [hzero,hmod,Nat.add_zero] at hcell
        change m=9 ∨ m=10 ∨ m=11
        omega

private theorem aligned_small_next_head
    (M : List Nat) (hM : bounded M)
    (hMr : exitCarry M.reverse 1=1)
    (hset : M.headD 0=9 ∨ M.headD 0=10 ∨ M.headD 0=11) :
    (N152CarrySeparation.NeutralRunInverse.aligned M 0 1).headD 0=9 ∨
      (N152CarrySeparation.NeutralRunInverse.aligned M 0 1).headD 0≤3 := by
  cases M with
  | nil => simp at hset
  | cons m P =>
    have hP : bounded P := by
      intro x hx
      exact hM x (List.mem_cons_of_mem m hx)
    let r := exitCarry P.reverse 1
    have hr : r≤1 := exit_bound P.reverse 1 (by decide)
      (fun x hx => hP x (List.mem_reverse.mp hx))
    have hcarry : (m+r)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,r] using hMr
    change m=9 ∨ m=10 ∨ m=11 at hset
    simp only [aligned_cons,List.headD_cons,Nat.add_zero]
    rcases hset with rfl|rfl|rfl
    · have hr1 : r=1 := by omega
      left
      change 9%10+(9+r)%10=9
      simp only [hr1,Nat.reduceAdd,Nat.reduceMod]
    · right
      change 10%10+(10+r)%10≤3
      omega
    · right
      change 11%10+(11+r)%10≤3
      omega

private theorem phase6_small_next_reverse_zero
    (V O : List Nat) (hV : bounded V) (hO : bounded O) (hVne : V≠[])
    (hv : V.headD 0=9 ∨ V.headD 0≤3)
    (hmap : phase6Residual V 12=O++[4]) :
    exitCarry O.reverse 0=0 := by
  cases O with
  | nil => rfl
  | cons o Z =>
    have hZ : bounded Z := by
      intro x hx
      exact hO x (List.mem_cons_of_mem o hx)
    have hz : exitCarry Z.reverse 0≤1 :=
      exit_bound Z.reverse 0 (by decide)
        (fun x hx => hZ x (List.mem_reverse.mp hx))
    cases V with
    | nil => exact False.elim (hVne rfl)
    | cons v W =>
      have hq : exitCarry (v::W).reverse 0≤1 :=
        exit_bound (v::W).reverse 0 (by decide)
          (fun x hx => hV x (List.mem_reverse.mp hx))
      have hpad : (12+exitCarry (v::W).reverse 0)%10=
          2+exitCarry (v::W).reverse 0 := by omega
      have hcell : (v+1)%10+(2+exitCarry (v::W).reverse 0)=o := by
        have hh := congrArg (fun T : List Nat => T.headD 0) hmap
        simpa only [phase6Residual,digits,List.cons_append,
          List.zipWith_cons_cons,List.headD_cons,Nat.reduceDiv,hpad] using hh
      have ho : o≤7 := by
        change v=9 ∨ v≤3 at hv
        rcases hv with h9|h3
        · simp only [h9,Nat.reduceAdd,Nat.reduceMod] at hcell
          omega
        · have hm : (v+1)%10=v+1 := Nat.mod_eq_of_lt (by omega)
          rw [hm] at hcell
          omega
      have hout : (o+exitCarry Z.reverse 0)/10=0 := by omega
      simpa only [List.reverse_cons,exit_append,exitCarry] using hout

private theorem five_source_carry
    (n c b v : Nat)
    (hrows : ThirteenTwelveSixteenEarlyNext.NineSourceRows 1 0 n c b v)
    (hn : n=5) : c=1 := by
  rcases hrows with hh|hh|hh|hh|hh|hh|hh|hh|hh
  all_goals rcases hh with ⟨hi,hr,hn,hc,hb,hv⟩
  all_goals omega

private theorem five_high_heads
    (n c d r : Nat) (hrows : SevenHighRows n c d r) (hn : n=5) :
    c=13 ∧ d=6 ∧ r=1 := by
  rcases hrows with hh|hh|hh|hh|hh|hh|hh
  all_goals rcases hh with ⟨hn,hc,hd,hr⟩
  all_goals omega

private theorem remaining_high_sources
    (n c b v : Nat)
    (hrows : ThirteenTwelveSixteenEarlyNext.NineSourceRows 1 0 n c b v)
    (hn : n≠5) :
    (n=6 ∨ n=7 ∨ n=8) ∧ (v=3 ∨ v=6 ∨ v=7 ∨ v=8) := by
  rcases hrows with hh|hh|hh|hh|hh|hh|hh|hh|hh
  all_goals rcases hh with ⟨hi,hr,hn,hc,hb,hv⟩
  all_goals omega

private theorem late_two_carry_one
    (h c g k j : Nat)
    (hrows : ThirteenTwelveSixteenNextHead.NineNextRows h c g k j)
    (hh : h=2) (hj : j≠9) : c=1 := by
  rcases hrows with hs|hs|hs|hs|hs|hs|hs|hs|hs
  all_goals rcases hs with ⟨hh,hc,hg,hk,hj⟩
  all_goals omega

/-- The remaining head5 row uses the actual phase2 and phase4 words.
The terminal16 bound gives the next phase4 source head at most13; the
same reverse inlet1 then forces the next N head to9,10,or11. -/
theorem five_opening_phase6_next_carry_zero
    (C D E N L H : List Nat) (e : Nat)
    (hC : bounded C) (hD : bounded D) (hE : bounded E)
    (hN : bounded N) (hL : bounded L) (hH : bounded H)
    (he : e=3 ∨ e=12)
    (hc : C.headD 0=13) (hd : D.headD 0=6) (hn : N.headD 0=5)
    (hDr : exitCarry D.tail.reverse 1=1) (hDf : exitCarry D 0=1)
    (hNr : exitCarry N.tail.reverse 1=1)
    (hfour : phase4Residual C 10=N++[10])
    (hthree : C=N152CarrySeparation.NeutralRunInverse.aligned D 0 1)
    (htwo : phase2Residual E e=D++[16])
    (hLimage : L=N152CarrySeparation.NeutralRunInverse.aligned N 1 1)
    (hLr : exitCarry L.reverse 0=1)
    (hsix : phase6Residual L 9=H++[4]) :
    H.headD 0=2 ∧ exitCarry H.tail.reverse 0=0 := by
  cases N with
  | nil => simp at hn
  | cons n M =>
    have hn5 : n=5 := by simpa only [List.headD_cons] using hn
    subst n
    have hM : bounded M := by
      intro x hx
      exact hN x (List.mem_cons_of_mem 5 hx)
    have hMr : exitCarry M.reverse 1=1 := by
      simpa only [List.tail_cons] using hNr
    cases D with
    | nil => simp at hd
    | cons d T =>
      have hd6 : d=6 := by simpa only [List.headD_cons] using hd
      subst d
      have hT : bounded T := by
        intro x hx
        exact hD x (List.mem_cons_of_mem 6 hx)
      have hTr : exitCarry T.reverse 1=1 := by
        simpa only [List.tail_cons] using hDr
      have hTf : exitCarry T 0=1 := by
        simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hDf
      have ht13 : T.headD 0≤13 :=
        phase2_six_tail_head_upper E T e hE he htwo
      cases C with
      | nil => simp at hc
      | cons c W =>
        have hc13 : c=13 := by simpa only [List.headD_cons] using hc
        subst c
        have hW : bounded W := by
          intro x hx
          exact hC x (List.mem_cons_of_mem 13 hx)
        have hWimage : W=N152CarrySeparation.NeutralRunInverse.aligned T 0 1 := by
          have hh := congrArg List.tail hthree
          simpa only [aligned_cons,List.tail_cons,Nat.reduceAdd,Nat.reduceDiv] using hh
        have hraw4 := ffba_sixteen_high_phase4_cons W 13 10 (by decide)
        have hWmap : phase4Residual W 13=M++[10] := by
          have hh := congrArg List.tail hfour
          simpa only [hraw4,List.cons_append,List.tail_cons] using hh
        obtain ⟨hMne,hMset⟩ := phase4_thirteen_tail_head W T M hW hT hM
          hTf hTr hMr ht13 hWimage hWmap
        let V := N152CarrySeparation.NeutralRunInverse.aligned M 0 1
        have hLword : L=12::V := by
          simpa only [aligned_cons,hMr,Nat.reduceAdd,Nat.reduceDiv,
            Nat.reduceMod,V] using hLimage
        have hV : bounded V := by
          intro x hx
          apply hL x
          rw [hLword]
          exact List.mem_cons_of_mem 12 hx
        have hVne : V≠[] := by
          intro hv
          cases M with
          | nil => exact hMne rfl
          | cons m P => simp [V,aligned_cons] at hv
        have hVhead : V.headD 0=9 ∨ V.headD 0≤3 :=
          aligned_small_next_head M hM hMr hMset
        have hrev : exitCarry (12::V).reverse 0=1 := by
          simpa only [hLword] using hLr
        have hhi : (digits (12::V).reverse 0).reverse=
            (12+exitCarry V.reverse 0)%10::(digits V.reverse 0).reverse := by
          simp only [List.reverse_cons,digits_append,digits,List.reverse_append,
            List.reverse_nil,List.nil_append,List.singleton_append]
        have hraw6 : phase6Residual (12::V) 9=2::phase6Residual V 12 := by
          simp only [phase6Residual,hrev,hhi,digits,exitCarry,List.cons_append,
            List.zipWith_cons_cons,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
            Nat.add_zero]
        have hfull : 2::phase6Residual V 12=H++[4] := by
          simpa only [hLword,hraw6] using hsix
        cases H with
        | nil =>
          have hh := congrArg (fun S : List Nat => S.headD 0) hfull
          simp at hh
        | cons h O =>
          have hh2 : h=2 := by
            have hh := congrArg (fun S : List Nat => S.headD 0) hfull
            simpa only [List.cons_append,List.headD_cons] using hh.symm
          have hO : bounded O := by
            intro x hx
            exact hH x (List.mem_cons_of_mem h hx)
          have hOmap : phase6Residual V 12=O++[4] := by
            have hh := congrArg List.tail hfull
            simpa only [List.cons_append,List.tail_cons] using hh
          have hOr := phase6_small_next_reverse_zero V O hV hO hVne hVhead hOmap
          exact ⟨hh2,hOr⟩

end OpeningSixteenFiveExclusion

private theorem original_sixteen_two_next_carry_one
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14])
    (V B : List Nat) (htrace : PhaseTenTwelveOneTwoFourTrace Q V B)
    (F7 : List Nat) (hrow7 : Q 7=8::13::12::F7)
    (h16 : F7.headD 0=16) (htwo : F7.tail.headD 0=2) :
    exitCarry F7.tail.tail.reverse 0=1 := by
  obtain ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,
    hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,
    p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,
    hU,hUne,h7word,hUr,hUf,h8fromU,h8f,
    hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour,hset,hFset,
    hlinked,hlate,hcorrelation,hBsecond,hsixteen,hnot⟩ :=
    returning_phase10_twelve_one_sixteen_second_ne_nine
      Q h R z hz hrow10 V B htrace
  have hid : F=F7 := by
    have hh := congrArg (fun S : List Nat => S.tail.tail.tail)
      (h7word.symm.trans hrow7)
    simpa only [hUword,List.tail_cons] using hh
  have hf16 : F.headD 0=16 := by simpa only [hid] using h16
  have hf2 : F.tail.headD 0=2 := by simpa only [hid] using htwo
  obtain ⟨hFtailne,hDten,hDtailne,hnext,hrows,hcarry⟩ := hsixteen hf16
  have hdnot : D.tail.headD 0≠9 := hnot hf16
  have hc1 : exitCarry F.tail.tail.reverse 0=1 :=
    OpeningSixteenFiveExclusion.late_two_carry_one
      (F.tail.headD 0) (exitCarry F.tail.tail.reverse 0)
      (E.tail.headD 0) (exitCarry E.tail.reverse 0) (D.tail.headD 0)
      hrows hf2 hdnot
  simpa only [hid] using hc1

theorem returning_phase10_twelve_one_sixteen_high_without_five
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
          (F7.headD 0=16 → ∃ L N, bounded L ∧ L≠[] ∧ bounded N ∧ N≠[] ∧
            K=9::L ∧ J=9::N ∧ exitCarry L.reverse 0=1 ∧
            PhaseSixSevenComplete.phase6Residual L 9=F7.tail++[4] ∧
            exitCarry F7.tail.reverse 0=0 ∧ F7.tail≠[] ∧
            L=N152CarrySeparation.NeutralRunInverse.aligned N 1 1 ∧
            exitCarry N 1=1 ∧ exitCarry N.reverse 1=0 ∧
            ThirteenTwelveSixteenEarlyNext.NineSourceRows
              1 0 (N.headD 0) (exitCarry N.tail.reverse 1)
              (L.headD 0) (F7.tail.headD 0) ∧
            OpeningSixteenHighPhaseFourRows.HighPhaseFourSevenRows C1 D1 E1 J N w s ∧
            N.headD 0≠5 ∧ (N.headD 0=6 ∨ N.headD 0=7 ∨ N.headD 0=8) ∧
            (F7.tail.headD 0=3 ∨ F7.tail.headD 0=6 ∨
              F7.tail.headD 0=7 ∨ F7.tail.headD 0=8)) := by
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
  have hhigh_refined : (F7.headD 0=16 → ∃ L N, bounded L ∧ L≠[] ∧ bounded N ∧ N≠[] ∧
            K=9::L ∧ J=9::N ∧ exitCarry L.reverse 0=1 ∧
            PhaseSixSevenComplete.phase6Residual L 9=F7.tail++[4] ∧
            exitCarry F7.tail.reverse 0=0 ∧ F7.tail≠[] ∧
            L=N152CarrySeparation.NeutralRunInverse.aligned N 1 1 ∧
            exitCarry N 1=1 ∧ exitCarry N.reverse 1=0 ∧
            ThirteenTwelveSixteenEarlyNext.NineSourceRows
              1 0 (N.headD 0) (exitCarry N.tail.reverse 1)
              (L.headD 0) (F7.tail.headD 0) ∧
            OpeningSixteenHighPhaseFourRows.HighPhaseFourSevenRows C1 D1 E1 J N w s ∧
            N.headD 0≠5 ∧ (N.headD 0=6 ∨ N.headD 0=7 ∨ N.headD 0=8) ∧
            (F7.tail.headD 0=3 ∨ F7.tail.headD 0=6 ∨
              F7.tail.headD 0=7 ∨ F7.tail.headD 0=8)) := by
    intro h16
    obtain ⟨L,N,hL,hLne,hN,hNne,hKword,hJword,hLr,hLmap,hFtailr,hFtailne,
      hLimage,hNf,hNr,hrows,hpeel⟩ := hhigh_rows h16
    have hnnot5 : N.headD 0≠5 := by
      intro hn5
      have hNtailr : exitCarry N.tail.reverse 1=1 :=
        OpeningSixteenFiveExclusion.five_source_carry
          (N.headD 0) (exitCarry N.tail.reverse 1)
          (L.headD 0) (F7.tail.headD 0) hrows hn5
      obtain ⟨hJ9,hw5,hs,C2,D2,k,E2,hC2,hC2ne,hD2,hD2ne,hE2,hE2ne,
        hC1word,hD1word,hE1word,hk,hmap4,hmap3,hmap2,hD2r,hD2f,htail⟩ := hpeel
      obtain ⟨C3,D3,e,E3,hC3,hC3ne,hD3,hD3ne,hE3,hE3ne,
        hC2word,hD2word,hE2word,he,hmap4tail,hmap3tail,hmap2tail,
        hD3r,hD3f,hC2f,hC2r,hlow,hE2f,hE2r,hsevenrows⟩ := htail
      have hheads : C3.headD 0=13 ∧ D3.headD 0=6 ∧
          exitCarry D3.tail.reverse 1=1 :=
        OpeningSixteenFiveExclusion.five_high_heads
          (N.headD 0) (C3.headD 0) (D3.headD 0)
          (exitCarry D3.tail.reverse 1) hsevenrows hn5
      obtain ⟨hf2,hcarry0⟩ :=
        OpeningSixteenFiveExclusion.five_opening_phase6_next_carry_zero
          C3 D3 E3 N L F7.tail e hC3 hD3 hE3 hN hL hF7tail he
          hheads.1 hheads.2.1 hn5 hheads.2.2 hD3f hNtailr
          hmap4tail hmap3tail hmap2tail hLimage hLr hLmap
      have hcarry1 := original_sixteen_two_next_carry_one
        Q h R z hz hrow10 V B12 htrace F7 hrow7 h16 hf2
      omega
    obtain ⟨hnset,hfset⟩ :=
      OpeningSixteenFiveExclusion.remaining_high_sources
        (N.headD 0) (exitCarry N.tail.reverse 1)
        (L.headD 0) (F7.tail.headD 0) hrows hnnot5
    exact ⟨L,N,hL,hLne,hN,hNne,hKword,hJword,hLr,hLmap,hFtailr,hFtailne,
      hLimage,hNf,hNr,hrows,hpeel,hnnot5,hnset,hfset⟩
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
    hsixteen_next,hhigh,hhigh_peel,hhigh_rows,hhigh_refined⟩

#print axioms OpeningSixteenFiveExclusion.five_opening_phase6_next_carry_zero
#print axioms returning_phase10_twelve_one_sixteen_high_without_five
end UniformCapLeftTailDynamics
