import P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveSixteenFollowingCarry

/-! A necessary same-word prefix in the late second-D twelve/carry-zero arm.
The complete phase10 and phase14 terminal words and actual ports remain. -/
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

namespace ThirteenTwelveSixteenTwelveZero

private theorem phase14_four_eight_ten_fourth_seventeen
    (U B : List Nat) (j : Nat) (Z : List Nat)
    (hU : bounded U) (hB : bounded B)
    (hUword : U=4::8::10::j::Z) (hjlo : 14≤j) (hjhi : j≤17)
    (hmap : phase14Prefix U=(11::B)++[16])
    (hBout : exitCarry B.tail.tail.reverse 1=1) :
    j=17 ∧ B.tail.tail.headD 0=9 ∧ exitCarry B.tail.tail.tail.reverse 1=1 := by
  have hZ : bounded Z := by
    intro x hx
    apply hU x
    rw [hUword]
    exact List.mem_cons_of_mem 4 (List.mem_cons_of_mem 8
      (List.mem_cons_of_mem 10 (List.mem_cons_of_mem j hx)))
  have hc : exitCarry Z.reverse 0≤1 :=
    exit_bound Z.reverse 0 (by decide)
      (fun x hx => hZ x (List.mem_reverse.mp hx))
  have hjr : exitCarry (j::Z).reverse 0=1 := by
    have hq : (j+exitCarry Z.reverse 0)/10=1 := by omega
    simpa only [List.reverse_cons,exit_append,exitCarry] using hq
  have hhi : (digits (4::8::10::j::Z).reverse 0).reverse=
      (4+exitCarry (8::10::j::Z).reverse 0)%10::
      (8+exitCarry (10::j::Z).reverse 0)%10::
      (10+exitCarry (j::Z).reverse 0)%10::
      (digits (j::Z).reverse 0).reverse := by
    simp only [ffba_sixteen_following_reverse_digits_cons]
  have hfourth : (phase14Prefix U).tail.tail.tail.headD 0=
      (j+1)%10+1 := by
    rw [hUword]
    simp only [phase14Prefix,hhi,digits,hjr,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,
      List.cons_append,List.zipWith_cons_cons,List.tail_cons,List.headD_cons]
  have hlen := congrArg List.length hmap
  rw [ffba_sixteen_following_phase14_length,hUword] at hlen
  simp only [List.length_cons,List.length_append,List.length_nil] at hlen
  have hBlen : 3≤B.length := by omega
  cases B with
  | nil =>
    have hbad : 3≤(0:Nat) := by simpa only [List.length_nil] using hBlen
    omega
  | cons b0 B1 =>
    cases B1 with
    | nil =>
      have hbad : 3≤(1:Nat) := by
        simpa only [List.length_cons,List.length_nil,Nat.reduceAdd] using hBlen
      omega
    | cons b1 B2 =>
      cases B2 with
      | nil =>
        have hbad : 3≤(2:Nat) := by
          simpa only [List.length_cons,List.length_nil,Nat.reduceAdd] using hBlen
        omega
      | cons b2 B3 =>
        have hh := congrArg (fun W : List Nat => W.tail.tail.tail.headD 0) hmap
        have hcell : (j+1)%10+1=b2 := by
          simpa only [hfourth,List.cons_append,List.tail_cons,List.headD_cons] using hh
        have hB3 : bounded B3 := by
          intro x hx
          exact hB x (List.mem_cons_of_mem b0
            (List.mem_cons_of_mem b1 (List.mem_cons_of_mem b2 hx)))
        have ht : exitCarry B3.reverse 1≤1 :=
          exit_bound B3.reverse 1 (by decide)
            (fun x hx => hB3 x (List.mem_reverse.mp hx))
        have hbr : (b2+exitCarry B3.reverse 1)/10=1 := by
          simpa only [List.tail_cons,List.reverse_cons,exit_append,exitCarry] using hBout
        have hj17 : j=17 := by omega
        have hb9 : b2=9 := by omega
        have ht1 : exitCarry B3.reverse 1=1 := by omega
        refine ⟨hj17,?_,?_⟩
        · simpa only [List.tail_cons,List.headD_cons] using hb9
        · simpa only [List.tail_cons] using ht1

/-- The full phase14 terminal and actual B reverse inlet force the upper
fourth source cell, its actual following carry, and the same B third cell. -/
theorem phase14_two_four_five_seven_eight_forced
    (V U B : List Nat) (f : Nat) (H : List Nat)
    (hV : bounded V) (hU : bounded U) (hB : bounded B)
    (hVword : V=2::4::5::f::H) (hf : f=7 ∨ f=8)
    (hUform : U=N152CarrySeparation.NeutralRunInverse.aligned V 0 0)
    (hmap : phase14Prefix U=(11::B)++[16])
    (hBout : exitCarry B.tail.tail.reverse 1=1) :
    f=8 ∧ exitCarry H.reverse 0=1 ∧ B.tail.tail.headD 0=9 ∧
      exitCarry B.tail.tail.tail.reverse 1=1 := by
  have hH : bounded H := by
    intro x hx
    apply hV x
    rw [hVword]
    exact List.mem_cons_of_mem 2 (List.mem_cons_of_mem 4
      (List.mem_cons_of_mem 5 (List.mem_cons_of_mem f hx)))
  have hc : exitCarry H.reverse 0≤1 :=
    exit_bound H.reverse 0 (by decide)
      (fun x hx => hH x (List.mem_reverse.mp hx))
  have hsmall : f+exitCarry H.reverse 0<10 := by omega
  have hf10 : f<10 := by omega
  have hfdiv : f/10=0 := Nat.div_eq_of_lt hf10
  have hr : exitCarry (f::H).reverse 0=0 := by
    have hq : (f+exitCarry H.reverse 0)/10=0 := Nat.div_eq_of_lt hsmall
    simpa only [List.reverse_cons,exit_append,exitCarry] using hq
  let j := 2*f+exitCarry H.reverse 0
  have hjlo : 14≤j := by dsimp only [j]; omega
  have hjhi : j≤17 := by dsimp only [j]; omega
  have hcell : f%10+(f+exitCarry H.reverse 0)%10=j := by
    rw [Nat.mod_eq_of_lt hf10,Nat.mod_eq_of_lt hsmall]
    dsimp only [j]
    omega
  have h5r : exitCarry (5::f::H).reverse 0=0 := by
    have hq : (5+exitCarry (f::H).reverse 0)/10=0 := by
      simpa only [hr,Nat.reduceAdd,Nat.reduceDiv]
    simpa only [List.reverse_cons,exit_append,exitCarry] using hq
  have h4r : exitCarry (4::5::f::H).reverse 0=0 := by
    have hq : (4+exitCarry (5::f::H).reverse 0)/10=0 := by
      simpa only [h5r,Nat.reduceAdd,Nat.reduceDiv]
    simpa only [List.reverse_cons,exit_append,exitCarry] using hq
  have hshape : U=4::8::10::j::
      N152CarrySeparation.NeutralRunInverse.aligned H 0 0 := by
    have hh := hUform
    rw [hVword] at hh
    simpa only [aligned_cons,h4r,h5r,hr,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,hcell,hfdiv] using hh
  have hout := phase14_four_eight_ten_fourth_seventeen
    U B j (N152CarrySeparation.NeutralRunInverse.aligned H 0 0)
      hU hB hshape hjlo hjhi hmap hBout
  have hj17 : j=17 := hout.1
  have hf8 : f=8 := by dsimp only [j] at hj17; omega
  have hc1 : exitCarry H.reverse 0=1 := by dsimp only [j] at hj17; omega
  exact ⟨hf8,hc1,hout.2.1,hout.2.2⟩


private theorem following_zero_twelve_aligned_source
    (D A T : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hd10 : D.headD 0=10) (hd12 : D.tail.headD 0=12)
    (hrr : exitCarry D.tail.tail.reverse 1=0)
    (hfull : A++[z,14]=N152CarrySeparation.NeutralRunInverse.aligned D 1 1)
    (hTi : T=residualImage A 8 z) (hTf : exitCarry T 1=1) :
    ∃ H A2, D=10::12::H ∧ exitCarry H.reverse 1=0 ∧
      A=2::5::A2 ∧
      A2++[z,14]=N152CarrySeparation.NeutralRunInverse.aligned H 1 1 := by
  cases D with
  | nil =>
    have hbad : (0:Nat)=10 := by simpa only [List.headD_nil] using hd10
    omega
  | cons d L =>
    have hd : d=10 := by simpa only [List.headD_cons] using hd10
    subst d
    cases L with
    | nil =>
      have hbad : (0:Nat)=12 := by
        simpa only [List.tail_cons,List.headD_nil] using hd12
      omega
    | cons n H =>
      have hn : n=12 := by simpa only [List.tail_cons,List.headD_cons] using hd12
      subst n
      have hHr : exitCarry H.reverse 1=0 := by
        simpa only [List.tail_cons] using hrr
      have h12r : exitCarry (12::H).reverse 1=1 := by
        simp only [List.reverse_cons,exit_append,exitCarry,hHr,
          Nat.reduceAdd,Nat.reduceDiv]
      have hword : A++[z,14]=2::5::
          N152CarrySeparation.NeutralRunInverse.aligned H 1 1 := by
        simpa only [aligned_cons,h12r,hHr,Nat.reduceAdd,Nat.reduceDiv,
          Nat.reduceMod] using hfull
      cases A with
      | nil =>
        have hh := congrArg (fun W : List Nat => W.headD 0) hword
        simp only [List.nil_append,List.headD_cons] at hh
        omega
      | cons b P =>
        have hb : b=2 := by
          have hh := congrArg (fun W : List Nat => W.headD 0) hword
          simpa only [List.cons_append,List.headD_cons] using hh
        subst b
        cases P with
        | nil =>
          have hz5 : z=5 := by
            have hh := congrArg (fun W : List Nat => W.tail.headD 0) hword
            simpa only [List.cons_append,List.nil_append,List.tail_cons,
              List.headD_cons] using hh
          subst z
          have hTsingle : T=[10,7] := by
            simpa only [residualImage,digits,exitCarry,List.reverse_cons,
              List.reverse_nil,List.cons_append,List.nil_append,
              List.zipWith_cons_cons,List.zipWith_nil_left,
              Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hTi
          have hbad : (0:Nat)=1 := by
            simpa only [hTsingle,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hTf
          omega
        | cons b A2 =>
          have hb : b=5 := by
            have hh := congrArg (fun W : List Nat => W.tail.headD 0) hword
            simpa only [List.cons_append,List.tail_cons,List.headD_cons] using hh
          subst b
          have hrest : A2++[z,14]=
              N152CarrySeparation.NeutralRunInverse.aligned H 1 1 := by
            have hh := congrArg (fun W : List Nat => W.tail.tail) hword
            simpa only [List.cons_append,List.tail_cons] using hh
          exact ⟨H,A2,rfl,hHr,rfl,hrest⟩

private theorem residual_two_five_full
    (A2 T : List Nat) (z : Nat) (hz : z=5 ∨ z=14) (hA2 : bounded A2)
    (hTword : T=residualImage (2::5::A2) 8 z) :
    T=10::7::residualImage A2 5 z := by
  have hzbit : (z+1)/10≤1 := by rcases hz with rfl|rfl <;> decide
  have hc : exitCarry A2.reverse ((z+1)/10)≤1 :=
    exit_bound A2.reverse ((z+1)/10) hzbit
      (fun x hx => hA2 x (List.mem_reverse.mp hx))
  have h5r : exitCarry (5::A2).reverse ((z+1)/10)=0 := by
    have hq : (5+exitCarry A2.reverse ((z+1)/10))/10=0 := by omega
    simpa only [List.reverse_cons,exit_append,exitCarry] using hq
  have h2r : exitCarry (2::5::A2).reverse ((z+1)/10)=0 := by
    have hq : (2+exitCarry (5::A2).reverse ((z+1)/10))/10=0 := by
      simpa only [h5r,Nat.reduceAdd,Nat.reduceDiv]
    simpa only [List.reverse_cons,exit_append,exitCarry] using hq
  have hhi : (digits (2::5::A2).reverse ((z+1)/10)).reverse=
      2::(5+exitCarry A2.reverse ((z+1)/10))%10::
      (digits A2.reverse ((z+1)/10)).reverse := by
    simp only [ffba_sixteen_following_reverse_digits_cons,h5r,
      Nat.reduceAdd,Nat.reduceMod]
  simpa only [residualImage,hhi,digits,exitCarry,h2r,Nat.reduceAdd,
    Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,List.cons_append,
    List.zipWith_cons_cons] using hTword

private theorem ten_seven_phase12_fourth
    (T W V P : List Nat) (hT : bounded T) (hW : bounded W)
    (hTword : T=10::7::P) (hTr : exitCarry T.tail.reverse 1=0)
    (hWword : W=N152CarrySeparation.NeutralRunInverse.aligned T 1 1)
    (hVword : V=phase12Prefix (0::4::W)) :
    V.tail.tail.tail.headD 0=7+exitCarry P.reverse 1 ∧
      (V.tail.tail.tail.headD 0=7 ∨ V.tail.tail.tail.headD 0=8) := by
  have hP : bounded P := by
    intro x hx
    apply hT x
    rw [hTword]
    exact List.mem_cons_of_mem 10 (List.mem_cons_of_mem 7 hx)
  have h7r : exitCarry (7::P).reverse 1=0 := by
    simpa only [hTword,List.tail_cons] using hTr
  let c := exitCarry P.reverse 1
  have hc : c≤1 := exit_bound P.reverse 1 (by decide)
    (fun x hx => hP x (List.mem_reverse.mp hx))
  let w := (7+1)%10+(7+c)%10
  have hw : w=15+c := by dsimp only [w]; omega
  let K := N152CarrySeparation.NeutralRunInverse.aligned P 0 1
  have hWcons : W=1::w::K := by
    simpa only [hTword,aligned_cons,h7r,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,w,K,c] using hWword
  have hK : bounded K := by
    intro x hx
    apply hW x
    rw [hWcons]
    exact List.mem_cons_of_mem 1 (List.mem_cons_of_mem w hx)
  have hKr : exitCarry K.reverse 0≤1 :=
    exit_bound K.reverse 0 (by decide)
      (fun x hx => hK x (List.mem_reverse.mp hx))
  have hwr : exitCarry (w::K).reverse 0=1 := by
    have hq : (w+exitCarry K.reverse 0)/10=1 := by omega
    simpa only [List.reverse_cons,exit_append,exitCarry] using hq
  have hwm : w%10=w-10 := by omega
  have hvalue : V.tail.tail.tail.headD 0=(w-10)+2 := by
    simpa only [hVword,hWcons,hwr,hwm,Nat.reduceAdd,Nat.reduceMod] using
      ffba_sixteen_following_phase12_fourth_zero_four_one w K
  have hvalue' : V.tail.tail.tail.headD 0=7+c := by omega
  have hcases : V.tail.tail.tail.headD 0=7 ∨ V.tail.tail.tail.headD 0=8 := by omega
  exact ⟨hvalue',hcases⟩

private theorem same_two_four_five_seven_eight_forced
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (V B : List Nat) (htrace : PhaseTenTwelveOneTwoFourTrace Q V B)
    (hVbound : bounded (Q 13))
    (hthird5 : (Q 13).tail.tail.headD 0=5)
    (hfourth : (Q 13).tail.tail.tail.headD 0=7 ∨
      (Q 13).tail.tail.tail.headD 0=8) :
    (Q 13).tail.tail.tail.headD 0=8 ∧
      exitCarry (Q 13).tail.tail.tail.tail.reverse 0=1 ∧
      B.tail.headD 0=9 ∧ B.tail.tail.headD 0=9 ∧
      exitCarry B.tail.tail.tail.reverse 1=1 := by
  rcases htrace with
    ⟨hrow13,hrow14,hB12,htrace15,hlater,hearly,hthird,hhead2,hsecond4,hrest⟩
  rcases htrace15 with ⟨hends,h16,_⟩
  rcases hends with ⟨_,_,_,hmap14,_,_⟩
  rcases h16 with ⟨hB,_,hrow15,_⟩
  have hmap : phase14Prefix (Q 14)=(11::B)++[16] := by
    simpa only [hrow14,hrow15] using hmap14
  have h14 := h 14 (by decide)
  change Accept (leftFrame (tableFrame 14) 0 8 16)
    (Q 14++[8,8]) (Q 15++[16,16]) at h14
  have hU : bounded (Q 14) := by
    intro x hx
    exact h14.1 x (List.mem_append_left _ hx)
  have hUform :
      Q 14=N152CarrySeparation.NeutralRunInverse.aligned (Q 13) 0 0 := by
    simpa only [hrow13] using hrow14
  have hprefix : ∃ f H, Q 13=2::4::5::f::H ∧ (f=7 ∨ f=8) := by
    cases hword : Q 13 with
    | nil =>
      have hbad : (0:Nat)=2 := by
        simpa only [hword,List.headD_nil] using hhead2
      omega
    | cons a P =>
      have ha : a=2 := by
        simpa only [hword,List.headD_cons] using hhead2
      subst a
      cases P with
      | nil =>
        have hbad : (0:Nat)=4 := by
          simpa only [hword,List.tail_cons,List.headD_nil] using hsecond4
        omega
      | cons b L =>
        have hb : b=4 := by
          simpa only [hword,List.tail_cons,List.headD_cons] using hsecond4
        subst b
        cases L with
        | nil =>
          have hbad : (0:Nat)=5 := by
            simpa only [hword,List.tail_cons,List.headD_nil] using hthird5
          omega
        | cons c M =>
          have hc : c=5 := by
            simpa only [hword,List.tail_cons,List.headD_cons] using hthird5
          subst c
          cases M with
          | nil =>
            have hbad : (0:Nat)=7 ∨ (0:Nat)=8 := by
              simpa only [hword,List.tail_cons,List.headD_nil] using hfourth
            omega
          | cons f H =>
            have hf : f=7 ∨ f=8 := by
              simpa only [hword,List.tail_cons,List.headD_cons] using hfourth
            exact ⟨f,H,rfl,hf⟩
  obtain ⟨f,H,hVword,hf⟩ := hprefix
  have hH : bounded H := by
    intro x hx
    apply hVbound x
    rw [hVword]
    exact List.mem_cons_of_mem 2 (List.mem_cons_of_mem 4
      (List.mem_cons_of_mem 5 (List.mem_cons_of_mem f hx)))
  have hc : exitCarry H.reverse 0≤1 :=
    exit_bound H.reverse 0 (by decide)
      (fun x hx => hH x (List.mem_reverse.mp hx))
  have hfzero : exitCarry (f::H).reverse 0=0 := by
    have hq : (f+exitCarry H.reverse 0)/10=0 := Nat.div_eq_of_lt (by omega)
    simpa only [List.reverse_cons,exit_append,exitCarry] using hq
  have hVreverse : exitCarry (Q 13).tail.tail.tail.reverse 0=0 := by
    simpa only [hVword,List.tail_cons] using hfzero
  change HeadTwoThirdState ((Q 13).tail.headD 0)
    ((Q 13).tail.tail.headD 0) (exitCarry (Q 13).tail.tail.tail.reverse 0)
    ((Q 14).tail.tail.headD 0) (exitCarry (Q 14).tail.tail.reverse 0)
    (B.tail.headD 0) at hthird
  have hB9 := ffba_sixteen_following_third_five_carry_zero_second_nine
    _ _ _ _ _ _ hthird hsecond4 hthird5 hVreverse
  have hone := ffba_sixteen_following_source_nine_carry_one
    _ _ _ _ _ _ hlater.2.2.2.1 hB9
  have hforced := phase14_two_four_five_seven_eight_forced
    (Q 13) (Q 14) B f H hVbound hU hB hVword hf hUform hmap hone
  refine ⟨?_,?_,hB9,hforced.2.2.1,hforced.2.2.2⟩
  · simpa only [hVword,List.tail_cons,List.headD_cons] using hforced.1
  · simpa only [hVword,List.tail_cons] using hforced.2.1

private theorem twelve_zero_forced
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (V B : List Nat) (htrace : PhaseTenTwelveOneTwoFourTrace Q V B)
    (A D T W : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hA : bounded A) (hT : bounded T) (hW : bounded W)
    (hV : bounded (Q 13))
    (hd10 : D.headD 0=10) (hd12 : D.tail.headD 0=12)
    (hrr : exitCarry D.tail.tail.reverse 1=0)
    (hfull : A++[z,14]=N152CarrySeparation.NeutralRunInverse.aligned D 1 1)
    (hTi : T=residualImage A 8 z) (hTf : exitCarry T 1=1)
    (hTr : exitCarry T.tail.reverse 1=0)
    (hWword : W=N152CarrySeparation.NeutralRunInverse.aligned T 1 1)
    (hVword : Q 13=phase12Prefix (0::4::W))
    (hthird5 : (Q 13).tail.tail.headD 0=5) :
    T.tail.headD 0=7 ∧ exitCarry T.tail.tail.reverse 1=1 ∧
      (Q 13).tail.tail.tail.headD 0=8 ∧
      exitCarry (Q 13).tail.tail.tail.tail.reverse 0=1 ∧
      B.tail.headD 0=9 ∧ B.tail.tail.headD 0=9 ∧
      exitCarry B.tail.tail.tail.reverse 1=1 := by
  obtain ⟨H,A2,hDword,hHr,hAword,hAtail⟩ :=
    following_zero_twelve_aligned_source
      D A T z hz hd10 hd12 hrr hfull hTi hTf
  have hA2 : bounded A2 := by
    intro x hx
    apply hA x
    rw [hAword]
    exact List.mem_cons_of_mem 2 (List.mem_cons_of_mem 5 hx)
  let P := residualImage A2 5 z
  have hTword : T=10::7::P :=
    residual_two_five_full A2 T z hz hA2 (by simpa only [hAword] using hTi)
  have hphase12 := ten_seven_phase12_fourth
    T W (Q 13) P hT hW hTword hTr hWword hVword
  have hforced := same_two_four_five_seven_eight_forced
    Q h V B htrace hV hthird5 hphase12.2
  have hPr : exitCarry P.reverse 1=1 := by
    have heq := hphase12.1
    have hfourth8 := hforced.1
    omega
  refine ⟨?_,?_,hforced.1,hforced.2.1,hforced.2.2.1,
    hforced.2.2.2.1,hforced.2.2.2.2⟩
  · simp only [hTword,List.tail_cons,List.headD_cons]
  · simpa only [hTword,List.tail_cons] using hPr

end ThirteenTwelveSixteenTwelveZero

/-- Preserve the complete original late trace and append only the conditional
second-D twelve/carry-zero necessity on those same witnesses. -/
theorem returning_phase10_twelve_one_sixteen_twelve_zero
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
            exitCarry B.tail.tail.tail.reverse 1=1) := by
  obtain ⟨hs,hv⟩ := returning_phase10_twelve_one_phase7_thirteen_twelve
    Q h R z hz hrow10 V B htrace
  obtain ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,
    hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,
    p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,
    hU,hUne,h7word,hUr,hUf,h8fromU,h8f,
    hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour,hset,hFset,hlinked,hlate,hcorrelation,hBsecond,hsixteen,hnotnine,hfollowing⟩ :=
    returning_phase10_twelve_one_sixteen_following_carry
      Q h R z hz hrow10 V B htrace
  have hu13 : u=13 := by
    simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hs
  have hv12 : v=12 := by
    simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hv
  have hp15 : p=15 :=
    ffba_sixteen_following_thirteen_twelve_front_first
      p b a x k (exitCarry (x::E).reverse 0) u v
      (exitCarry (v::F).reverse 0) (exitCarry F.reverse 0) l hfour hu13 hv12
  have h9head : (Q 9).headD 0=15 := by
    simpa only [h9word,List.headD_cons] using hp15
  have hports := ffba_sixteen_following_fifteen_source_front
    (Q 9) (A++[z,14]) D r s hfront9 h9head
  have hTi8 : T=residualImage A 8 z := by
    simpa only [hports.1] using hTi
  let W := N152CarrySeparation.NeutralRunInverse.aligned T 1 1
  have hrow12' : Q 12=(0::4::W)++[2] := h12
  obtain ⟨hU12,h13,h13bound,h13f,h13r,h14⟩ :=
    returning_phase12_two_fourteen_prefix Q h (0::4::W) hrow12'
  have hW : bounded W := by
    intro x hx
    exact hU12 x (List.mem_cons_of_mem 0 (List.mem_cons_of_mem 4 hx))
  have htwelve : (F.headD 0=16 → D.tail.headD 0=12 →
            exitCarry D.tail.tail.reverse 1=0 →
            T.tail.headD 0=7 ∧ exitCarry T.tail.tail.reverse 1=1 ∧
            (Q 13).tail.tail.tail.headD 0=8 ∧
            exitCarry (Q 13).tail.tail.tail.tail.reverse 0=1 ∧
            B.tail.headD 0=9 ∧ B.tail.tail.headD 0=9 ∧
            exitCarry B.tail.tail.tail.reverse 1=1) := by
    intro hF16 hd12 hzero
    have hd10 : D.headD 0=10 := (hsixteen hF16).2.1
    have hlate10 := ffba_sixteen_following_late_ten_ports
      _ _ _ _ _ _ _ hcorrelation hd10
    exact ThirteenTwelveSixteenTwelveZero.twelve_zero_forced
      Q h V B hold A D T W z hz hA hT hW h13bound hd10 hd12 hzero
      hports.2 hTi8 hTf hlate10.2.1 rfl h13 hlate10.2.2
  exact ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,hU,hUne,h7word,hUr,hUf,h8fromU,h8f,hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour,hset,hFset,hlinked,hlate,hcorrelation,hBsecond,hsixteen,hnotnine,hfollowing,htwelve⟩

#print axioms ThirteenTwelveSixteenTwelveZero.phase14_two_four_five_seven_eight_forced
#print axioms returning_phase10_twelve_one_sixteen_twelve_zero
end UniformCapLeftTailDynamics
