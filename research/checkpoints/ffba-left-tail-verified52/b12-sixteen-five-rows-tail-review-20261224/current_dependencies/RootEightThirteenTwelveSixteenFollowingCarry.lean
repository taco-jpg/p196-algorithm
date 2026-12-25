import P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveSixteenNineExclusion

/-! Retain the same F16 witnesses and restrict the actual following reverse carry
in the surviving second-D eleven and thirteen branches. Source-only. -/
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

namespace ThirteenTwelveSixteenFollowingCarry

macro "ffba_sixteen_following_reverse_digits_cons" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveSixteenNineExclusion
    `UniformCapLeftTailDynamics.ThirteenTwelveSixteenNineExclusion.reverse_digits_cons))

macro "ffba_sixteen_following_phase14_length" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveSixteenNineExclusion
    `UniformCapLeftTailDynamics.ThirteenTwelveSixteenNineExclusion.phase14_length))

macro "ffba_sixteen_following_third_five_carry_zero_second_nine" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveSixteenNineExclusion
    `UniformCapLeftTailDynamics.ThirteenTwelveSixteenNineExclusion.third_five_carry_zero_second_nine))

macro "ffba_sixteen_following_source_nine_carry_one" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveSixteenNineExclusion
    `UniformCapLeftTailDynamics.ThirteenTwelveSixteenNineExclusion.source_nine_carry_one))

macro "ffba_sixteen_following_phase12_fourth_zero_four_one" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveSixteenNineExclusion
    `UniformCapLeftTailDynamics.ThirteenTwelveSixteenNineExclusion.phase12_fourth_zero_four_one))

macro "ffba_sixteen_following_late_ten_ports" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveSixteenNineExclusion
    `UniformCapLeftTailDynamics.ThirteenTwelveSixteenNineExclusion.late_ten_ports))

macro "ffba_sixteen_following_fifteen_source_front" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveSixteenNineExclusion
    `UniformCapLeftTailDynamics.ThirteenTwelveSixteenNineExclusion.fifteen_source_front))

macro "ffba_sixteen_following_thirteen_twelve_front_first" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveSixteenNineExclusion
    `UniformCapLeftTailDynamics.ThirteenTwelveSixteenNineExclusion.thirteen_twelve_front_first))

private theorem phase14_four_eight_ten_following_fourth
    (U B : List Nat) (j : Nat) (Z : List Nat)
    (hU : bounded U) (hB : bounded B)
    (hUword : U=4::8::10::j::Z)
    (hjlo : 10≤j) (hjhi : j≤15)
    (hmap : phase14Prefix U=(11::B)++[16]) :
    exitCarry B.tail.tail.reverse 1=0 := by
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
    have hbad : 3≤(0:Nat) := by
      simpa only [List.length_nil] using hBlen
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
        have hb2 : b2≤7 := by omega
        have hB3 : bounded B3 := by
          intro x hx
          exact hB x (List.mem_cons_of_mem b0
            (List.mem_cons_of_mem b1 (List.mem_cons_of_mem b2 hx)))
        have htail : exitCarry B3.reverse 1≤1 :=
          exit_bound B3.reverse 1 (by decide)
            (fun x hx => hB3 x (List.mem_reverse.mp hx))
        have hq : (b2+exitCarry B3.reverse 1)/10=0 :=
          Nat.div_eq_of_lt (by omega)
        have hout : exitCarry (b2::B3).reverse 1=0 := by
          simpa only [List.reverse_cons,exit_append,exitCarry] using hq
        simpa only [List.tail_cons] using hout

private theorem aligned_two_four_five_five_six
    (V U B : List Nat) (f : Nat) (H : List Nat)
    (hV : bounded V) (hU : bounded U) (hB : bounded B)
    (hVword : V=2::4::5::f::H) (hf : f=5 ∨ f=6)
    (hUform : U=N152CarrySeparation.NeutralRunInverse.aligned V 0 0)
    (hmap : phase14Prefix U=(11::B)++[16]) :
    exitCarry (f::H).reverse 0=0 ∧ exitCarry B.tail.tail.reverse 1=0 := by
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
  have hjlo : 10≤j := by dsimp only [j]; omega
  have hjhi : j≤15 := by dsimp only [j]; omega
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
  exact ⟨hr,phase14_four_eight_ten_following_fourth
    U B j (N152CarrySeparation.NeutralRunInverse.aligned H 0 0)
      hU hB hshape hjlo hjhi hmap⟩


private theorem following_one_aligned_source
    (D A : List Nat) (z j a : Nat) (hz : z=5 ∨ z=14)
    (hj : j=11 ∨ j=13) (ha : a=(j+1)%10+(j+1)%10)
    (hd10 : D.headD 0=10) (hdj : D.tail.headD 0=j)
    (hrr : exitCarry D.tail.tail.reverse 1=1)
    (hfull : A++[z,14]=N152CarrySeparation.NeutralRunInverse.aligned D 1 1) :
    ∃ H A2, D=10::j::H ∧ exitCarry H.reverse 1=1 ∧
      A=2::a::A2 ∧
      A2++[z,14]=N152CarrySeparation.NeutralRunInverse.aligned H 1 1 := by
  have ha48 : a=4 ∨ a=8 := by
    rcases hj with rfl|rfl
    · left
      simpa only [Nat.reduceAdd,Nat.reduceMod] using ha
    · right
      simpa only [Nat.reduceAdd,Nat.reduceMod] using ha
  have hjdiv : (j+1)/10=1 := by
    rcases hj with rfl|rfl <;> decide
  cases D with
  | nil =>
    have hbad : (0:Nat)=10 := by
      simpa only [List.headD_nil] using hd10
    omega
  | cons d L =>
    have hd : d=10 := by simpa only [List.headD_cons] using hd10
    subst d
    cases L with
    | nil =>
      have hbad : (0:Nat)=j := by
        simpa only [List.tail_cons,List.headD_nil] using hdj
      omega
    | cons n H =>
      have hn : n=j := by simpa only [List.tail_cons,List.headD_cons] using hdj
      subst n
      have hHr : exitCarry H.reverse 1=1 := by
        simpa only [List.tail_cons] using hrr
      have hJr : exitCarry (j::H).reverse 1=1 := by
        simpa only [List.reverse_cons,exit_append,exitCarry,hHr] using hjdiv
      have hword : A++[z,14]=2::a::
          N152CarrySeparation.NeutralRunInverse.aligned H 1 1 := by
        simpa only [aligned_cons,hJr,hHr,hjdiv,Nat.reduceAdd,Nat.reduceDiv,
          Nat.reduceMod,←ha] using hfull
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
          have hh := congrArg (fun W : List Nat => W.tail.headD 0) hword
          simp only [List.cons_append,List.nil_append,List.tail_cons,List.headD_cons] at hh
          omega
        | cons b A2 =>
          have hb : b=a := by
            have hh := congrArg (fun W : List Nat => W.tail.headD 0) hword
            simpa only [List.cons_append,List.tail_cons,List.headD_cons] using hh
          subst b
          have hrest : A2++[z,14]=
              N152CarrySeparation.NeutralRunInverse.aligned H 1 1 := by
            have hh := congrArg (fun W : List Nat => W.tail.tail) hword
            simpa only [List.cons_append,List.tail_cons] using hh
          exact ⟨H,A2,rfl,hHr,rfl,hrest⟩

private theorem residual_two_middle_second
    (A2 T : List Nat) (z a : Nat) (hz : z=5 ∨ z=14) (ha : a=4 ∨ a=8)
    (hA2 : bounded A2)
    (hTword : T=residualImage (2::a::A2) 8 z) :
    T.tail.headD 0=a+2 := by
  have hzbit : (z+1)/10≤1 := by rcases hz with rfl|rfl <;> decide
  have hc : exitCarry A2.reverse ((z+1)/10)≤1 :=
    exit_bound A2.reverse ((z+1)/10) hzbit
      (fun x hx => hA2 x (List.mem_reverse.mp hx))
  have hAr : exitCarry (a::A2).reverse ((z+1)/10)=0 := by
    have hq : (a+exitCarry A2.reverse ((z+1)/10))/10=0 := by omega
    simpa only [List.reverse_cons,exit_append,exitCarry] using hq
  have hamod : a%10=a := Nat.mod_eq_of_lt (by omega)
  have hhi : (digits (2::a::A2).reverse ((z+1)/10)).reverse=
      2::(digits (a::A2).reverse ((z+1)/10)).reverse := by
    simp only [ffba_sixteen_following_reverse_digits_cons,hAr,
      Nat.reduceAdd,Nat.reduceMod]
  simp only [hTword,residualImage,digits,hhi,hamod,Nat.reduceAdd,Nat.reduceDiv,
    Nat.reduceMod,Nat.add_zero,List.cons_append,List.zipWith_cons_cons,
    List.tail_cons,List.headD_cons]

private theorem reverse_zero_head_upper (L : List Nat)
    (hr : exitCarry L.reverse 1=0) : L.headD 0≤9 := by
  cases L with
  | nil => simpa only [List.headD_nil] using (by decide : (0:Nat)≤9)
  | cons x X =>
    have hx : (x+exitCarry X.reverse 1)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hr
    simpa only [List.headD_cons] using (show x≤9 by omega)

private theorem nonzero_bit_one (c : Nat) (hc : c≤1) (hn : c≠0) : c=1 := by
  omega

private theorem ten_six_phase12_fourth
    (T W V : List Nat) (hT : bounded T) (hW : bounded W)
    (h10 : T.headD 0=10) (h6 : T.tail.headD 0=6)
    (hTr : exitCarry T.tail.reverse 1=0)
    (hWword : W=N152CarrySeparation.NeutralRunInverse.aligned T 1 1)
    (hVword : V=phase12Prefix (0::4::W)) :
    V.tail.tail.tail.headD 0=5 ∨ V.tail.tail.tail.headD 0=6 := by
  cases T with
  | nil =>
    have hbad : (0:Nat)=10 := by
      simpa only [List.headD_nil] using h10
    omega
  | cons t L =>
    have ht : t=10 := by simpa only [List.headD_cons] using h10
    subst t
    cases L with
    | nil =>
      have hbad : (0:Nat)=6 := by
        simpa only [List.tail_cons,List.headD_nil] using h6
      omega
    | cons n P =>
      have hn : n=6 := by simpa only [List.tail_cons,List.headD_cons] using h6
      subst n
      have hPr : exitCarry (6::P).reverse 1=0 := by
        simpa only [List.tail_cons] using hTr
      have hP : bounded P := by
        intro x hx
        exact hT x (List.mem_cons_of_mem 10 (List.mem_cons_of_mem 6 hx))
      let c := exitCarry P.reverse 1
      have hc : c≤1 := exit_bound P.reverse 1 (by decide)
        (fun x hx => hP x (List.mem_reverse.mp hx))
      let w := (6+1)%10+(6+c)%10
      have hw : w=13 ∨ w=14 := by dsimp only [w]; omega
      let K := N152CarrySeparation.NeutralRunInverse.aligned P 0 1
      have hWcons : W=1::w::K := by
        simpa only [aligned_cons,hPr,Nat.reduceAdd,Nat.reduceDiv,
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
      omega

private theorem same_two_four_five_five_six_impossible
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (V B : List Nat) (htrace : PhaseTenTwelveOneTwoFourTrace Q V B)
    (hVbound : bounded (Q 13))
    (hthird5 : (Q 13).tail.tail.headD 0=5)
    (hfourth : (Q 13).tail.tail.tail.headD 0=5 ∨
      (Q 13).tail.tail.tail.headD 0=6) : False := by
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
  have hprefix : ∃ f H, Q 13=2::4::5::f::H ∧ (f=5 ∨ f=6) := by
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
            have hbad : (0:Nat)=5 ∨ (0:Nat)=6 := by
              simpa only [hword,List.tail_cons,List.headD_nil] using hfourth
            omega
          | cons f H =>
            have hf : f=5 ∨ f=6 := by
              simpa only [hword,List.tail_cons,List.headD_cons] using hfourth
            exact ⟨f,H,rfl,hf⟩
  obtain ⟨f,H,hVword,hf⟩ := hprefix
  have hzero := aligned_two_four_five_five_six
    (Q 13) (Q 14) B f H hVbound hU hB hVword hf hUform hmap
  have hVreverse : exitCarry (Q 13).tail.tail.tail.reverse 0=0 := by
    simpa only [hVword,List.tail_cons] using hzero.1
  change HeadTwoThirdState ((Q 13).tail.headD 0)
    ((Q 13).tail.tail.headD 0) (exitCarry (Q 13).tail.tail.tail.reverse 0)
    ((Q 14).tail.tail.headD 0) (exitCarry (Q 14).tail.tail.reverse 0)
    (B.tail.headD 0) at hthird
  have hB9 := ffba_sixteen_following_third_five_carry_zero_second_nine
    _ _ _ _ _ _ hthird hsecond4 hthird5 hVreverse
  have hone := ffba_sixteen_following_source_nine_carry_one _ _ _ _ _ _ hlater.2.2.2.1 hB9
  exact (by decide : (0:Nat)≠1) (hzero.2.symm.trans hone)



private theorem bounded_two_tails (D : List Nat) (hD : bounded D) :
    bounded D.tail.tail := by
  cases D with
  | nil =>
    intro x hx
    simp only [List.tail_nil,List.not_mem_nil] at hx
  | cons a P =>
    cases P with
    | nil =>
      intro x hx
      simp only [List.tail_cons,List.tail_nil,List.not_mem_nil] at hx
    | cons b X =>
      intro x hx
      have hx' : x∈X := by simpa only [List.tail_cons] using hx
      exact hD x (List.mem_cons_of_mem a (List.mem_cons_of_mem b hx'))

private theorem eleven_following_one_impossible
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (V B : List Nat) (htrace : PhaseTenTwelveOneTwoFourTrace Q V B)
    (A D T W : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hA : bounded A) (hT : bounded T) (hW : bounded W)
    (hV : bounded (Q 13))
    (hd10 : D.headD 0=10) (hd11 : D.tail.headD 0=11)
    (hrr : exitCarry D.tail.tail.reverse 1=1)
    (hfull : A++[z,14]=N152CarrySeparation.NeutralRunInverse.aligned D 1 1)
    (hTi : T=residualImage A 8 z) (hT10 : T.headD 0=10)
    (hTr : exitCarry T.tail.reverse 1=0)
    (hWword : W=N152CarrySeparation.NeutralRunInverse.aligned T 1 1)
    (hVword : Q 13=phase12Prefix (0::4::W))
    (hthird5 : (Q 13).tail.tail.headD 0=5) : False := by
  obtain ⟨H,A2,hDword,hHr,hAword,hAtail⟩ :=
    following_one_aligned_source D A z 11 4 hz (Or.inl rfl) (by decide)
      hd10 hd11 hrr hfull
  have hA2 : bounded A2 := by
    intro x hx
    apply hA x
    rw [hAword]
    exact List.mem_cons_of_mem 2 (List.mem_cons_of_mem 4 hx)
  have hTword : T=residualImage (2::4::A2) 8 z := by
    simpa only [hAword] using hTi
  have hT6 : T.tail.headD 0=6 := by
    simpa only [Nat.reduceAdd] using
      residual_two_middle_second A2 T z 4 hz (Or.inl rfl) hA2 hTword
  have hfourth := ten_six_phase12_fourth
    T W (Q 13) hT hW hT10 hT6 hTr hWword hVword
  exact same_two_four_five_five_six_impossible Q h V B htrace hV hthird5 hfourth

private theorem thirteen_following_one_impossible
    (A D T : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hA : bounded A)
    (hd10 : D.headD 0=10) (hd13 : D.tail.headD 0=13)
    (hrr : exitCarry D.tail.tail.reverse 1=1)
    (hfull : A++[z,14]=N152CarrySeparation.NeutralRunInverse.aligned D 1 1)
    (hTi : T=residualImage A 8 z)
    (hTr : exitCarry T.tail.reverse 1=0) : False := by
  obtain ⟨H,A2,hDword,hHr,hAword,hAtail⟩ :=
    following_one_aligned_source D A z 13 8 hz (Or.inr rfl) (by decide)
      hd10 hd13 hrr hfull
  have hA2 : bounded A2 := by
    intro x hx
    apply hA x
    rw [hAword]
    exact List.mem_cons_of_mem 2 (List.mem_cons_of_mem 8 hx)
  have hTword : T=residualImage (2::8::A2) 8 z := by
    simpa only [hAword] using hTi
  have hT10 : T.tail.headD 0=10 := by
    simpa only [Nat.reduceAdd] using
      residual_two_middle_second A2 T z 8 hz (Or.inr rfl) hA2 hTword
  have hupper := reverse_zero_head_upper T.tail hTr
  have hbad : (10:Nat)≤9 := by
    simpa only [hT10] using hupper
  exact (by decide : ¬(10:Nat)≤9) hbad

end ThirteenTwelveSixteenFollowingCarry

/-- Retain all 72 predecessor fields and restrict only the actual following carry. -/
theorem returning_phase10_twelve_one_sixteen_following_carry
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
            exitCarry D.tail.tail.reverse 1=0) := by
  obtain ⟨hs,hv⟩ := returning_phase10_twelve_one_phase7_thirteen_twelve
    Q h R z hz hrow10 V B htrace
  obtain ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,
    hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,
    p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,
    hU,hUne,h7word,hUr,hUf,h8fromU,h8f,
    hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour,hset,hFset,hlinked,hlate,hcorrelation,hBsecond,hsixteen,hnotnine⟩ :=
    returning_phase10_twelve_one_sixteen_second_ne_nine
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
  have hfollowing : F.headD 0=16 →
      (D.tail.headD 0=11 ∨ D.tail.headD 0=13) →
        exitCarry D.tail.tail.reverse 1=0 := by
    intro hF16 hcase
    by_cases hzero : exitCarry D.tail.tail.reverse 1=0
    · exact hzero
    · have hD2 : bounded D.tail.tail :=
        ThirteenTwelveSixteenFollowingCarry.bounded_two_tails D hD
      have hq : exitCarry D.tail.tail.reverse 1≤1 :=
        exit_bound D.tail.tail.reverse 1 (by decide)
          (fun y hy => hD2 y (List.mem_reverse.mp hy))
      have hone : exitCarry D.tail.tail.reverse 1=1 :=
        ThirteenTwelveSixteenFollowingCarry.nonzero_bit_one _ hq hzero
      have hd10 : D.headD 0=10 := (hsixteen hF16).2.1
      have hlate10 := ffba_sixteen_following_late_ten_ports
        _ _ _ _ _ _ _ hcorrelation hd10
      rcases hcase with hd11|hd13
      · exact False.elim
          (ThirteenTwelveSixteenFollowingCarry.eleven_following_one_impossible
            Q h V B hold A D T W z hz hA hT hW h13bound hd10 hd11 hone
            hports.2 hTi8 hlate10.1 hlate10.2.1 rfl h13 hlate10.2.2)
      · exact False.elim
          (ThirteenTwelveSixteenFollowingCarry.thirteen_following_one_impossible
            A D T z hz hA hd10 hd13 hone hports.2 hTi8 hlate10.2.1)
  exact ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,hU,hUne,h7word,hUr,hUf,h8fromU,h8f,hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour,hset,hFset,hlinked,hlate,hcorrelation,hBsecond,hsixteen,hnotnine,hfollowing⟩

/-- Both positions and the reverse inlet belong to the original physical Q. -/
theorem returning_phase10_twelve_one_sixteen_phase9_following_carry
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14])
    (V B : List Nat) (htrace : PhaseTenTwelveOneTwoFourTrace Q V B) :
    (Q 7).tail.tail.tail.headD 0=16 →
      ((Q 9).tail.tail.tail.headD 0=11 ∨ (Q 9).tail.tail.tail.headD 0=13) →
        exitCarry (Q 9).tail.tail.tail.tail.reverse 1=0 := by
  obtain ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,hU,hUne,h7word,hUr,hUf,h8fromU,h8f,hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour,hset,hFset,hlinked,hlate,hcorrelation,hBsecond,hsixteen,hnotnine,hfollowing⟩ :=
    returning_phase10_twelve_one_sixteen_following_carry Q h R z hz hrow10 V B htrace
  intro h16 hcase
  have hf16 : F.headD 0=16 := by
    simpa only [h7word,hUword,List.tail_cons] using h16
  have hDcase : D.tail.headD 0=11 ∨ D.tail.headD 0=13 := by
    simpa only [hDid] using hcase
  simpa only [hDid] using hfollowing hf16 hDcase

#print axioms returning_phase10_twelve_one_sixteen_following_carry
#print axioms returning_phase10_twelve_one_sixteen_phase9_following_carry
end UniformCapLeftTailDynamics
