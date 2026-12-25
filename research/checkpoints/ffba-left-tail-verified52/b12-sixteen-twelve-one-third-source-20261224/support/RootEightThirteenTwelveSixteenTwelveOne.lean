import P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveSixteenTwelveZero

/-! Necessary same-word restrictions in the late second-D twelve/carry-one arm.
The complete phase10/14 terminal words and actual ports are retained. -/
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

namespace ThirteenTwelveSixteenTwelveOne

private theorem phase14_four_eight_eleven_small_fourth
    (U B : List Nat) (j : Nat) (Z : List Nat)
    (hU : bounded U) (hB : bounded B)
    (hUword : U=4::8::11::j::Z) (hj : j=0 ∨ j=1 ∨ j=9)
    (hmap : phase14Prefix U=(11::B)++[16]) :
    B.tail.headD 0=10 ∧
      (B.tail.tail.headD 0=1 ∨ B.tail.tail.headD 0=2 ∨ B.tail.tail.headD 0=3) ∧
      exitCarry B.tail.tail.reverse 1=0 := by
  have hZ : bounded Z := by
    intro x hx
    apply hU x
    rw [hUword]
    exact List.mem_cons_of_mem 4 (List.mem_cons_of_mem 8
      (List.mem_cons_of_mem 11 (List.mem_cons_of_mem j hx)))
  have hc : exitCarry Z.reverse 0≤1 :=
    exit_bound Z.reverse 0 (by decide)
      (fun x hx => hZ x (List.mem_reverse.mp hx))
  have hjr : exitCarry (j::Z).reverse 0≤1 := by
    have hq : (j+exitCarry Z.reverse 0)/10≤1 := by
      rcases hj with rfl|rfl|rfl <;> omega
    simpa only [List.reverse_cons,exit_append,exitCarry] using hq
  have hjform : exitCarry (j::Z).reverse 0=
      (j+exitCarry Z.reverse 0)/10 := by
    simp only [List.reverse_cons,exit_append,exitCarry]
  have h11r : exitCarry (11::j::Z).reverse 0=1 := by
    have hq : (11+exitCarry (j::Z).reverse 0)/10=1 := by omega
    simpa only [List.reverse_cons,exit_append,exitCarry] using hq
  have hhi : (digits (4::8::11::j::Z).reverse 0).reverse=
      (4+exitCarry (8::11::j::Z).reverse 0)%10::
      (8+exitCarry (11::j::Z).reverse 0)%10::
      (11+exitCarry (j::Z).reverse 0)%10::
      (digits (j::Z).reverse 0).reverse := by
    simp only [ffba_sixteen_following_reverse_digits_cons]
  have hsecond : (phase14Prefix U).tail.tail.headD 0=10 := by
    rw [hUword]
    simp only [phase14Prefix,hhi,digits,h11r,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,
      List.cons_append,List.zipWith_cons_cons,List.tail_cons,List.headD_cons]
  have hthird : (phase14Prefix U).tail.tail.tail.headD 0=
      (j+1)%10+(11+exitCarry (j::Z).reverse 0)%10 := by
    rw [hUword]
    simp only [phase14Prefix,hhi,digits,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,
      List.cons_append,List.zipWith_cons_cons,List.tail_cons,List.headD_cons]
  have hsmall : 1≤(j+1)%10+(11+exitCarry (j::Z).reverse 0)%10 ∧
      (j+1)%10+(11+exitCarry (j::Z).reverse 0)%10≤3 := by
    rcases hj with rfl|rfl|rfl <;> omega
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
        have hb1 : b1=10 := by
          have hh := congrArg (fun W : List Nat => W.tail.tail.headD 0) hmap
          have he : (10:Nat)=b1 := by
            simpa only [hsecond,List.cons_append,List.tail_cons,List.headD_cons] using hh
          exact he.symm
        have hcell : (j+1)%10+(11+exitCarry (j::Z).reverse 0)%10=b2 := by
          have hh := congrArg (fun W : List Nat => W.tail.tail.tail.headD 0) hmap
          simpa only [hthird,List.cons_append,List.tail_cons,List.headD_cons] using hh
        have hb2 : b2=1 ∨ b2=2 ∨ b2=3 := by omega
        have hB3 : bounded B3 := by
          intro x hx
          exact hB x (List.mem_cons_of_mem b0
            (List.mem_cons_of_mem b1 (List.mem_cons_of_mem b2 hx)))
        have ht : exitCarry B3.reverse 1≤1 :=
          exit_bound B3.reverse 1 (by decide)
            (fun x hx => hB3 x (List.mem_reverse.mp hx))
        have hz : exitCarry (b2::B3).reverse 1=0 := by
          have hq : (b2+exitCarry B3.reverse 1)/10=0 := by omega
          simpa only [List.reverse_cons,exit_append,exitCarry] using hq
        refine ⟨?_,?_,?_⟩
        · simpa only [List.tail_cons,List.headD_cons] using hb1
        · simpa only [List.tail_cons,List.headD_cons] using hb2
        · simpa only [List.tail_cons] using hz

/-- The full phase14 terminal and actual fourth-source outlet1 force the
same B second cell10, third cell1/2/3, and third-suffix reverse1 outlet0. -/
theorem phase14_two_four_five_nine_ten_forced
    (V U B : List Nat) (f : Nat) (H : List Nat)
    (hV : bounded V) (hU : bounded U) (hB : bounded B)
    (hVword : V=2::4::5::f::H) (hf : f=9 ∨ f=10)
    (hfr : exitCarry (f::H).reverse 0=1)
    (hUform : U=N152CarrySeparation.NeutralRunInverse.aligned V 0 0)
    (hmap : phase14Prefix U=(11::B)++[16]) :
    U.tail.tail.headD 0=11 ∧
      (U.tail.tail.tail.headD 0=0 ∨ U.tail.tail.tail.headD 0=1 ∨
        U.tail.tail.tail.headD 0=9) ∧
      B.tail.headD 0=10 ∧
      (B.tail.tail.headD 0=1 ∨ B.tail.tail.headD 0=2 ∨ B.tail.tail.headD 0=3) ∧
      exitCarry B.tail.tail.reverse 1=0 := by
  have hH : bounded H := by
    intro x hx
    apply hV x
    rw [hVword]
    exact List.mem_cons_of_mem 2 (List.mem_cons_of_mem 4
      (List.mem_cons_of_mem 5 (List.mem_cons_of_mem f hx)))
  have hc : exitCarry H.reverse 0≤1 :=
    exit_bound H.reverse 0 (by decide)
      (fun x hx => hH x (List.mem_reverse.mp hx))
  have h5r : exitCarry (5::f::H).reverse 0=0 := by
    have hq : (5+exitCarry (f::H).reverse 0)/10=0 := by
      simpa only [hfr,Nat.reduceAdd,Nat.reduceDiv]
    simpa only [List.reverse_cons,exit_append,exitCarry] using hq
  have h4r : exitCarry (4::5::f::H).reverse 0=0 := by
    have hq : (4+exitCarry (5::f::H).reverse 0)/10=0 := by
      simpa only [h5r,Nat.reduceAdd,Nat.reduceDiv]
    simpa only [List.reverse_cons,exit_append,exitCarry] using hq
  have hshape : ∃ j Z, U=4::8::11::j::Z ∧ (j=0 ∨ j=1 ∨ j=9) := by
    rcases hf with rfl|rfl
    · have hc1 : exitCarry H.reverse 0=1 := by
        have hh : (9+exitCarry H.reverse 0)/10=1 := by
          simpa only [List.reverse_cons,exit_append,exitCarry] using hfr
        omega
      refine ⟨9,N152CarrySeparation.NeutralRunInverse.aligned H 0 0,
        ?_,Or.inr (Or.inr rfl)⟩
      simpa only [hVword,aligned_cons,h4r,h5r,hfr,hc1,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hUform
    · have hcbit : exitCarry H.reverse 0=0 ∨ exitCarry H.reverse 0=1 := by omega
      refine ⟨exitCarry H.reverse 0,
        N152CarrySeparation.NeutralRunInverse.aligned H 1 0,?_,?_⟩
      · have h10m : (10+exitCarry H.reverse 0)%10=exitCarry H.reverse 0 := by omega
        simpa only [hVword,aligned_cons,h4r,h5r,hfr,h10m,
          Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.zero_add] using hUform
      · rcases hcbit with hc0|hc1
        · exact Or.inl hc0
        · exact Or.inr (Or.inl hc1)
  obtain ⟨j,Z,hUword,hj⟩ := hshape
  have hout := phase14_four_eight_eleven_small_fourth U B j Z hU hB hUword hj hmap
  refine ⟨?_,?_,hout.1,hout.2.1,hout.2.2⟩
  · simp only [hUword,List.tail_cons,List.headD_cons]
  · simpa only [hUword,List.tail_cons,List.headD_cons] using hj

private theorem following_one_twelve_aligned_source
    (D A : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hd10 : D.headD 0=10) (hd12 : D.tail.headD 0=12)
    (hrr : exitCarry D.tail.tail.reverse 1=1)
    (hfull : A++[z,14]=N152CarrySeparation.NeutralRunInverse.aligned D 1 1) :
    ∃ H A2, D=10::12::H ∧ exitCarry H.reverse 1=1 ∧ A=2::6::A2 ∧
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
      have hHr : exitCarry H.reverse 1=1 := by
        simpa only [List.tail_cons] using hrr
      have h12r : exitCarry (12::H).reverse 1=1 := by
        simp only [List.reverse_cons,exit_append,exitCarry,hHr,
          Nat.reduceAdd,Nat.reduceDiv]
      have hword : A++[z,14]=2::6::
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
          have hh := congrArg (fun W : List Nat => W.tail.headD 0) hword
          simp only [List.cons_append,List.nil_append,List.tail_cons,List.headD_cons] at hh
          omega
        | cons b A2 =>
          have hb : b=6 := by
            have hh := congrArg (fun W : List Nat => W.tail.headD 0) hword
            simpa only [List.cons_append,List.tail_cons,List.headD_cons] using hh
          subst b
          have hrest : A2++[z,14]=
              N152CarrySeparation.NeutralRunInverse.aligned H 1 1 := by
            have hh := congrArg (fun W : List Nat => W.tail.tail) hword
            simpa only [List.cons_append,List.tail_cons] using hh
          exact ⟨H,A2,rfl,hHr,rfl,hrest⟩

private theorem residual_two_six_full
    (A2 T : List Nat) (z : Nat) (hz : z=5 ∨ z=14) (hA2 : bounded A2)
    (hTword : T=residualImage (2::6::A2) 8 z) :
    T=10::8::residualImage A2 6 z := by
  have hzbit : (z+1)/10≤1 := by rcases hz with rfl|rfl <;> decide
  have hc : exitCarry A2.reverse ((z+1)/10)≤1 :=
    exit_bound A2.reverse ((z+1)/10) hzbit
      (fun x hx => hA2 x (List.mem_reverse.mp hx))
  have h6r : exitCarry (6::A2).reverse ((z+1)/10)=0 := by
    have hq : (6+exitCarry A2.reverse ((z+1)/10))/10=0 := by omega
    simpa only [List.reverse_cons,exit_append,exitCarry] using hq
  have h2r : exitCarry (2::6::A2).reverse ((z+1)/10)=0 := by
    have hq : (2+exitCarry (6::A2).reverse ((z+1)/10))/10=0 := by
      simpa only [h6r,Nat.reduceAdd,Nat.reduceDiv]
    simpa only [List.reverse_cons,exit_append,exitCarry] using hq
  have hhi : (digits (2::6::A2).reverse ((z+1)/10)).reverse=
      2::(6+exitCarry A2.reverse ((z+1)/10))%10::
      (digits A2.reverse ((z+1)/10)).reverse := by
    simp only [ffba_sixteen_following_reverse_digits_cons,h6r,
      Nat.reduceAdd,Nat.reduceMod]
  simpa only [residualImage,hhi,digits,exitCarry,h2r,Nat.reduceAdd,
    Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,List.cons_append,
    List.zipWith_cons_cons] using hTword

private theorem residual_six_head_lower
    (A2 : List Nat) (z : Nat) (hz : z=5 ∨ z=14) (hA2 : bounded A2) :
    6≤(residualImage A2 6 z).headD 0 := by
  cases A2 with
  | nil =>
    have hword : residualImage [] 6 z=[11] := by
      rcases hz with rfl|rfl <;>
        simp only [residualImage,digits,exitCarry,List.reverse_nil,List.nil_append,
          List.zipWith_cons_cons,List.zipWith_nil_left,
          Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    simpa only [hword,List.headD_cons] using (show 6≤(11:Nat) from by decide)
  | cons a X =>
    have hzbit : (z+1)/10≤1 := by rcases hz with rfl|rfl <;> decide
    have hc : exitCarry (a::X).reverse ((z+1)/10)≤1 :=
      exit_bound (a::X).reverse ((z+1)/10) hzbit
        (fun x hx => hA2 x (List.mem_reverse.mp hx))
    have hhead : (residualImage (a::X) 6 z).headD 0=
        a%10+(6+exitCarry (a::X).reverse ((z+1)/10))%10 := by
      simp only [residualImage,digits,Nat.reduceDiv,Nat.add_zero,
        List.cons_append,List.zipWith_cons_cons,List.headD_cons]
    rw [hhead]
    omega

private theorem phase12_fifth_zero_four_one
    (w k : Nat) (J : List Nat) :
    (phase12Prefix (0::4::1::w::k::J)).tail.tail.tail.tail.headD 0=
      (k+w/10)%10+(w+exitCarry (k::J).reverse 0)%10 := by
  have hhi : (digits (0::4::1::w::k::J).reverse 0).reverse=
      (0+exitCarry (4::1::w::k::J).reverse 0)%10::
      (4+exitCarry (1::w::k::J).reverse 0)%10::
      (1+exitCarry (w::k::J).reverse 0)%10::
      (w+exitCarry (k::J).reverse 0)%10::
      (digits (k::J).reverse 0).reverse := by
    simp only [ffba_sixteen_following_reverse_digits_cons]
  simp only [phase12Prefix,hhi,digits,Nat.reduceDiv,Nat.add_zero,
    List.cons_append,List.zipWith_cons_cons,List.tail_cons,List.headD_cons]

private theorem phase12_fifth_after_small_reverse_zero
    (P K : List Nat) (hP : bounded P) (hK : bounded K)
    (hKform : K=N152CarrySeparation.NeutralRunInverse.aligned P 0 1)
    (hPlo : 6≤P.headD 0) (hPr : exitCarry P.reverse 1=0) :
    11≤(phase12Prefix (0::4::1::17::K)).tail.tail.tail.tail.headD 0 := by
  cases P with
  | nil =>
    have hbad : 6≤(0:Nat) := by simpa only [List.headD_nil] using hPlo
    omega
  | cons p L =>
    have hp : 6≤p := by simpa only [List.headD_cons] using hPlo
    have hL : bounded L := by
      intro x hx
      exact hP x (List.mem_cons_of_mem p hx)
    let q := exitCarry L.reverse 1
    have hq : q≤1 :=
      exit_bound L.reverse 1 (by decide)
        (fun x hx => hL x (List.mem_reverse.mp hx))
    have hquot : (p+q)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,q] using hPr
    have hpdiv : p/10=0 := by omega
    let k := (p+0)%10+(p+q)%10
    have hk : k=2*p+q := by dsimp only [k]; omega
    have hklo : 12≤k := by omega
    have hkhi : k≤18 := by omega
    let J := N152CarrySeparation.NeutralRunInverse.aligned L 0 1
    have hKword : K=k::J := by
      simpa only [aligned_cons,Nat.add_zero,hpdiv,k,q,J] using hKform
    have hJ : bounded J := by
      intro x hx
      apply hK x
      rw [hKword]
      exact List.mem_cons_of_mem k hx
    have hJr : exitCarry J.reverse 0≤1 :=
      exit_bound J.reverse 0 (by decide)
        (fun x hx => hJ x (List.mem_reverse.mp hx))
    have hkr : exitCarry (k::J).reverse 0=1 := by
      have he : (k+exitCarry J.reverse 0)/10=1 := by omega
      simpa only [List.reverse_cons,exit_append,exitCarry] using he
    have hvalue :
        (phase12Prefix (0::4::1::17::K)).tail.tail.tail.tail.headD 0=
          (k+1)%10+8 := by
      simpa only [hKword,hkr,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using
        phase12_fifth_zero_four_one 17 k J
    rw [hvalue]
    omega

private theorem ten_eight_phase12_fourth
    (T W V P : List Nat) (hT : bounded T) (hW : bounded W)
    (hTword : T=10::8::P) (hTr : exitCarry T.tail.reverse 1=0)
    (hWword : W=N152CarrySeparation.NeutralRunInverse.aligned T 1 1)
    (hVword : V=phase12Prefix (0::4::W))
    (hPlo : 6≤P.headD 0) :
    V.tail.tail.tail.headD 0=9+exitCarry P.reverse 1 ∧
      (V.tail.tail.tail.headD 0=9 ∨ V.tail.tail.tail.headD 0=10) ∧
      (V.tail.tail.tail.headD 0=9 → 11≤V.tail.tail.tail.tail.headD 0) := by
  have hP : bounded P := by
    intro x hx
    apply hT x
    rw [hTword]
    exact List.mem_cons_of_mem 10 (List.mem_cons_of_mem 8 hx)
  have h8r : exitCarry (8::P).reverse 1=0 := by
    simpa only [hTword,List.tail_cons] using hTr
  let c := exitCarry P.reverse 1
  have hc : c≤1 := exit_bound P.reverse 1 (by decide)
    (fun x hx => hP x (List.mem_reverse.mp hx))
  let w := (8+1)%10+(8+c)%10
  have hw : w=17+c := by dsimp only [w]; omega
  let K := N152CarrySeparation.NeutralRunInverse.aligned P 0 1
  have hWcons : W=1::w::K := by
    simpa only [hTword,aligned_cons,h8r,Nat.reduceAdd,Nat.reduceDiv,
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
  have hvalue' : V.tail.tail.tail.headD 0=9+c := by omega
  have hcases : V.tail.tail.tail.headD 0=9 ∨ V.tail.tail.tail.headD 0=10 := by omega
  refine ⟨hvalue',hcases,?_⟩
  intro hv9
  have hc0 : c=0 := by omega
  have hw17 : w=17 := by omega
  have hbase := phase12_fifth_after_small_reverse_zero
    P K hP hK rfl hPlo hc0
  simpa only [hVword,hWcons,hw17] using hbase

private theorem same_two_four_five_nine_ten_forced
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (V B : List Nat) (htrace : PhaseTenTwelveOneTwoFourTrace Q V B)
    (hVbound : bounded (Q 13))
    (hthird5 : (Q 13).tail.tail.headD 0=5)
    (hfourth : (Q 13).tail.tail.tail.headD 0=9 ∨
      (Q 13).tail.tail.tail.headD 0=10)
    (hfifth : (Q 13).tail.tail.tail.headD 0=9 →
      11≤(Q 13).tail.tail.tail.tail.headD 0) :
    exitCarry (Q 13).tail.tail.tail.reverse 0=1 ∧
      (Q 14).tail.tail.headD 0=11 ∧
      ((Q 14).tail.tail.tail.headD 0=0 ∨
        (Q 14).tail.tail.tail.headD 0=1 ∨
        (Q 14).tail.tail.tail.headD 0=9) ∧
      B.tail.headD 0=10 ∧
      (B.tail.tail.headD 0=1 ∨ B.tail.tail.headD 0=2 ∨ B.tail.tail.headD 0=3) ∧
      exitCarry B.tail.tail.reverse 1=0 := by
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
  have hprefix : ∃ f H, Q 13=2::4::5::f::H ∧ (f=9 ∨ f=10) := by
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
            have hbad : (0:Nat)=9 ∨ (0:Nat)=10 := by
              simpa only [hword,List.tail_cons,List.headD_nil] using hfourth
            omega
          | cons f H =>
            have hf : f=9 ∨ f=10 := by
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
  have hHone : f=9 → exitCarry H.reverse 0=1 := by
    intro hf9
    have hfourth9 : (Q 13).tail.tail.tail.headD 0=9 := by
      simpa only [hVword,List.tail_cons,List.headD_cons] using hf9
    have hlow : 11≤H.headD 0 := by
      simpa only [hVword,List.tail_cons] using hfifth hfourth9
    cases H with
    | nil =>
      have hbad : 11≤(0:Nat) := by simpa only [List.headD_nil] using hlow
      omega
    | cons a H2 =>
      have ha : 11≤a := by simpa only [List.headD_cons] using hlow
      have hahi : a≤18 := hH a (by simp)
      have hH2 : bounded H2 := by
        intro x hx
        exact hH x (List.mem_cons_of_mem a hx)
      have hcarry : exitCarry H2.reverse 0≤1 :=
        exit_bound H2.reverse 0 (by decide)
          (fun x hx => hH2 x (List.mem_reverse.mp hx))
      have hq : (a+exitCarry H2.reverse 0)/10=1 := by omega
      simpa only [List.reverse_cons,exit_append,exitCarry] using hq
  have hfr : exitCarry (f::H).reverse 0=1 := by
    rcases hf with hf9|hf10
    · have hH1 := hHone hf9
      have hq : (f+exitCarry H.reverse 0)/10=1 := by omega
      simpa only [List.reverse_cons,exit_append,exitCarry] using hq
    · have hq : (f+exitCarry H.reverse 0)/10=1 := by omega
      simpa only [List.reverse_cons,exit_append,exitCarry] using hq
  have hforced := phase14_two_four_five_nine_ten_forced
    (Q 13) (Q 14) B f H hVbound hU hB hVword hf hfr hUform hmap
  refine ⟨?_,hforced⟩
  simpa only [hVword,List.tail_cons] using hfr

private theorem twelve_one_forced
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (V B : List Nat) (htrace : PhaseTenTwelveOneTwoFourTrace Q V B)
    (A D T W : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hA : bounded A) (hT : bounded T) (hW : bounded W)
    (hV : bounded (Q 13))
    (hd10 : D.headD 0=10) (hd12 : D.tail.headD 0=12)
    (hrr : exitCarry D.tail.tail.reverse 1=1)
    (hfull : A++[z,14]=N152CarrySeparation.NeutralRunInverse.aligned D 1 1)
    (hTi : T=residualImage A 8 z) (hTf : exitCarry T 1=1)
    (hTr : exitCarry T.tail.reverse 1=0)
    (hWword : W=N152CarrySeparation.NeutralRunInverse.aligned T 1 1)
    (hVword : Q 13=phase12Prefix (0::4::W))
    (hthird5 : (Q 13).tail.tail.headD 0=5) :
    ∃ H A2 P, D=10::12::H ∧ exitCarry H.reverse 1=1 ∧
      A=2::6::A2 ∧ A2++[z,14]=N152CarrySeparation.NeutralRunInverse.aligned H 1 1 ∧
      T=10::8::P ∧ P=residualImage A2 6 z ∧
      bounded P ∧ P≠[] ∧ exitCarry P 0=1 ∧ 6≤P.headD 0 ∧
      (Q 13).tail.tail.tail.headD 0=9+exitCarry P.reverse 1 ∧
      ((Q 13).tail.tail.tail.headD 0=9 ∨ (Q 13).tail.tail.tail.headD 0=10) ∧
      ((Q 13).tail.tail.tail.headD 0=9 →
        11≤(Q 13).tail.tail.tail.tail.headD 0) ∧
      exitCarry (Q 13).tail.tail.tail.reverse 0=1 ∧
      (Q 14).tail.tail.headD 0=11 ∧
      ((Q 14).tail.tail.tail.headD 0=0 ∨
        (Q 14).tail.tail.tail.headD 0=1 ∨
        (Q 14).tail.tail.tail.headD 0=9) ∧
      B.tail.headD 0=10 ∧
      (B.tail.tail.headD 0=1 ∨ B.tail.tail.headD 0=2 ∨ B.tail.tail.headD 0=3) ∧
      exitCarry B.tail.tail.reverse 1=0 := by
  obtain ⟨H,A2,hDword,hHr,hAword,hAtail⟩ :=
    following_one_twelve_aligned_source D A z hz hd10 hd12 hrr hfull
  have hA2 : bounded A2 := by
    intro x hx
    apply hA x
    rw [hAword]
    exact List.mem_cons_of_mem 2 (List.mem_cons_of_mem 6 hx)
  let P := residualImage A2 6 z
  have hTword : T=10::8::P :=
    residual_two_six_full A2 T z hz hA2 (by simpa only [hAword] using hTi)
  have hP : bounded P := by
    intro x hx
    apply hT x
    rw [hTword]
    exact List.mem_cons_of_mem 10 (List.mem_cons_of_mem 8 hx)
  have hPf : exitCarry P 0=1 := by
    simpa only [hTword,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hTf
  have hPne : P≠[] := by
    intro he
    have hbad : (0:Nat)=1 := by simpa only [he,exitCarry] using hPf
    omega
  have hPlo : 6≤P.headD 0 := residual_six_head_lower A2 z hz hA2
  have hphase12 := ten_eight_phase12_fourth
    T W (Q 13) P hT hW hTword hTr hWword hVword hPlo
  have hforced := same_two_four_five_nine_ten_forced
    Q h V B htrace hV hthird5 hphase12.2.1 hphase12.2.2
  exact ⟨H,A2,P,hDword,hHr,hAword,hAtail,hTword,rfl,hP,hPne,hPf,hPlo,
    hphase12.1,hphase12.2.1,hphase12.2.2,hforced⟩

end ThirteenTwelveSixteenTwelveOne

/-- Keep every original late witness and carry-zero conclusion, and append the
complete second-D twelve/carry-one necessity on those same words. -/
theorem returning_phase10_twelve_one_sixteen_twelve_one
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
            exitCarry B.tail.tail.tail.reverse 1=1) ∧
          (F.headD 0=16 → D.tail.headD 0=12 →
            exitCarry D.tail.tail.reverse 1=1 →
            ∃ H A2 P, D=10::12::H ∧ exitCarry H.reverse 1=1 ∧
              A=2::6::A2 ∧
              A2++[z,14]=N152CarrySeparation.NeutralRunInverse.aligned H 1 1 ∧
              T=10::8::P ∧ P=residualImage A2 6 z ∧
              bounded P ∧ P≠[] ∧ exitCarry P 0=1 ∧ 6≤P.headD 0 ∧
              (Q 13).tail.tail.tail.headD 0=9+exitCarry P.reverse 1 ∧
              ((Q 13).tail.tail.tail.headD 0=9 ∨
                (Q 13).tail.tail.tail.headD 0=10) ∧
              ((Q 13).tail.tail.tail.headD 0=9 →
                11≤(Q 13).tail.tail.tail.tail.headD 0) ∧
              exitCarry (Q 13).tail.tail.tail.reverse 0=1 ∧
              (Q 14).tail.tail.headD 0=11 ∧
              ((Q 14).tail.tail.tail.headD 0=0 ∨
                (Q 14).tail.tail.tail.headD 0=1 ∨
                (Q 14).tail.tail.tail.headD 0=9) ∧
              B.tail.headD 0=10 ∧
              (B.tail.tail.headD 0=1 ∨
                B.tail.tail.headD 0=2 ∨ B.tail.tail.headD 0=3) ∧
              exitCarry B.tail.tail.reverse 1=0) := by
  obtain ⟨hs,hv⟩ := returning_phase10_twelve_one_phase7_thirteen_twelve
    Q h R z hz hrow10 V B htrace
  obtain ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,
    hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,
    p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,
    hU,hUne,h7word,hUr,hUf,h8fromU,h8f,
    hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour,hset,hFset,hlinked,hlate,hcorrelation,hBsecond,hsixteen,hnotnine,hfollowing,htwelve0⟩ :=
    returning_phase10_twelve_one_sixteen_twelve_zero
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
  have htwelve1 : (F.headD 0=16 → D.tail.headD 0=12 →
            exitCarry D.tail.tail.reverse 1=1 →
            ∃ H A2 P, D=10::12::H ∧ exitCarry H.reverse 1=1 ∧
              A=2::6::A2 ∧
              A2++[z,14]=N152CarrySeparation.NeutralRunInverse.aligned H 1 1 ∧
              T=10::8::P ∧ P=residualImage A2 6 z ∧
              bounded P ∧ P≠[] ∧ exitCarry P 0=1 ∧ 6≤P.headD 0 ∧
              (Q 13).tail.tail.tail.headD 0=9+exitCarry P.reverse 1 ∧
              ((Q 13).tail.tail.tail.headD 0=9 ∨
                (Q 13).tail.tail.tail.headD 0=10) ∧
              ((Q 13).tail.tail.tail.headD 0=9 →
                11≤(Q 13).tail.tail.tail.tail.headD 0) ∧
              exitCarry (Q 13).tail.tail.tail.reverse 0=1 ∧
              (Q 14).tail.tail.headD 0=11 ∧
              ((Q 14).tail.tail.tail.headD 0=0 ∨
                (Q 14).tail.tail.tail.headD 0=1 ∨
                (Q 14).tail.tail.tail.headD 0=9) ∧
              B.tail.headD 0=10 ∧
              (B.tail.tail.headD 0=1 ∨
                B.tail.tail.headD 0=2 ∨ B.tail.tail.headD 0=3) ∧
              exitCarry B.tail.tail.reverse 1=0) := by
    intro hF16 hd12 hone
    have hd10 : D.headD 0=10 := (hsixteen hF16).2.1
    have hlate10 := ffba_sixteen_following_late_ten_ports
      _ _ _ _ _ _ _ hcorrelation hd10
    exact ThirteenTwelveSixteenTwelveOne.twelve_one_forced
      Q h V B hold A D T W z hz hA hT hW h13bound hd10 hd12 hone
      hports.2 hTi8 hTf hlate10.2.1 rfl h13 hlate10.2.2
  exact ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,hU,hUne,h7word,hUr,hUf,h8fromU,h8f,hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour,hset,hFset,hlinked,hlate,hcorrelation,hBsecond,hsixteen,hnotnine,hfollowing,htwelve0,htwelve1⟩

#print axioms ThirteenTwelveSixteenTwelveOne.phase14_two_four_five_nine_ten_forced
#print axioms returning_phase10_twelve_one_sixteen_twelve_one
end UniformCapLeftTailDynamics
