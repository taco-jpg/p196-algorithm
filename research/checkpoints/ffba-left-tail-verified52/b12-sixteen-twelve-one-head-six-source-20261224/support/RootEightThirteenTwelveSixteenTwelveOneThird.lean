import P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveSixteenTwelveOneLater

/-! The original B.third1 sub-arm is incompatible with the complete
phase14 and phase16/18 words. Every reverse outlet belongs to that same B. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTenNineElevenSource PhaseTwelvePrefix PhaseFourteenPrefix
open PhaseSixteenPrefix PhaseEighteenPrefix
open PhaseEightSixteenPrefix PhaseNineTwoCellSource PhaseSevenTwelveOneSource
open PhaseFourteenHeadTwoThird PhaseFifteenTwelveOneSecond
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace ThirteenTwelveSixteenTwelveOneThird

/-- Full phase16/18 images of B=12::10::1::J force the actual following
reverse-one outlet to zero when the actual phase19 third coefficient is large. -/
theorem phase16_ten_one_following_zero
    (J D E U A : List Nat)
    (hJ : bounded J) (hD : bounded D) (hE : bounded E) (hU : bounded U)
    (hDform : D=N152CarrySeparation.NeutralRunInverse.aligned (12::10::1::J) 1 1)
    (hEform : E=phase16Prefix D)
    (hUform : U=N152CarrySeparation.NeutralRunInverse.aligned E 1 1)
    (hmap18 : phase18Prefix U=A++[4])
    (hthird : 9≤A.tail.tail.headD 0) :
    exitCarry J.reverse 1=0 := by
  let c := exitCarry J.reverse 1
  have hc : c≤1 := exit_bound J.reverse 1 (by decide)
    (fun x hx => hJ x (List.mem_reverse.mp hx))
  have h1r : exitCarry (1::J).reverse 1=0 := by
    have hq : (1+c)/10=0 := by omega
    simpa only [List.reverse_cons,exit_append,exitCarry,c] using hq
  have h10r : exitCarry (10::1::J).reverse 1=1 := by
    have hq : (10+exitCarry (1::J).reverse 1)/10=1 := by rw [h1r]
    simpa only [List.reverse_cons,exit_append,exitCarry] using hq
  let K := N152CarrySeparation.NeutralRunInverse.aligned J 0 1
  let d := 3+c
  have hdm : (1+1)%10+(1+c)%10=d := by dsimp only [d]; omega
  have hDword : D=6::1::d::K := by
    simpa only [aligned_cons,h10r,h1r,hdm,c,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,K] using hDform
  have hK : bounded K := by
    intro x hx
    apply hD x
    rw [hDword]
    exact List.mem_cons_of_mem 6
      (List.mem_cons_of_mem 1 (List.mem_cons_of_mem d hx))
  let q := exitCarry K.reverse 1
  have hq : q≤1 := exit_bound K.reverse 1 (by decide)
    (fun x hx => hK x (List.mem_reverse.mp hx))
  have hdlo : 3≤d := by dsimp only [d]; omega
  have hdhi : d≤4 := by dsimp only [d]; omega
  have hdm0 : d%10=d := Nat.mod_eq_of_lt (by omega)
  have hdd0 : d/10=0 := Nat.div_eq_of_lt (by omega)
  have hdqm : (d+q)%10=d+q := Nat.mod_eq_of_lt (by omega)
  have hdrev : exitCarry (d::K).reverse 1=0 := by
    have hx : (d+q)/10=0 := by omega
    simpa only [List.reverse_cons,exit_append,exitCarry,q] using hx
  have h1drev : exitCarry (1::d::K).reverse 1=0 := by
    have hx : (1+exitCarry (d::K).reverse 1)/10=0 := by rw [hdrev]
    simpa only [List.reverse_cons,exit_append,exitCarry] using hx
  have h6rev : exitCarry (6::1::d::K).reverse 1=0 := by
    have hx : (6+exitCarry (1::d::K).reverse 1)/10=0 := by rw [h1drev]
    simpa only [List.reverse_cons,exit_append,exitCarry] using hx
  have hhiD : (digits (6::1::d::K).reverse 1).reverse=
      6::1::(d+q)::(digits K.reverse 1).reverse := by
    simp only [ffba_sixteen_following_reverse_digits_cons,h1drev,hdrev,
      q,hdqm,Nat.reduceAdd,Nat.reduceMod]
  let G := List.zipWith (·+·)
    (digits K 0++[4+exitCarry K 0])
    ((d+q)::(digits K.reverse 1).reverse)
  let e := d+1
  have hEword : E=9::7::e::G := by
    rw [hEform,hDword]
    simp only [phase16Prefix,h6rev,hhiD,digits,exitCarry,hdm0,hdd0,
      List.cons_append,List.zipWith_cons_cons,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,e,G]

  have hG : bounded G := by
    intro x hx
    apply hE x
    rw [hEword]
    exact List.mem_cons_of_mem 9
      (List.mem_cons_of_mem 7 (List.mem_cons_of_mem e hx))
  let g := exitCarry G.reverse 1
  have hg : g≤1 := exit_bound G.reverse 1 (by decide)
    (fun x hx => hG x (List.mem_reverse.mp hx))
  have helo : 4≤e := by dsimp only [e]; omega
  have hehi : e≤5 := by dsimp only [e]; omega
  have hed0 : e/10=0 := Nat.div_eq_of_lt (by omega)
  have hem : e%10=e := Nat.mod_eq_of_lt (by omega)
  have hegm : (e+g)%10=e+g := Nat.mod_eq_of_lt (by omega)
  have her : exitCarry (e::G).reverse 1=0 := by
    have hx : (e+g)/10=0 := by omega
    simpa only [List.reverse_cons,exit_append,exitCarry,g] using hx
  have h7r : exitCarry (7::e::G).reverse 1=0 := by
    have hx : (7+exitCarry (e::G).reverse 1)/10=0 := by rw [her]
    simpa only [List.reverse_cons,exit_append,exitCarry] using hx
  let H := N152CarrySeparation.NeutralRunInverse.aligned G 0 1
  let u := 2*e+g
  have headd : e+(e+g)=u := by dsimp only [u]; omega
  have hUword : U=9::15::u::H := by
    rw [hUform,hEword]
    simp only [aligned_cons,h7r,her,hem,hed0,hegm,headd,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,H]
  have hH : bounded H := by
    intro x hx
    apply hU x
    rw [hUword]
    exact List.mem_cons_of_mem 9
      (List.mem_cons_of_mem 15 (List.mem_cons_of_mem u hx))
  let cH := exitCarry H.reverse 0
  have hcH : cH≤1 := exit_bound H.reverse 0 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have hulo : 8≤u := by dsimp only [u]; omega
  have huhi : u≤11 := by dsimp only [u]; omega
  let r := exitCarry (u::H).reverse 0
  have hrq : r=(u+cH)/10 := by
    simp only [r,cH,List.reverse_cons,exit_append,exitCarry]
  have hr : r≤1 := by omega
  have h15r : exitCarry (15::u::H).reverse 0=1 := by
    have hx : (15+r)/10=1 := by omega
    simpa only [List.reverse_cons,exit_append,exitCarry,r] using hx
  have h9r : exitCarry (9::15::u::H).reverse 0=1 := by
    have hx : (9+exitCarry (15::u::H).reverse 0)/10=1 := by rw [h15r]
    simpa only [List.reverse_cons,exit_append,exitCarry] using hx
  have h15m : (15+r)%10=5+r := by omega
  have hhiU : (digits (9::15::u::H).reverse 0).reverse=
      0::(5+r)::((u+cH)%10)::(digits H.reverse 0).reverse := by
    simp only [ffba_sixteen_following_reverse_digits_cons,h15r,h15m,
      r,cH,Nat.reduceAdd,Nat.reduceMod]
  have hApr : (A++[4]).tail.tail.headD 0=A.tail.tail.headD 0 := by
    cases A with
    | nil =>
      have hx : (9:Nat)≤0 := by
        simpa only [List.tail_nil,List.headD_nil] using hthird
      omega
    | cons a L =>
      cases L with
      | nil =>
        have hx : (9:Nat)≤0 := by
          simpa only [List.tail_cons,List.tail_nil,List.headD_nil] using hthird
        omega
      | cons b N =>
        cases N with
        | nil =>
          have hx : (9:Nat)≤0 := by
            simpa only [List.tail_cons,List.headD_nil] using hthird
          omega
        | cons t W => rfl
  have hthirdEq : (u+1)%10+(5+r)=A.tail.tail.headD 0 := by
    have he := congrArg (fun L : List Nat => L.tail.tail.headD 0) hmap18
    simpa only [hUword,phase18Prefix,h9r,hhiU,digits,exitCarry,
      List.cons_append,List.zipWith_cons_cons,List.tail_cons,List.headD_cons,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,hApr] using he
  have hu8 : u=8 := by omega
  change c=0
  dsimp only [u,e,d] at hu8
  omega

/-- The complete phase14 residual after an actual neutral9 keeps low inlet1.
A reverse-one-zero target cannot finish at terminal16: each neutral cell
peels to the same shorter state, whose empty source has terminal18. -/
private def phase14NineResidual (Z : List Nat) : List Nat :=
  List.zipWith (·+·) (digits Z 1++[8+exitCarry Z 1])
    (9::(digits Z.reverse 0).reverse)

private theorem phase14_nine_residual_length (Z : List Nat) :
    (phase14NineResidual Z).length=Z.length+1 := by
  simp only [phase14NineResidual,List.length_zipWith,List.length_append,
    digits_length,List.length_cons,List.length_nil,List.length_reverse,
    Nat.min_self]

private theorem phase14_nine_residual_no_zero
    (Z J : List Nat) (hZr : exitCarry Z.reverse 0=0)
    (hmap : phase14NineResidual Z=J++[16])
    (hJr : exitCarry J.reverse 1=0) : False := by
  induction Z generalizing J with
  | nil =>
    have hlen := congrArg List.length hmap
    rw [phase14_nine_residual_length] at hlen
    simp only [List.length_nil,List.length_append,List.length_cons] at hlen
    have hJn : J=[] := List.length_eq_zero.mp (by omega)
    subst J
    have hh := congrArg (fun L : List Nat => L.headD 0) hmap
    have hx : (18:Nat)=16 := by
      simpa only [phase14NineResidual,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        List.headD_cons,Nat.reduceAdd] using hh
    omega
  | cons x K ih =>
    have hsource : (x+exitCarry K.reverse 0)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hZr
    have hxhi : x≤9 := by omega
    cases J with
    | nil =>
      have hlen := congrArg List.length hmap
      rw [phase14_nine_residual_length] at hlen
      simp only [List.length_append,List.length_cons,List.length_nil,
        List.nil_append] at hlen
      omega
    | cons b L =>
      have hhead : (x+1)%10+9=b := by
        have hh := congrArg (fun W : List Nat => W.headD 0) hmap
        simpa only [phase14NineResidual,digits,exitCarry,List.cons_append,
          List.zipWith_cons_cons,List.headD_cons] using hh
      have htarget : (b+exitCarry L.reverse 1)/10=0 := by
        simpa only [List.reverse_cons,exit_append,exitCarry] using hJr
      have hx9 : x=9 := by omega
      have hb9 : b=9 := by omega
      have hKr : exitCarry K.reverse 0=0 := by omega
      have hLr : exitCarry L.reverse 1=0 := by omega
      have hstep : phase14NineResidual (9::K)=9::phase14NineResidual K := by
        simp only [phase14NineResidual,digits,exitCarry,
          ffba_sixteen_following_reverse_digits_cons,hKr,List.cons_append,
          List.zipWith_cons_cons,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      have htail : phase14NineResidual K=L++[16] := by
        have he : 9::phase14NineResidual K=9::(L++[16]) := by
          simpa only [hx9,hb9,hstep,List.cons_append] using hmap
        exact (List.cons.inj he).2
      exact ih L hKr htail hLr

/-- The complete phase14 word fixes the same following B reverse-one outlet
away from zero. The neutral9 case uses the finite residual, not a dropped
low carry or a truncated terminal. -/
theorem phase14_ten_one_following_nonzero
    (f : Nat) (H U J : List Nat)
    (hH : bounded H) (hU : bounded U)
    (hf : f=9 ∨ f=10)
    (hfr : exitCarry (f::H).reverse 0=1)
    (hUform : U=N152CarrySeparation.NeutralRunInverse.aligned
      (2::4::5::f::H) 0 0)
    (hmap : phase14Prefix U=(11::12::10::1::J)++[16]) :
    exitCarry J.reverse 1≠0 := by
  let c := exitCarry H.reverse 0
  have hc : c≤1 := exit_bound H.reverse 0 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have hfrq : (f+c)/10=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry,c] using hfr
  have h5r : exitCarry (5::f::H).reverse 0=0 := by
    have hx : (5+exitCarry (f::H).reverse 0)/10=0 := by rw [hfr]
    simpa only [List.reverse_cons,exit_append,exitCarry] using hx
  have h4r : exitCarry (4::5::f::H).reverse 0=0 := by
    have hx : (4+exitCarry (5::f::H).reverse 0)/10=0 := by rw [h5r]
    simpa only [List.reverse_cons,exit_append,exitCarry] using hx
  let j := f%10+(f+c)%10
  let Z := N152CarrySeparation.NeutralRunInverse.aligned H (f/10) 0
  have hUword : U=4::8::11::j::Z := by
    simp only [hUform,aligned_cons,h4r,h5r,hfr,c,j,Z,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]
  have hjcases : j=9 ∨ j=0 ∨ j=1 := by
    dsimp only [j]
    rcases hf with hf9|hf10
    · rw [hf9] at hfrq ⊢
      omega
    · rw [hf10] at hfrq ⊢
      omega
  have hjhi : j≤9 := by omega
  have hZ : bounded Z := by
    intro x hx
    apply hU x
    rw [hUword]
    exact List.mem_cons_of_mem 4 (List.mem_cons_of_mem 8
      (List.mem_cons_of_mem 11 (List.mem_cons_of_mem j hx)))
  let q := exitCarry Z.reverse 0
  have hq : q≤1 := exit_bound Z.reverse 0 (by decide)
    (fun x hx => hZ x (List.mem_reverse.mp hx))
  let r := exitCarry (j::Z).reverse 0
  have hrq : r=(j+q)/10 := by
    simp only [r,q,List.reverse_cons,exit_append,exitCarry]
  have hr : r≤1 := by omega
  have h11r : exitCarry (11::j::Z).reverse 0=1 := by
    have hx : (11+r)/10=1 := by omega
    simpa only [List.reverse_cons,exit_append,exitCarry,r] using hx
  have h8r : exitCarry (8::11::j::Z).reverse 0=0 := by
    have hx : (8+exitCarry (11::j::Z).reverse 0)/10=0 := by rw [h11r]
    simpa only [List.reverse_cons,exit_append,exitCarry] using hx
  have h4rU : exitCarry (4::8::11::j::Z).reverse 0=0 := by
    have hx : (4+exitCarry (8::11::j::Z).reverse 0)/10=0 := by rw [h8r]
    simpa only [List.reverse_cons,exit_append,exitCarry] using hx
  have h11m : (11+r)%10=1+r := by omega
  have hhiU : (digits (4::8::11::j::Z).reverse 0).reverse=
      4::9::(1+r)::((j+q)%10)::(digits Z.reverse 0).reverse := by
    simp only [ffba_sixteen_following_reverse_digits_cons,h8r,h11r,h11m,
      r,q,Nat.reduceAdd,Nat.reduceMod]
  have hthird : (j+1)%10+(1+r)=1 := by
    have he := congrArg (fun L : List Nat => L.tail.tail.tail.headD 0) hmap
    simpa only [hUword,phase14Prefix,h4rU,hhiU,digits,exitCarry,
      List.cons_append,List.zipWith_cons_cons,List.tail_cons,List.headD_cons,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using he
  have hj9 : j=9 := by omega
  have hr0 : r=0 := by omega
  have hq0 : q=0 := by omega
  have hU9 : U=4::8::11::9::Z := by
    simpa only [hj9] using hUword
  have h4r9 : exitCarry (4::8::11::9::Z).reverse 0=0 := by
    simpa only [hj9] using h4rU
  have hhi9 : (digits (4::8::11::9::Z).reverse 0).reverse=
      4::9::1::9::(digits Z.reverse 0).reverse := by
    simpa only [hj9,hr0,hq0,Nat.reduceAdd,Nat.reduceMod] using hhiU
  have hfactor : phase14Prefix U=11::12::10::1::phase14NineResidual Z := by
    rw [hU9]
    simp only [phase14Prefix,h4r9,hhi9,phase14NineResidual,digits,exitCarry,
      List.cons_append,List.zipWith_cons_cons,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod]
  have hres : phase14NineResidual Z=J++[16] := by
    have he := congrArg (fun L : List Nat => L.tail.tail.tail.tail)
      (hfactor.symm.trans hmap)
    simpa only [List.cons_append,List.tail_cons] using he
  intro hzero
  exact phase14_nine_residual_no_zero Z J hq0 hres hzero

private theorem same_ten_one_third_not_one
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (V B : List Nat) (htrace : PhaseTenTwelveOneTwoFourTrace Q V B)
    (hVbound : bounded (Q 13))
    (hthird5 : (Q 13).tail.tail.headD 0=5)
    (hfourth : (Q 13).tail.tail.tail.headD 0=9 ∨
      (Q 13).tail.tail.tail.headD 0=10)
    (h13r : exitCarry (Q 13).tail.tail.tail.reverse 0=1)
    (hB10 : B.tail.headD 0=10)
    (h19lo : 9≤(Q 19).tail.tail.headD 0) :
    B.tail.tail.headD 0≠1 := by
  intro hB1
  rcases htrace with
    ⟨hrow13,hrow14,hB12,htrace15,hlater,hearly,hthird,hhead2,hsecond4,hrest⟩
  have hends := htrace15.1
  have ht16 := htrace15.2.1
  have ht18 := htrace15.2.2.1.1
  rcases hends with ⟨_,_,_,hmap14,_,_⟩
  rcases ht16 with
    ⟨hB,hBne,h15,hBf,hBr,hDb,h16,h17,hEb0,h18,hEf,hEr,hElast,hEdrop,hBends⟩
  rcases ht18 with ⟨hUb0,h18same,hAb,hAne,hmap18,h20,hAf,hAr,hAends⟩
  have hBprefix : ∃ J, B=12::10::1::J := by
    cases hword : B with
    | nil =>
      have hx : (0:Nat)=12 := by
        simpa only [hword,List.headD_nil] using hB12
      omega
    | cons b B1 =>
      have hb : b=12 := by
        simpa only [hword,List.headD_cons] using hB12
      subst b
      cases B1 with
      | nil =>
        have hx : (0:Nat)=10 := by
          simpa only [hword,List.tail_cons,List.headD_nil] using hB10
        omega
      | cons b B2 =>
        have hb : b=10 := by
          simpa only [hword,List.tail_cons,List.headD_cons] using hB10
        subst b
        cases B2 with
        | nil =>
          have hx : (0:Nat)=1 := by
            simpa only [hword,List.tail_cons,List.headD_nil] using hB1
          omega
        | cons b J =>
          have hb : b=1 := by
            simpa only [hword,List.tail_cons,List.headD_cons] using hB1
          subst b
          exact ⟨J,rfl⟩
  obtain ⟨J,hBj⟩ := hBprefix
  have hJ : bounded J := by
    intro x hx
    apply hB x
    rw [hBj]
    exact List.mem_cons_of_mem 12
      (List.mem_cons_of_mem 10 (List.mem_cons_of_mem 1 hx))
  have hEb : bounded (Q 17) := by simpa only [h17] using hEb0
  have hUb : bounded (Q 18) := by simpa only [h18] using hUb0
  have hUform18 :
      Q 18=N152CarrySeparation.NeutralRunInverse.aligned (Q 17) 1 1 := by
    simpa only [h17] using h18
  have hm18 : phase18Prefix (Q 18)=Q 19++[4] := by
    simpa only [h18] using hmap18
  have hJzero := phase16_ten_one_following_zero
    J (N152CarrySeparation.NeutralRunInverse.aligned B 1 1)
    (Q 17) (Q 18) (Q 19) hJ hDb hEb hUb
    (by rw [hBj]) h17 hUform18 hm18 h19lo
  have h14 := h 14 (by decide)
  change Accept (leftFrame (tableFrame 14) 0 8 16)
    (Q 14++[8,8]) (Q 15++[16,16]) at h14
  have hU14 : bounded (Q 14) := by
    intro x hx
    exact h14.1 x (List.mem_append_left _ hx)
  have hUform14 :
      Q 14=N152CarrySeparation.NeutralRunInverse.aligned (Q 13) 0 0 := by
    simpa only [hrow13] using hrow14
  have hm14 : phase14Prefix (Q 14)=(11::12::10::1::J)++[16] := by
    simpa only [hrow14,h15,hBj] using hmap14
  have hprefix : ∃ f H, Q 13=2::4::5::f::H ∧ (f=9 ∨ f=10) := by
    cases hword : Q 13 with
    | nil =>
      have hx : (0:Nat)=2 := by
        simpa only [hword,List.headD_nil] using hhead2
      omega
    | cons a P =>
      have ha : a=2 := by
        simpa only [hword,List.headD_cons] using hhead2
      subst a
      cases P with
      | nil =>
        have hx : (0:Nat)=4 := by
          simpa only [hword,List.tail_cons,List.headD_nil] using hsecond4
        omega
      | cons b L =>
        have hb : b=4 := by
          simpa only [hword,List.tail_cons,List.headD_cons] using hsecond4
        subst b
        cases L with
        | nil =>
          have hx : (0:Nat)=5 := by
            simpa only [hword,List.tail_cons,List.headD_nil] using hthird5
          omega
        | cons c M =>
          have hc : c=5 := by
            simpa only [hword,List.tail_cons,List.headD_cons] using hthird5
          subst c
          cases M with
          | nil =>
            have hx : (0:Nat)=9 ∨ (0:Nat)=10 := by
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
  have hfr : exitCarry (f::H).reverse 0=1 := by
    simpa only [hVword,List.tail_cons] using h13r
  have hUexact :
      Q 14=N152CarrySeparation.NeutralRunInverse.aligned (2::4::5::f::H) 0 0 := by
    simpa only [hVword] using hUform14
  exact phase14_ten_one_following_nonzero
    f H (Q 14) J hH hU14 hf hfr hUexact hm14 hJzero

end ThirteenTwelveSixteenTwelveOneThird

/-- Keep the complete original word and every previous port. Only the
B.third1 sub-arm is removed; the remaining two coefficients are retained. -/
theorem returning_phase10_twelve_one_sixteen_twelve_one_third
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
              exitCarry B.tail.tail.reverse 1=0) ∧
          (F.headD 0=16 → D.tail.headD 0=12 →
            exitCarry D.tail.tail.reverse 1=1 →
            (Q 16).tail.headD 0=1 ∧ (Q 17).tail.headD 0=7 ∧
              exitCarry (Q 17).tail.tail.reverse 1=0 ∧
              (Q 19).tail.headD 0=5 ∧
              exitCarry (Q 19).tail.tail.reverse 0=1 ∧
              9≤(Q 19).tail.tail.headD 0 ∧
              (Q 20).tail.headD 0=12 ∧ (Q 21).tail.headD 0=10 ∧
              ((exitCarry (Q 21).tail.tail.reverse 1=0 ∧
                  (Q 22).tail.headD 0=0 ∧ (Q 23).headD 0=6) ∨
               (exitCarry (Q 21).tail.tail.reverse 1=1 ∧
                  (Q 22).tail.headD 0=1 ∧ (Q 23).headD 0=7))) ∧
          (F.headD 0=16 → D.tail.headD 0=12 →
            exitCarry D.tail.tail.reverse 1=1 →
            B.tail.tail.headD 0=2 ∨ B.tail.tail.headD 0=3) := by
  obtain ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,hU,hUne,h7word,hUr,hUf,h8fromU,h8f,hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour,hset,hFset,hlinked,hlate,hcorrelation,hBsecond,hsixteen,hnotnine,hfollowing,htwelve0,htwelve1,hlater1⟩ :=
    returning_phase10_twelve_one_sixteen_twelve_one_later
      Q h R z hz hrow10 V B htrace
  have hthird23 : (F.headD 0=16 → D.tail.headD 0=12 →
            exitCarry D.tail.tail.reverse 1=1 →
            B.tail.tail.headD 0=2 ∨ B.tail.tail.headD 0=3) := by
    intro hF16 hd12 hone
    obtain ⟨H,A2,P,hDword,hHr,hAword,hAfull,hTword,hPword,
      hP,hPne,hPf,hPlo,hphase12,hfourth,hfifth,h13r,hU3,hU4,
      hB10,hBsmall,hBzero⟩ := htwelve1 hF16 hd12 hone
    have hlate := hlater1 hF16 hd12 hone
    have h19lo : 9≤(Q 19).tail.tail.headD 0 := hlate.2.2.2.2.2.1
    have hd10 : D.headD 0=10 := (hsixteen hF16).2.1
    have hlate10 := ffba_sixteen_following_late_ten_ports
      _ _ _ _ _ _ _ hcorrelation hd10
    obtain ⟨hU12,h13,h13b,h13f,h13rr,h14⟩ :=
      returning_phase12_two_fourteen_prefix Q h
        (0::4::N152CarrySeparation.NeutralRunInverse.aligned T 1 1) h12
    have hVbound : bounded (Q 13) := by simpa only [h13] using h13b
    have hnotone := ThirteenTwelveSixteenTwelveOneThird.same_ten_one_third_not_one
      Q h V B hold hVbound hlate10.2.2 hfourth h13r hB10 h19lo
    rcases hBsmall with h1|h2|h3
    · exact False.elim (hnotone h1)
    · exact Or.inl h2
    · exact Or.inr h3
  exact ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,hU,hUne,h7word,hUr,hUf,h8fromU,h8f,hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour,hset,hFset,hlinked,hlate,hcorrelation,hBsecond,hsixteen,hnotnine,hfollowing,htwelve0,htwelve1,hlater1,hthird23⟩

#print axioms ThirteenTwelveSixteenTwelveOneThird.phase16_ten_one_following_zero
#print axioms ThirteenTwelveSixteenTwelveOneThird.phase14_ten_one_following_nonzero
#print axioms returning_phase10_twelve_one_sixteen_twelve_one_third
end UniformCapLeftTailDynamics
