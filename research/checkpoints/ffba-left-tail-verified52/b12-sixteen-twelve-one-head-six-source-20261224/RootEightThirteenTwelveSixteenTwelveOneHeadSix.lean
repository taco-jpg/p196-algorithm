import P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveSixteenTwelveOneThird

/-! Complete phase16/18/20 words refine the surviving D12/carry-one
B.third2/3 arms without selecting another B or another phase19 word. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTenNineElevenSource PhaseTwelvePrefix PhaseFourteenPrefix
open PhaseSixteenPrefix PhaseEighteenPrefix PhaseTwentyPrefix
open PhaseEightSixteenPrefix PhaseNineTwoCellSource PhaseSevenTwelveOneSource
open PhaseFourteenHeadTwoThird PhaseFifteenTwelveOneSecond
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace ThirteenTwelveSixteenTwelveOneHeadSix

private theorem three_prefix_terminal_pullback
    (a b c t : Nat) (R X : List Nat)
    (ha : a≠t) (hb : b≠t) (hc : c≠t)
    (hmap : a::b::c::R=X++[t]) :
    ∃ Y, X=a::b::c::Y ∧ R=Y++[t] := by
  cases X with
  | nil =>
    have hh : a=t := by
      simpa only [List.nil_append,List.headD_cons] using
        congrArg (fun L : List Nat => L.headD 0) hmap
    exact False.elim (ha hh)
  | cons x X =>
    have hx : a=x := by
      simpa only [List.cons_append,List.headD_cons] using
        congrArg (fun L : List Nat => L.headD 0) hmap
    subst x
    have hmap1 : b::c::R=X++[t] := by
      exact (List.cons.inj (by simpa only [List.cons_append] using hmap)).2
    cases X with
    | nil =>
      have hh : b=t := by
        simpa only [List.nil_append,List.headD_cons] using
          congrArg (fun L : List Nat => L.headD 0) hmap1
      exact False.elim (hb hh)
    | cons y X =>
      have hy : b=y := by
        simpa only [List.cons_append,List.headD_cons] using
          congrArg (fun L : List Nat => L.headD 0) hmap1
      subst y
      have hmap2 : c::R=X++[t] := by
        exact (List.cons.inj (by simpa only [List.cons_append] using hmap1)).2
      cases X with
      | nil =>
        have hh : c=t := by
          simpa only [List.nil_append,List.headD_cons] using
            congrArg (fun L : List Nat => L.headD 0) hmap2
        exact False.elim (hc hh)
      | cons z Y =>
        have hz : c=z := by
          simpa only [List.cons_append,List.headD_cons] using
            congrArg (fun L : List Nat => L.headD 0) hmap2
        subst z
        have htail : R=Y++[t] := by
          exact (List.cons.inj (by simpa only [List.cons_append] using hmap2)).2
        exact ⟨Y,rfl,htail⟩

def phase16AfterThird (K : List Nat) (d : Nat) : List Nat :=
  List.zipWith (·+·) (digits K 0++[4+exitCarry K 0])
    ((d+exitCarry K.reverse 1)::(digits K.reverse 1).reverse)

def phase18AfterThird (H : List Nat) (u : Nat) : List Nat :=
  List.zipWith (·+·) (digits H 1++[2+exitCarry H 1])
    (((u+exitCarry H.reverse 0)%10)::(digits H.reverse 0).reverse)

def phase20AfterThird (K : List Nat) (w : Nat) : List Nat :=
  List.zipWith (·+·) (digits K ((w+1)/10)++[8+exitCarry K ((w+1)/10)])
    (((w+exitCarry K.reverse 0)%10)::(digits K.reverse 0).reverse)

/-- The complete phase16/18 images retain the actual two reverse carries
and every suffix. The final phase18 low inlet is1. -/
theorem phase16_ten_two_three_phase19_words
    (b : Nat) (J D E U A : List Nat)
    (hb : b=2 ∨ b=3)
    (hJ : bounded J) (hD : bounded D) (hE : bounded E) (hU : bounded U)
    (hDform : D=N152CarrySeparation.NeutralRunInverse.aligned (12::10::b::J) 1 1)
    (hEform : E=phase16Prefix D)
    (hEzero : exitCarry E.tail.tail.reverse 1=0)
    (hUform : U=N152CarrySeparation.NeutralRunInverse.aligned E 1 1)
    (hmap18 : phase18Prefix U=A++[4]) :
    ∃ c g K G H Y,
      c=exitCarry J.reverse 1 ∧ c≤1 ∧
      K=N152CarrySeparation.NeutralRunInverse.aligned J 0 1 ∧ bounded K ∧
      D=6::1::(2*b+1+c)::K ∧
      G=phase16AfterThird K (2*b+1+c) ∧ bounded G ∧
      E=9::7::(2*b+2+c)::G ∧
      g=exitCarry G.reverse 1 ∧ g≤1 ∧ 2*b+2+c+g≤9 ∧
      H=N152CarrySeparation.NeutralRunInverse.aligned G 0 1 ∧ bounded H ∧
      U=9::15::(4*b+4+2*c+g)::H ∧
      A=13::5::(4*b+1+2*c+g)::Y ∧
      phase18AfterThird H (4*b+4+2*c+g)=Y++[4] := by
  have hblo : 2≤b := by omega
  have hbhi : b≤3 := by omega
  let c := exitCarry J.reverse 1
  have hc : c≤1 := exit_bound J.reverse 1 (by decide)
    (fun x hx => hJ x (List.mem_reverse.mp hx))
  have hbr : exitCarry (b::J).reverse 1=0 := by
    have hq : (b+c)/10=0 := by omega
    simpa only [List.reverse_cons,exit_append,exitCarry,c] using hq
  have h10r : exitCarry (10::b::J).reverse 1=1 := by
    have hq : (10+exitCarry (b::J).reverse 1)/10=1 := by rw [hbr]
    simpa only [List.reverse_cons,exit_append,exitCarry] using hq
  let K := N152CarrySeparation.NeutralRunInverse.aligned J 0 1
  let d := 2*b+1+c
  have hdm : (b+1)%10+(b+c)%10=d := by dsimp only [d]; omega
  have hbd : (b+1)/10=0 := Nat.div_eq_of_lt (by omega)
  have hDword : D=6::1::d::K := by
    simpa only [aligned_cons,h10r,hbr,hdm,hbd,c,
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
  have hdlo : 5≤d := by dsimp only [d]; omega
  have hdhi : d≤8 := by dsimp only [d]; omega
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
  let G := phase16AfterThird K d
  let e := d+1
  have hEword : E=9::7::e::G := by
    rw [hEform,hDword]
    simp only [phase16Prefix,h6rev,hhiD,digits,exitCarry,hdm0,hdd0,
      List.cons_append,List.zipWith_cons_cons,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,e,G,phase16AfterThird,q]
  have hG : bounded G := by
    intro x hx
    apply hE x
    rw [hEword]
    exact List.mem_cons_of_mem 9
      (List.mem_cons_of_mem 7 (List.mem_cons_of_mem e hx))
  let g := exitCarry G.reverse 1
  have hg : g≤1 := exit_bound G.reverse 1 (by decide)
    (fun x hx => hG x (List.mem_reverse.mp hx))
  have her : exitCarry (e::G).reverse 1=0 := by
    simpa only [hEword,List.tail_cons] using hEzero
  have hegq : (e+g)/10=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry,g] using her
  have heg : e+g≤9 := by omega
  have helo : 6≤e := by dsimp only [e]; omega
  have hehi : e≤9 := by dsimp only [e]; omega
  have hed0 : e/10=0 := Nat.div_eq_of_lt (by omega)
  have hem : e%10=e := Nat.mod_eq_of_lt (by omega)
  have hegm : (e+g)%10=e+g := Nat.mod_eq_of_lt (by omega)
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
  have hulo : 12≤u := by dsimp only [u]; omega
  have huhi : u≤18 := by
    apply hU u
    rw [hUword]
    exact List.mem_cons_of_mem 9
      (List.mem_cons_of_mem 15 (List.mem_cons_self))
  let qH := exitCarry H.reverse 0
  have hqH : qH≤1 := exit_bound H.reverse 0 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have hur : exitCarry (u::H).reverse 0=1 := by
    have hx : (u+qH)/10=1 := by omega
    simpa only [List.reverse_cons,exit_append,exitCarry,qH] using hx
  have h15r : exitCarry (15::u::H).reverse 0=1 := by
    have hx : (15+exitCarry (u::H).reverse 0)/10=1 := by rw [hur]
    simpa only [List.reverse_cons,exit_append,exitCarry] using hx
  have h9r : exitCarry (9::15::u::H).reverse 0=1 := by
    have hx : (9+exitCarry (15::u::H).reverse 0)/10=1 := by rw [h15r]
    simpa only [List.reverse_cons,exit_append,exitCarry] using hx
  have hhiU : (digits (9::15::u::H).reverse 0).reverse=
      0::6::((u+qH)%10)::(digits H.reverse 0).reverse := by
    simp only [ffba_sixteen_following_reverse_digits_cons,h15r,hur,
      qH,Nat.reduceAdd,Nat.reduceMod]
  have hud : (u+1)/10=1 := by omega
  let a := 4*b+1+2*c+g
  have haeq : (u+1)%10+6=a := by
    dsimp only [u,e,d,a]
    omega
  have hfactor : phase18Prefix U=13::5::a::phase18AfterThird H u := by
    rw [hUword]
    simp only [phase18Prefix,h9r,hhiU,digits,exitCarry,hud,haeq,
      List.cons_append,List.zipWith_cons_cons,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,phase18AfterThird,qH]
  have halo : 9≤a := by dsimp only [a]; omega
  obtain ⟨Y,hAword,hres⟩ := three_prefix_terminal_pullback
    13 5 a 4 (phase18AfterThird H u) A (by decide) (by decide)
    (by omega) (hfactor.symm.trans hmap18)
  have edef : e=2*b+2+c := by dsimp only [e,d]; omega
  have udef : u=4*b+4+2*c+g := by dsimp only [u,e,d]; omega
  exact ⟨c,g,K,G,H,Y,rfl,hc,rfl,hK,hDword,
    rfl,hG,by simpa only [edef] using hEword,rfl,hg,
    by simpa only [edef] using heg,rfl,hH,
    by simpa only [udef] using hUword,hAword,
    by simpa only [udef] using hres⟩

private theorem phase20_small_third_scalar
    (a c q : Nat) (hc : c≤1) (hq : q≤1)
    (ha : (9≤a ∧ a≤12) ∨ a=15) (hr : (a+c)/10=1) :
    (a%10+(a+c)%10+1)%10+
      (2+(a%10+(a+c)%10+q)/10)≤8 := by
  let w := a%10+(a+c)%10
  change (w+1)%10+(2+(w+q)/10)≤8
  rcases ha with ⟨ha9,ha12⟩|ha15
  · by_cases h9 : a=9
    · have hc1 : c=1 := by rw [h9] at hr; omega
      have hw : w=9 := by dsimp only [w]; rw [h9,hc1]
      rw [hw]
      simp only [Nat.reduceAdd,Nat.reduceMod]
      omega
    · have ha10 : 10≤a := by omega
      have hw5 : w≤5 := by dsimp only [w]; omega
      have hm : (w+1)%10=w+1 := Nat.mod_eq_of_lt (by omega)
      have hd : (w+q)/10=0 := Nat.div_eq_of_lt (by omega)
      rw [hm,hd]
      omega
  · have hwlo : 10≤w := by dsimp only [w]; rw [ha15]; omega
    have hwhi : w≤11 := by dsimp only [w]; rw [ha15]; omega
    have hm : (w+1)%10=w-9 := by omega
    have hd : (w+q)/10=1 := by omega
    rw [hm,hd]
    omega

/-- The complete phase20 image of the specified actual phase19 third
coefficients has its following reverse-one outlet0. The residual terminal16
and the actual forward quotient after w are retained. -/
theorem phase19_small_third_phase21_reverse_zero
    (a : Nat) (Y W S : List Nat)
    (hY : bounded Y) (hW : bounded W) (hS : bounded S)
    (ha : (9≤a ∧ a≤12) ∨ a=15)
    (hAr : exitCarry (a::Y).reverse 0=1)
    (hWform : W=N152CarrySeparation.NeutralRunInverse.aligned (13::5::a::Y) 1 0)
    (hmap20 : phase20Prefix W=S++[16]) :
    ∃ w K s Z,
      w=a%10+(a+exitCarry Y.reverse 0)%10 ∧
      K=N152CarrySeparation.NeutralRunInverse.aligned Y (a/10) 0 ∧ bounded K ∧
      W=7::12::w::K ∧
      s=(w+1)%10+(2+exitCarry (w::K).reverse 0) ∧
      s≤8 ∧ bounded Z ∧ S=7::10::s::Z ∧
      phase20AfterThird K w=Z++[16] ∧
      exitCarry S.tail.tail.reverse 1=0 := by
  let c := exitCarry Y.reverse 0
  have hc : c≤1 := exit_bound Y.reverse 0 (by decide)
    (fun x hx => hY x (List.mem_reverse.mp hx))
  have har : (a+c)/10=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry,c] using hAr
  have h5r : exitCarry (5::a::Y).reverse 0=0 := by
    have hx : (5+exitCarry (a::Y).reverse 0)/10=0 := by rw [hAr]
    simpa only [List.reverse_cons,exit_append,exitCarry] using hx
  let w := a%10+(a+c)%10
  let K := N152CarrySeparation.NeutralRunInverse.aligned Y (a/10) 0
  have hWword : W=7::12::w::K := by
    simpa only [aligned_cons,h5r,hAr,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,c,w,K] using hWform
  have hK : bounded K := by
    intro x hx
    apply hW x
    rw [hWword]
    exact List.mem_cons_of_mem 7
      (List.mem_cons_of_mem 12 (List.mem_cons_of_mem w hx))
  have hw18 : w≤18 := by
    apply hW w
    rw [hWword]
    exact List.mem_cons_of_mem 7
      (List.mem_cons_of_mem 12 (List.mem_cons_self))
  let q := exitCarry K.reverse 0
  have hq : q≤1 := exit_bound K.reverse 0 (by decide)
    (fun x hx => hK x (List.mem_reverse.mp hx))
  let r := exitCarry (w::K).reverse 0
  have hrq : r=(w+q)/10 := by
    simp only [r,q,List.reverse_cons,exit_append,exitCarry]
  have hr : r≤1 := by omega
  have h12r : exitCarry (12::w::K).reverse 0=1 := by
    have hx : (12+r)/10=1 := by omega
    simpa only [List.reverse_cons,exit_append,exitCarry,r] using hx
  have h7r : exitCarry (7::12::w::K).reverse 0=0 := by
    have hx : (7+exitCarry (12::w::K).reverse 0)/10=0 := by rw [h12r]
    simpa only [List.reverse_cons,exit_append,exitCarry] using hx
  have h12m : (12+r)%10=2+r := by omega
  have hhiW : (digits (7::12::w::K).reverse 0).reverse=
      8::(2+r)::((w+q)%10)::(digits K.reverse 0).reverse := by
    simp only [ffba_sixteen_following_reverse_digits_cons,h12r,
      h12m,r,q,Nat.reduceAdd,Nat.reduceMod]
  let s := (w+1)%10+(2+r)
  have hs : s≤8 := by
    have hh := phase20_small_third_scalar a c q hc hq ha har
    simpa only [s,w,hrq] using hh
  have hfactor : phase20Prefix W=7::10::s::phase20AfterThird K w := by
    rw [hWword]
    simp only [phase20Prefix,h7r,hhiW,digits,exitCarry,
      List.cons_append,List.zipWith_cons_cons,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,s,phase20AfterThird,q]
  obtain ⟨Z,hSword,hres⟩ := three_prefix_terminal_pullback
    7 10 s 16 (phase20AfterThird K w) S (by decide) (by decide)
    (by omega) (hfactor.symm.trans hmap20)
  have hZ : bounded Z := by
    intro x hx
    apply hS x
    rw [hSword]
    exact List.mem_cons_of_mem 7
      (List.mem_cons_of_mem 10 (List.mem_cons_of_mem s hx))
  have hZr : exitCarry Z.reverse 1≤1 := exit_bound Z.reverse 1 (by decide)
    (fun x hx => hZ x (List.mem_reverse.mp hx))
  have hzero : exitCarry S.tail.tail.reverse 1=0 := by
    have hx : (s+exitCarry Z.reverse 1)/10=0 := Nat.div_eq_of_lt (by omega)
    simpa only [hSword,List.tail_cons,List.reverse_cons,exit_append,exitCarry] using hx
  exact ⟨w,K,s,Z,rfl,rfl,hK,hWword,rfl,hs,hZ,hSword,hres,hzero⟩

abbrev Phase21SmallThirdWords
    (a : Nat) (Y W S : List Nat) : Prop :=
  ∃ w K s Z,
    w=a%10+(a+exitCarry Y.reverse 0)%10 ∧
    K=N152CarrySeparation.NeutralRunInverse.aligned Y (a/10) 0 ∧ bounded K ∧
    W=7::12::w::K ∧
    s=(w+1)%10+(2+exitCarry (w::K).reverse 0) ∧
    s≤8 ∧ bounded Z ∧ S=7::10::s::Z ∧
    phase20AfterThird K w=Z++[16] ∧
    exitCarry S.tail.tail.reverse 1=0

abbrev TwelveOneHeadSixWords (Q : Nat → List Nat) (B : List Nat) : Prop :=
  ∃ b J c g K G H Y,
    B=12::10::b::J ∧ (b=2 ∨ b=3) ∧ bounded J ∧
    c=exitCarry J.reverse 1 ∧ c≤1 ∧
    K=N152CarrySeparation.NeutralRunInverse.aligned J 0 1 ∧ bounded K ∧
    Q 16=(6::1::(2*b+1+c)::K)++[14] ∧
    G=phase16AfterThird K (2*b+1+c) ∧ bounded G ∧
    Q 17=9::7::(2*b+2+c)::G ∧
    g=exitCarry G.reverse 1 ∧ g≤1 ∧ 2*b+2+c+g≤9 ∧
    H=N152CarrySeparation.NeutralRunInverse.aligned G 0 1 ∧ bounded H ∧
    Q 18=9::15::(4*b+4+2*c+g)::H ∧
    Q 19=13::5::(4*b+1+2*c+g)::Y ∧ bounded Y ∧
    phase18AfterThird H (4*b+4+2*c+g)=Y++[4] ∧
    ((b=2 ∨ c=1) →
      Phase21SmallThirdWords (4*b+1+2*c+g) Y (Q 20) (Q 21) ∧
      (Q 23).headD 0=6) ∧
    ((Q 23).headD 0=7 → b=3 ∧ c=0)

private theorem same_ten_two_three_head_six
    (Q : Nat → List Nat) (V B : List Nat)
    (htrace : PhaseTenTwelveOneTwoFourTrace Q V B)
    (hB10 : B.tail.headD 0=10)
    (hB23 : B.tail.tail.headD 0=2 ∨ B.tail.tail.headD 0=3)
    (h17zero : exitCarry (Q 17).tail.tail.reverse 1=0)
    (h19one : exitCarry (Q 19).tail.tail.reverse 0=1)
    (hstates :
      (exitCarry (Q 21).tail.tail.reverse 1=0 ∧
        (Q 22).tail.headD 0=0 ∧ (Q 23).headD 0=6) ∨
      (exitCarry (Q 21).tail.tail.reverse 1=1 ∧
        (Q 22).tail.headD 0=1 ∧ (Q 23).headD 0=7)) :
    TwelveOneHeadSixWords Q B := by
  have hB12 := htrace.2.2.1
  have hBprefix : ∃ b J, B=12::10::b::J ∧ (b=2 ∨ b=3) := by
    cases hw : B with
    | nil =>
      have hh : (0:Nat)=12 := by
        simpa only [hw,List.headD_nil] using hB12
      omega
    | cons x B1 =>
      have hx : x=12 := by
        simpa only [hw,List.headD_cons] using hB12
      subst x
      cases B1 with
      | nil =>
        have hh : (0:Nat)=10 := by
          simpa only [hw,List.tail_cons,List.headD_nil] using hB10
        omega
      | cons y B2 =>
        have hy : y=10 := by
          simpa only [hw,List.tail_cons,List.headD_cons] using hB10
        subst y
        cases B2 with
        | nil =>
          have hh : (0:Nat)=2 ∨ (0:Nat)=3 := by
            simpa only [hw,List.tail_cons,List.headD_nil] using hB23
          omega
        | cons b J =>
          have hb : b=2 ∨ b=3 := by
            simpa only [hw,List.tail_cons,List.headD_cons] using hB23
          exact ⟨b,J,rfl,hb⟩
  obtain ⟨b,J,hBword,hb⟩ := hBprefix
  have ht15 := htrace.2.2.2.1
  have ht16 := ht15.2.1
  have ht18 := ht15.2.2.1.1
  have ht20 := ht15.2.2.1.2.1
  obtain ⟨hB,hBne,h15,hBf,hBr,hD16,h16,h17,hE17,h18,hEf,hEr,
    hElast,hEdrop,hBends⟩ := ht16
  obtain ⟨hU18,h18same,hA19,hAne,hmap18,h20,hAf,hAr,hAends⟩ := ht18
  have hW20 := ht20.1
  have hS21 := ht20.2.2.1
  have hmap20 := ht20.2.2.2.1
  have hJ : bounded J := by
    intro x hx
    apply hB x
    rw [hBword]
    exact List.mem_cons_of_mem 12
      (List.mem_cons_of_mem 10 (List.mem_cons_of_mem b hx))
  let D16 := N152CarrySeparation.NeutralRunInverse.aligned B 1 1
  have hDform :
      D16=N152CarrySeparation.NeutralRunInverse.aligned (12::10::b::J) 1 1 := by
    simp only [D16,hBword]
  have hEform : Q 17=phase16Prefix D16 := h17
  have hEactual : bounded (Q 17) := by simpa only [h17] using hE17
  have hUactual : bounded (Q 18) := by simpa only [h18] using hU18
  have hUform : Q 18=N152CarrySeparation.NeutralRunInverse.aligned (Q 17) 1 1 := by
    simpa only [h17] using h18
  have hm18 : phase18Prefix (Q 18)=Q 19++[4] := by
    simpa only [h18] using hmap18
  obtain ⟨c,g,K,G,H,Y,hcdef,hc,hKdef,hK,hDword,hGdef,hG,hEword,
    hgdef,hg,heg,hHdef,hH,hUword,hAword,hres18⟩ :=
    phase16_ten_two_three_phase19_words b J D16 (Q 17) (Q 18) (Q 19)
      hb hJ hD16 hEactual hUactual hDform hEform h17zero hUform hm18
  have h16exact : Q 16=D16++[14] := h16
  have hQ16 : Q 16=(6::1::(2*b+1+c)::K)++[14] := by
    simpa only [hDword] using h16exact
  have hY : bounded Y := by
    intro x hx
    apply hA19 x
    rw [hAword]
    exact List.mem_cons_of_mem 13
      (List.mem_cons_of_mem 5 (List.mem_cons_of_mem (4*b+1+2*c+g) hx))
  have hWactual : bounded (Q 20) := by simpa only [h20] using hW20
  have hm20 : phase20Prefix (Q 20)=Q 21++[16] := by
    simpa only [h20] using hmap20
  have hWform : Q 20=N152CarrySeparation.NeutralRunInverse.aligned
      (13::5::(4*b+1+2*c+g)::Y) 1 0 := by
    simpa only [hAword] using h20
  have hAractual : exitCarry ((4*b+1+2*c+g)::Y).reverse 0=1 := by
    simpa only [hAword,List.tail_cons] using h19one
  have hsmall : (b=2 ∨ c=1) →
      Phase21SmallThirdWords (4*b+1+2*c+g) Y (Q 20) (Q 21) ∧
      (Q 23).headD 0=6 := by
    intro hbc
    have ha : (9≤4*b+1+2*c+g ∧ 4*b+1+2*c+g≤12) ∨
        4*b+1+2*c+g=15 := by
      rcases hbc with hb2|hc1
      · left
        rw [hb2]
        omega
      · rcases hb with hb2|hb3
        · left
          rw [hb2]
          omega
        · right
          rw [hb3,hc1] at heg ⊢
          omega
    have hwords := phase19_small_third_phase21_reverse_zero
      (4*b+1+2*c+g) Y (Q 20) (Q 21) hY hWactual hS21
      ha hAractual hWform hm20
    have hzero : exitCarry (Q 21).tail.tail.reverse 1=0 := by
      obtain ⟨w,K20,s,Z,hw,hK20,hKb,hWword,hsdef,hs,hZ,hSword,hres,hzero⟩ := hwords
      exact hzero
    have hhead : (Q 23).headD 0=6 := by
      rcases hstates with ⟨_,_,h6⟩|⟨h1,_,_⟩
      · exact h6
      · omega
    exact ⟨hwords,hhead⟩
  have hseven : (Q 23).headD 0=7 → b=3 ∧ c=0 := by
    intro h7
    have hbne : b≠2 := by
      intro h2
      have h6 := (hsmall (Or.inl h2)).2
      omega
    have hcne : c≠1 := by
      intro h1
      have h6 := (hsmall (Or.inr h1)).2
      omega
    exact ⟨by omega,by omega⟩
  exact ⟨b,J,c,g,K,G,H,Y,hBword,hb,hJ,hcdef,hc,hKdef,hK,hQ16,
    hGdef,hG,hEword,hgdef,hg,heg,hHdef,hH,hUword,hAword,hY,hres18,
    hsmall,hseven⟩

end ThirteenTwelveSixteenTwelveOneHeadSix

/-- Retain every previous same-word field. B.third2 or the actual
following reverse-one carry1 forces Q23.head6; head7 keeps only B.third3/carry0. -/
theorem returning_phase10_twelve_one_sixteen_twelve_one_head_six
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
            B.tail.tail.headD 0=2 ∨ B.tail.tail.headD 0=3) ∧
          (F.headD 0=16 → D.tail.headD 0=12 →
            exitCarry D.tail.tail.reverse 1=1 →
            ThirteenTwelveSixteenTwelveOneHeadSix.TwelveOneHeadSixWords Q B) := by
  obtain ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,hU,hUne,h7word,hUr,hUf,h8fromU,h8f,hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour,hset,hFset,hlinked,hlate,hcorrelation,hBsecond,hsixteen,hnotnine,hfollowing,htwelve0,htwelve1,hlater1,hthird23⟩ :=
    returning_phase10_twelve_one_sixteen_twelve_one_third
      Q h R z hz hrow10 V B htrace
  have hhead6 : (F.headD 0=16 → D.tail.headD 0=12 →
            exitCarry D.tail.tail.reverse 1=1 →
            ThirteenTwelveSixteenTwelveOneHeadSix.TwelveOneHeadSixWords Q B) := by
    intro hF16 hd12 hone
    obtain ⟨H,A2,P,hDword,hHr,hAword,hAfull,hTword,hPword,
      hP,hPne,hPf,hPlo,hphase12,hfourth,hfifth,h13r,hU3,hU4,
      hB10,hBsmall,hBzero⟩ := htwelve1 hF16 hd12 hone
    obtain ⟨h16one,h17seven,h17zero,h19five,h19one,h19lo,
      h20twelve,h21ten,hstates23⟩ := hlater1 hF16 hd12 hone
    exact ThirteenTwelveSixteenTwelveOneHeadSix.same_ten_two_three_head_six
      Q V B hold hB10 (hthird23 hF16 hd12 hone) h17zero h19one hstates23
  exact ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,hU,hUne,h7word,hUr,hUf,h8fromU,h8f,hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour,hset,hFset,hlinked,hlate,hcorrelation,hBsecond,hsixteen,hnotnine,hfollowing,htwelve0,htwelve1,hlater1,hthird23,hhead6⟩

#print axioms ThirteenTwelveSixteenTwelveOneHeadSix.phase16_ten_two_three_phase19_words
#print axioms ThirteenTwelveSixteenTwelveOneHeadSix.phase19_small_third_phase21_reverse_zero
#print axioms returning_phase10_twelve_one_sixteen_twelve_one_head_six
end UniformCapLeftTailDynamics
