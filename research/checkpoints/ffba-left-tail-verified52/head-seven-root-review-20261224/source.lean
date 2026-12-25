import P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveSixteenTwelveOneHeadSix
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySevenNineNineSecond

/-! SAME D12/carry-one head7: complete phase20/22/24/26/28 words
retain every suffix and actual port while sharpening the following cells. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTenNineElevenSource PhaseTwelvePrefix PhaseFourteenPrefix
open PhaseSixteenPrefix PhaseEighteenPrefix PhaseTwentyPrefix
open PhaseTwentyFourPrefix PhaseTwentyEightPrefix PhaseTwentySevenNineNineSecond
open PhaseEightSixteenPrefix PhaseNineTwoCellSource PhaseSevenTwelveOneSource
open PhaseFourteenHeadTwoThird PhaseFifteenTwelveOneSecond
open ThirteenTwelveSixteenTwelveOneHeadSix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace ThirteenTwelveSixteenTwelveOneHeadSeven

macro "head_seven_three_prefix_pullback" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveSixteenTwelveOneHeadSix
    `UniformCapLeftTailDynamics.ThirteenTwelveSixteenTwelveOneHeadSix.three_prefix_terminal_pullback))

private theorem two_prefix_terminal_pullback
    (a b t : Nat) (R X : List Nat) (ha : a≠t) (hb : b≠t)
    (hmap : a::b::R=X++[t]) :
    ∃ Y, X=a::b::Y ∧ R=Y++[t] := by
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
    have hmap1 : b::R=X++[t] := by
      exact (List.cons.inj (by simpa only [List.cons_append] using hmap)).2
    cases X with
    | nil =>
      have hh : b=t := by
        simpa only [List.nil_append,List.headD_cons] using
          congrArg (fun L : List Nat => L.headD 0) hmap1
      exact False.elim (hb hh)
    | cons y Y =>
      have hy : b=y := by
        simpa only [List.cons_append,List.headD_cons] using
          congrArg (fun L : List Nat => L.headD 0) hmap1
      subst y
      have htail : R=Y++[t] := by
        exact (List.cons.inj (by simpa only [List.cons_append] using hmap1)).2
      exact ⟨Y,rfl,htail⟩

def phase22AfterThird (M : List Nat) (v : Nat) : List Nat :=
  List.zipWith (·+·) (digits M 0++[4+exitCarry M 0])
    ((v+exitCarry M.reverse 1)::(digits M.reverse 1).reverse)

def phase24AfterSecond (R : List Nat) (u : Nat) : List Nat :=
  List.zipWith (·+·) (digits R 0++[2+exitCarry R 0])
    ((u+exitCarry R.reverse 0)::(digits R.reverse 0).reverse)

def phase26AfterSecond (S : List Nat) (v : Nat) : List Nat :=
  List.zipWith (·+·) (digits S 0++[8+exitCarry S 0])
    ((v+exitCarry S.reverse 0)::(digits S.reverse 0).reverse)

abbrev LargeThirdRows (a e w s d t : Nat) : Prop :=
  (a=13 ∧ e=0 ∧ w=6 ∧ s=9 ∧ d=1 ∧ t=1) ∨
  (a=13 ∧ e=1 ∧ w=7 ∧ s=10 ∧ d=0 ∧ t=2) ∨
  (a=13 ∧ e=1 ∧ w=7 ∧ s=10 ∧ d=1 ∧ t=3) ∨
  (a=14 ∧ e=0 ∧ w=8 ∧ s=11 ∧ d=0 ∧ t=4) ∨
  (a=14 ∧ e=0 ∧ w=8 ∧ s=11 ∧ d=1 ∧ t=5)

private theorem large_third_scalar_rows
    (a e w s d t : Nat) (ha : a=13 ∨ a=14)
    (he : e≤1) (hd : d≤1)
    (hw : w=2*a-20+e) (hw8 : w≤8)
    (hs : s=w+3) (hr : (s+d)/10=1)
    (ht : t=(s+1)%10+(s+d)%10+1) :
    LargeThirdRows a e w s d t := by
  rcases ha with rfl|rfl <;>
    rcases (show e=0 ∨ e=1 by omega) with rfl|rfl <;>
    rcases (show d=0 ∨ d=1 by omega) with rfl|rfl <;>
    simp only [LargeThirdRows] <;> omega

abbrev Phase19HeadSevenWords
    (a : Nat) (Y W S D C : List Nat) : Prop :=
  ∃ e w K s Z d v M N,
    e=exitCarry Y.reverse 0 ∧ e≤1 ∧
    w=a%10+(a+e)%10 ∧ 6≤w ∧ w≤8 ∧
    K=N152CarrySeparation.NeutralRunInverse.aligned Y 1 0 ∧ bounded K ∧
    W=7::12::w::K ∧
    s=w+3 ∧ 9≤s ∧ s≤11 ∧ bounded Z ∧ S=7::10::s::Z ∧
    phase20AfterThird K w=Z++[16] ∧
    d=exitCarry Z.reverse 1 ∧ d≤1 ∧ exitCarry (s::Z).reverse 1=1 ∧
    v=(s+1)%10+(s+d)%10 ∧ v≤4 ∧
    M=N152CarrySeparation.NeutralRunInverse.aligned Z 1 1 ∧ bounded M ∧
    D=15::1::v::M ∧
    N=phase22AfterThird M v ∧ bounded N ∧ C=7::(v+1)::N ∧
    LargeThirdRows a e w s d (v+1)

/-- The actual phase21 following outlet1 removes the w9 wrap.
The complete terminal16 and consumed10 equations keep the same suffixes. -/
theorem phase19_thirteen_fourteen_head_seven_words
    (a : Nat) (Y W S D C : List Nat)
    (ha : a=13 ∨ a=14) (hY : bounded Y) (hW : bounded W)
    (hS : bounded S) (hD : bounded D) (hC : bounded C)
    (hAr : exitCarry (a::Y).reverse 0=1)
    (hWform : W=N152CarrySeparation.NeutralRunInverse.aligned (13::5::a::Y) 1 0)
    (hm20 : phase20Prefix W=S++[16])
    (hSone : exitCarry S.tail.tail.reverse 1=1)
    (hDform : D=N152CarrySeparation.NeutralRunInverse.aligned S 0 1)
    (hm22 : phase22Prefix D=10::C) :
    Phase19HeadSevenWords a Y W S D C := by
  let e := exitCarry Y.reverse 0
  have he : e≤1 := exit_bound Y.reverse 0 (by decide)
    (fun x hx => hY x (List.mem_reverse.mp hx))
  have ha13 : 13≤a := by omega
  have ha14 : a≤14 := by omega
  have had : a/10=1 := by omega
  have h5r : exitCarry (5::a::Y).reverse 0=0 := by
    have hq : (5+exitCarry (a::Y).reverse 0)/10=0 := by rw [hAr]
    simpa only [List.reverse_cons,exit_append,exitCarry] using hq
  let w := a%10+(a+e)%10
  let K := N152CarrySeparation.NeutralRunInverse.aligned Y 1 0
  have hwlinear : w=2*a-20+e := by dsimp only [w]; omega
  have hwlo : 6≤w := by omega
  have hwhi : w≤9 := by omega
  have hWword : W=7::12::w::K := by
    simpa only [aligned_cons,h5r,hAr,had,e,w,K,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using hWform
  have hK : bounded K := by
    intro x hx
    apply hW x
    rw [hWword]
    exact List.mem_cons_of_mem 7
      (List.mem_cons_of_mem 12 (List.mem_cons_of_mem w hx))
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
  have hs12 : s≤12 := by
    have hh := Nat.mod_lt (w+1) (by decide : 0<10)
    dsimp only [s]
    omega
  have hfactor20 : phase20Prefix W=7::10::s::phase20AfterThird K w := by
    rw [hWword]
    simp only [phase20Prefix,h7r,hhiW,digits,exitCarry,
      List.cons_append,List.zipWith_cons_cons,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,s,phase20AfterThird,q]
  obtain ⟨Z,hSword,hres20⟩ := head_seven_three_prefix_pullback
    7 10 s 16 (phase20AfterThird K w) S (by decide) (by decide)
    (by omega) (hfactor20.symm.trans hm20)
  have hZ : bounded Z := by
    intro x hx
    apply hS x
    rw [hSword]
    exact List.mem_cons_of_mem 7
      (List.mem_cons_of_mem 10 (List.mem_cons_of_mem s hx))
  let d := exitCarry Z.reverse 1
  have hd : d≤1 := exit_bound Z.reverse 1 (by decide)
    (fun x hx => hZ x (List.mem_reverse.mp hx))
  have hsone : exitCarry (s::Z).reverse 1=1 := by
    simpa only [hSword,List.tail_cons] using hSone
  have hsd : (s+d)/10=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry,d] using hsone
  have hs9 : 9≤s := by omega
  have hw8 : w≤8 := by
    by_cases hw9 : w=9
    · have hs3 : s≤3 := by
        dsimp only [s]
        rw [hw9]
        simp only [Nat.reduceAdd,Nat.reduceMod]
        omega
      omega
    · omega
  have hr0 : r=0 := by rw [hrq]; exact Nat.div_eq_of_lt (by omega)
  have hwm : (w+1)%10=w+1 := Nat.mod_eq_of_lt (by omega)
  have hsdef : s=w+3 := by
    simp only [s,hr0,hwm,Nat.add_assoc,Nat.reduceAdd]
  have hs11 : s≤11 := by omega
  have hsdiv : (s+1)/10=1 := by omega
  have h10r : exitCarry (10::s::Z).reverse 1=1 := by
    have hx : (10+exitCarry (s::Z).reverse 1)/10=1 := by rw [hsone]
    simpa only [List.reverse_cons,exit_append,exitCarry] using hx
  let v := (s+1)%10+(s+d)%10
  have hv4 : v≤4 := by dsimp only [v]; omega
  let M := N152CarrySeparation.NeutralRunInverse.aligned Z 1 1
  have hDword : D=15::1::v::M := by
    rw [hDform,hSword]
    simp only [aligned_cons,h10r,hsone,hsdiv,d,v,M,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod]
  have hM : bounded M := by
    intro x hx
    apply hD x
    rw [hDword]
    exact List.mem_cons_of_mem 15
      (List.mem_cons_of_mem 1 (List.mem_cons_of_mem v hx))
  let qM := exitCarry M.reverse 1
  have hqM : qM≤1 := exit_bound M.reverse 1 (by decide)
    (fun x hx => hM x (List.mem_reverse.mp hx))
  have hvr : exitCarry (v::M).reverse 1=0 := by
    have hx : (v+qM)/10=0 := Nat.div_eq_of_lt (by omega)
    simpa only [List.reverse_cons,exit_append,exitCarry,qM] using hx
  have h1r : exitCarry (1::v::M).reverse 1=0 := by
    have hx : (1+exitCarry (v::M).reverse 1)/10=0 := by rw [hvr]
    simpa only [List.reverse_cons,exit_append,exitCarry] using hx
  have h15r : exitCarry (15::1::v::M).reverse 1=1 := by
    have hx : (15+exitCarry (1::v::M).reverse 1)/10=1 := by rw [h1r]
    simpa only [List.reverse_cons,exit_append,exitCarry] using hx
  have hvm : v%10=v := Nat.mod_eq_of_lt (by omega)
  have hvd : v/10=0 := Nat.div_eq_of_lt (by omega)
  have hvqm : (v+qM)%10=v+qM := Nat.mod_eq_of_lt (by omega)
  have hhiD : (digits (15::1::v::M).reverse 1).reverse=
      5::1::(v+qM)::(digits M.reverse 1).reverse := by
    simp only [ffba_sixteen_following_reverse_digits_cons,h1r,hvr,
      qM,hvqm,Nat.reduceAdd,Nat.reduceMod]
  let N := phase22AfterThird M v
  have hfactor22 : phase22Prefix D=10::7::(v+1)::N := by
    rw [hDword]
    simp only [phase22Prefix,h15r,hhiD,digits,exitCarry,hvm,hvd,
      List.cons_append,List.zipWith_cons_cons,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,N,phase22AfterThird,qM]
  have hCword : C=7::(v+1)::N := by
    exact (List.cons.inj (hfactor22.symm.trans hm22)).2.symm
  have hN : bounded N := by
    intro x hx
    apply hC x
    rw [hCword]
    exact List.mem_cons_of_mem 7 (List.mem_cons_of_mem (v+1) hx)
  have hrows : LargeThirdRows a e w s d (v+1) :=
    large_third_scalar_rows a e w s d (v+1) ha he hd
      hwlinear hw8 hsdef hsd rfl
  exact ⟨e,w,K,s,Z,d,v,M,N,rfl,he,rfl,hwlo,hw8,rfl,hK,hWword,
    hsdef,hs9,hs11,hZ,hSword,hres20,rfl,hd,hsone,rfl,hv4,
    rfl,hM,hDword,rfl,hN,hCword,hrows⟩

abbrev SixLaterRows (t c y f p k : Nat) : Prop :=
  (t=2 ∧ c=1 ∧ y=11 ∧ f=1 ∧ p=9 ∧ k=1) ∨
  (t=3 ∧ c=0 ∧ y=12 ∧ f=0 ∧ p=10) ∨
  (t=3 ∧ c=0 ∧ y=12 ∧ f=1 ∧ p=11) ∨
  (t=3 ∧ c=1 ∧ y=13 ∧ f=0 ∧ p=12) ∨
  (t=3 ∧ c=1 ∧ y=13 ∧ f=1 ∧ p=13) ∨
  (t=4 ∧ c=0 ∧ y=14 ∧ f=0 ∧ p=14)

private theorem later_six_scalar_rows
    (t c y f p k : Nat) (ht1 : 1≤t) (ht5 : t≤5)
    (hc : c≤1) (hf : f≤1) (hk : k≤1)
    (hy : y=2*t+c+6) (hy11 : 11≤y) (hy14 : y≤14)
    (hp : p=2*y+f-14) (hp9 : 9≤p) (hp14 : p≤14)
    (hpr : (p+k)/10=1) : SixLaterRows t c y f p k := by
  have ht : t=2 ∨ t=3 ∨ t=4 := by omega
  rcases ht with rfl|rfl|rfl <;>
    rcases (show c=0 ∨ c=1 by omega) with rfl|rfl <;>
    rcases (show f=0 ∨ f=1 by omega) with rfl|rfl <;>
    simp only [SixLaterRows] <;> omega

abbrev SevenSmallLaterWords
    (t : Nat) (N E A D P : List Nat) : Prop :=
  ∃ c u R y Y f v S p Z k,
    c=exitCarry N.reverse 1 ∧ c≤1 ∧
    u=2*t+c ∧ 3≤u ∧ u≤8 ∧
    R=N152CarrySeparation.NeutralRunInverse.aligned N 0 1 ∧ bounded R ∧
    E=15::u::R ∧
    A=7::y::Y ∧ bounded Y ∧ y=u+6 ∧ 11≤y ∧ y≤14 ∧
    phase24AfterSecond R u=Y++[4] ∧
    f=exitCarry Y.reverse 0 ∧ f≤1 ∧
    S=N152CarrySeparation.NeutralRunInverse.aligned Y 1 0 ∧ bounded S ∧
    D=15::v::S ∧ v=2*y+f-20 ∧ 3≤v ∧ v≤8 ∧
    p=v+6 ∧ bounded Z ∧ P=5::p::Z ∧
    phase26AfterSecond S v=Z++[16] ∧
    k=exitCarry Z.reverse 1 ∧ k≤1 ∧ exitCarry (p::Z).reverse 1=1 ∧
    SixLaterRows t c y f p k

/-- Both complete maps and their genuine reverse outlets eliminate the
wrap cases. The actual phase27 following carry is retained in every row. -/
theorem phase23_seven_small_later_words
    (t : Nat) (N E A D P : List Nat)
    (ht1 : 1≤t) (ht5 : t≤5)
    (hN : bounded N) (hE : bounded E) (hA : bounded A)
    (hD : bounded D) (hP : bounded P)
    (hEform : E=N152CarrySeparation.NeutralRunInverse.aligned (7::t::N) 1 1)
    (hm24 : phase24Prefix E=A++[4])
    (hAhead : A.headD 0=7) (hAtail : exitCarry A.tail.reverse 0=1)
    (hDform : D=N152CarrySeparation.NeutralRunInverse.aligned A 0 0)
    (hm26 : phase26Prefix D=P++[16])
    (hPtail : exitCarry P.tail.reverse 1=1) :
    SevenSmallLaterWords t N E A D P := by
  let c := exitCarry N.reverse 1
  have hc : c≤1 := exit_bound N.reverse 1 (by decide)
    (fun x hx => hN x (List.mem_reverse.mp hx))
  have htr : exitCarry (t::N).reverse 1=0 := by
    have hq : (t+c)/10=0 := Nat.div_eq_of_lt (by omega)
    simpa only [List.reverse_cons,exit_append,exitCarry,c] using hq
  have htm : t%10=t := Nat.mod_eq_of_lt (by omega)
  have htd : t/10=0 := Nat.div_eq_of_lt (by omega)
  have htcm : (t+c)%10=t+c := Nat.mod_eq_of_lt (by omega)
  let u := 2*t+c
  let R := N152CarrySeparation.NeutralRunInverse.aligned N 0 1
  have hEword : E=15::u::R := by
    have hadd : t+(t+c)=u := by dsimp only [u]; omega
    rw [hEform,aligned_cons,aligned_cons]
    simp only [htr,htm,htd,htcm,hadd,c,R,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]
  have hu2 : 2≤u := by dsimp only [u]; omega
  have hu11 : u≤11 := by dsimp only [u]; omega
  have hR : bounded R := by
    intro x hx
    apply hE x
    rw [hEword]
    exact List.mem_cons_of_mem 15 (List.mem_cons_of_mem u hx)
  let q := exitCarry R.reverse 0
  have hq : q≤1 := exit_bound R.reverse 0 (by decide)
    (fun x hx => hR x (List.mem_reverse.mp hx))
  have hur : exitCarry (u::R).reverse 0=(u+q)/10 := by
    simp only [List.reverse_cons,exit_append,exitCarry,q]
  have hur1 : (u+q)/10≤1 := by omega
  have h15m : (15+(u+q)/10)%10=5+(u+q)/10 := by omega
  have hAreal : ∃ y Y, A=7::y::Y := by
    cases A with
    | nil =>
      change (0:Nat)=7 at hAhead
      omega
    | cons a A1 =>
      have ha : a=7 := by simpa only [List.headD_cons] using hAhead
      subst a
      cases A1 with
      | nil =>
        change (0:Nat)=1 at hAtail
        omega
      | cons y Y => exact ⟨y,Y,rfl⟩
  obtain ⟨y,Y,hAword⟩ := hAreal
  have hY : bounded Y := by
    intro x hx
    apply hA x
    rw [hAword]
    exact List.mem_cons_of_mem 7 (List.mem_cons_of_mem y hx)
  let f := exitCarry Y.reverse 0
  have hf : f≤1 := exit_bound Y.reverse 0 (by decide)
    (fun x hx => hY x (List.mem_reverse.mp hx))
  have hyr : exitCarry (y::Y).reverse 0=1 := by
    simpa only [hAword,List.tail_cons] using hAtail
  have hyq : (y+f)/10=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry,f] using hyr
  have hy9 : 9≤y := by omega
  have hhiE := ffba_sixteen_following_reverse_digits_cons 15 (u::R) 0
  have hy : y=(u+1)%10+5+(u+q)/10 := by
    have hh := congrArg (fun L : List Nat => L.tail.headD 0) hm24
    rw [hEword,hAword] at hh
    simp only [phase24Prefix,hhiE,hur,h15m] at hh
    simpa only [digits,List.cons_append,List.zipWith_cons_cons,
      List.tail_cons,List.headD_cons,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,Nat.add_assoc] using hh.symm
  have hu8 : u≤8 := by
    by_cases hu8 : u≤8
    · exact hu8
    · by_cases hu9 : u=9
      · rw [hu9] at hy
        simp only [Nat.reduceAdd,Nat.reduceMod] at hy
        omega
      · have hu10 : 10≤u := by omega
        have huq : (u+q)/10=1 := by omega
        have hum : (u+1)%10=u-9 := by omega
        rw [huq,hum] at hy
        omega
  have huq : (u+q)/10=0 := Nat.div_eq_of_lt (by omega)
  have hum : (u+1)%10=u+1 := Nat.mod_eq_of_lt (by omega)
  have hud : (u+1)/10=0 := Nat.div_eq_of_lt (by omega)
  have hydef : y=u+6 := by rw [hum,huq] at hy; omega
  have hu3 : 3≤u := by omega
  have hy14 : y≤14 := by omega
  have hur0 : exitCarry (u::R).reverse 0=0 := by
    simpa only [huq] using hur
  have hErev : exitCarry (15::u::R).reverse 0=1 := by
    have hx : (15+exitCarry (u::R).reverse 0)/10=1 := by rw [hur0]
    simpa only [List.reverse_cons,exit_append,exitCarry] using hx
  have huqm : (u+q)%10=u+q := Nat.mod_eq_of_lt (by omega)
  have hhiEfull : (digits (15::u::R).reverse 0).reverse=
      5::(u+q)::(digits R.reverse 0).reverse := by
    simp only [ffba_sixteen_following_reverse_digits_cons,hur0,
      q,huqm,Nat.reduceAdd,Nat.reduceMod]
  have hysum : (u+1)+5=y := by omega
  have hfactor24 : phase24Prefix E=7::y::phase24AfterSecond R u := by
    rw [hEword]
    simp only [phase24Prefix,hErev,hhiEfull,digits,exitCarry,hum,hud,hysum,
      List.cons_append,List.zipWith_cons_cons,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,phase24AfterSecond,q]
  have hres24 : phase24AfterSecond R u=Y++[4] := by
    have hh : 7::y::phase24AfterSecond R u=7::y::(Y++[4]) := by
      simpa only [hAword,List.cons_append] using hfactor24.symm.trans hm24
    exact (List.cons.inj (List.cons.inj hh).2).2
  let v := y%10+(y+f)%10
  have hv9 : v≤9 := by
    by_cases hy9e : y=9
    · have hf1 : f=1 := by rw [hy9e] at hyq; omega
      have hvv : v=9 := by dsimp only [v]; rw [hy9e,hf1]
      omega
    · have hy10 : 10≤y := by omega
      dsimp only [v]
      omega
  let S := N152CarrySeparation.NeutralRunInverse.aligned Y (y/10) 0
  have hDword : D=15::v::S := by
    rw [hDform,hAword]
    simp only [aligned_cons,hyr,f,v,S,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero]
  have hS : bounded S := by
    intro x hx
    apply hD x
    rw [hDword]
    exact List.mem_cons_of_mem 15 (List.mem_cons_of_mem v hx)
  let qS := exitCarry S.reverse 0
  have hqS : qS≤1 := exit_bound S.reverse 0 (by decide)
    (fun x hx => hS x (List.mem_reverse.mp hx))
  let rS := exitCarry (v::S).reverse 0
  have hrS : rS=(v+qS)/10 := by
    simp only [rS,qS,List.reverse_cons,exit_append,exitCarry]
  have hrS1 : rS≤1 := by omega
  have h15mS : (15+rS)%10=5+rS := by omega
  have hhiD : (digits (15::v::S).reverse 0).reverse=
      (5+rS)::((v+qS)%10)::(digits S.reverse 0).reverse := by
    simp only [ffba_sixteen_following_reverse_digits_cons,rS,qS,h15mS]
  let p := (v+1)%10+(5+rS)
  let T26 := List.zipWith (·+·)
    (digits S ((v+1)/10)++[8+exitCarry S ((v+1)/10)])
    (((v+qS)%10)::(digits S.reverse 0).reverse)
  have hp15 : p≤15 := by
    have hh := Nat.mod_lt (v+1) (by decide : 0<10)
    dsimp only [p]
    omega
  have hfactor26 : phase26Prefix D=5::p::T26 := by
    rw [hDword]
    simp only [phase26Prefix,hhiD,digits,exitCarry,List.cons_append,
      List.zipWith_cons_cons,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero,p,T26]
  obtain ⟨Z,hPword,hres26general⟩ := two_prefix_terminal_pullback
    5 p 16 T26 P (by decide) (by omega) (hfactor26.symm.trans hm26)
  have hZ : bounded Z := by
    intro x hx
    apply hP x
    rw [hPword]
    exact List.mem_cons_of_mem 5 (List.mem_cons_of_mem p hx)
  let k := exitCarry Z.reverse 1
  have hk : k≤1 := exit_bound Z.reverse 1 (by decide)
    (fun x hx => hZ x (List.mem_reverse.mp hx))
  have hpr : exitCarry (p::Z).reverse 1=1 := by
    simpa only [hPword,List.tail_cons] using hPtail
  have hpk : (p+k)/10=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry,k] using hpr
  have hp9 : 9≤p := by omega
  have hv8 : v≤8 := by
    by_cases hv9e : v=9
    · have hp6 : p≤6 := by
        dsimp only [p]
        rw [hv9e]
        simp only [Nat.reduceAdd,Nat.reduceMod]
        omega
      omega
    · omega
  have hvr0 : rS=0 := by rw [hrS]; exact Nat.div_eq_of_lt (by omega)
  have hvm : (v+1)%10=v+1 := Nat.mod_eq_of_lt (by omega)
  have hvd : (v+1)/10=0 := Nat.div_eq_of_lt (by omega)
  have hpdef : p=v+6 := by
    simp only [p,hvr0,hvm,Nat.add_assoc,Nat.reduceAdd]
  have hv3 : 3≤v := by omega
  have hy10 : 10≤y := by
    by_cases hy9e : y=9
    · have hf1 : f=1 := by rw [hy9e] at hyq; omega
      have hvv : v=9 := by dsimp only [v]; rw [hy9e,hf1]
      omega
    · omega
  have hvdef : v=2*y+f-20 := by dsimp only [v]; omega
  have hy11 : 11≤y := by omega
  have hyd : y/10=1 := by omega
  have hSform : S=N152CarrySeparation.NeutralRunInverse.aligned Y 1 0 := by
    simp only [S,hyd]
  have hvqm : (v+qS)%10=v+qS := Nat.mod_eq_of_lt (by omega)
  have hres26 : phase26AfterSecond S v=Z++[16] := by
    simpa only [T26,hvd,hvqm,phase26AfterSecond,qS] using hres26general
  have hp14 : p≤14 := by omega
  have hrows : SixLaterRows t c y f p k :=
    later_six_scalar_rows t c y f p k ht1 ht5 hc hf hk
      (by dsimp only [u] at hydef; exact hydef) hy11 hy14
      (by omega) hp9 hp14 hpk
  exact ⟨c,u,R,y,Y,f,v,S,p,Z,k,rfl,hc,rfl,hu3,hu8,rfl,hR,hEword,
    hAword,hY,hydef,hy11,hy14,hres24,rfl,hf,hSform,hS,hDword,
    hvdef,hv3,hv8,hpdef,hZ,hPword,hres26,rfl,hk,hpr,hrows⟩


def phase28AfterSecond (R : List Nat) (t : Nat) : List Nat :=
  List.zipWith (·+·)
    (digits R ((t+1)/10)++[4+exitCarry R ((t+1)/10)])
    (((t+exitCarry R.reverse 1)%10)::(digits R.reverse 1).reverse)

abbrev Phase27FiveWords (P W A : List Nat) : Prop :=
  ∃ p Z k t R v V q,
    P=5::p::Z ∧ bounded Z ∧
    k=exitCarry Z.reverse 1 ∧ k≤1 ∧
    t=p%10+(p+k)%10 ∧ t≤9 ∧
    R=N152CarrySeparation.NeutralRunInverse.aligned Z (p/10) 1 ∧ bounded R ∧
    W=12::t::R ∧ A=10::v::V ∧ bounded V ∧
    q=exitCarry R.reverse 1 ∧ q≤1 ∧
    v=(t+1)%10+2+(t+q)/10 ∧ v≤9 ∧ v≠4 ∧ v≠9 ∧
    phase28AfterSecond R t=V++[10] ∧
    p≠13 ∧ (p=10 → k=0) ∧ (p=14 → k=1)

/-- The full terminal10 map keeps the real phase29 second cell.
Its actual reverse inlet1/outlet0 removes p13 and fixes the p10/p14 ports. -/
theorem phase27_five_second_ports
    (P W A : List Nat) (hP : bounded P) (hW : bounded W) (hA : bounded A)
    (hhead : P.headD 0=5) (hp9 : 9≤P.tail.headD 0)
    (hp14 : P.tail.headD 0≤14) (hPtail : exitCarry P.tail.reverse 1=1)
    (hWform : W=N152CarrySeparation.NeutralRunInverse.aligned P 1 1)
    (hmap : phase28Prefix W=A++[10])
    (hAhead : A.headD 0=10) (hAtail : exitCarry A.tail.reverse 1=0)
    (hA4 : A.tail.headD 0≠4) (hA9 : A.tail.headD 0≠9) :
    Phase27FiveWords P W A := by
  have hPreal : ∃ p Z, P=5::p::Z := by
    cases P with
    | nil =>
      change (0:Nat)=5 at hhead
      omega
    | cons a T =>
      have ha : a=5 := by simpa only [List.headD_cons] using hhead
      subst a
      cases T with
      | nil =>
        change 9≤(0:Nat) at hp9
        omega
      | cons p Z => exact ⟨p,Z,rfl⟩
  obtain ⟨p,Z,hPword⟩ := hPreal
  have hp9' : 9≤p := by simpa only [hPword,List.tail_cons,List.headD_cons] using hp9
  have hp14' : p≤14 := by simpa only [hPword,List.tail_cons,List.headD_cons] using hp14
  have hZ : bounded Z := by
    intro x hx
    apply hP x
    rw [hPword]
    exact List.mem_cons_of_mem 5 (List.mem_cons_of_mem p hx)
  let k := exitCarry Z.reverse 1
  have hk : k≤1 := exit_bound Z.reverse 1 (by decide)
    (fun x hx => hZ x (List.mem_reverse.mp hx))
  have hpr : exitCarry (p::Z).reverse 1=1 := by
    simpa only [hPword,List.tail_cons] using hPtail
  have hpk : (p+k)/10=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry,k] using hpr
  let t := p%10+(p+k)%10
  have ht9 : t≤9 := by
    by_cases hp : p=9
    · have hk1 : k=1 := by omega
      have ht : t=9 := by dsimp only [t]; rw [hp,hk1]
      omega
    · have hp10 : 10≤p := by omega
      dsimp only [t]
      omega
  let R := N152CarrySeparation.NeutralRunInverse.aligned Z (p/10) 1
  have hWword : W=12::t::R := by
    rw [hWform,hPword]
    simp only [aligned_cons,hpr,t,k,R,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero]
  have hR : bounded R := by
    intro x hx
    apply hW x
    rw [hWword]
    exact List.mem_cons_of_mem 12 (List.mem_cons_of_mem t hx)
  let q := exitCarry R.reverse 1
  have hq : q≤1 := exit_bound R.reverse 1 (by decide)
    (fun x hx => hR x (List.mem_reverse.mp hx))
  have htr : exitCarry (t::R).reverse 1=(t+q)/10 := by
    simp only [List.reverse_cons,exit_append,exitCarry,q]
  have htr1 : (t+q)/10≤1 := by omega
  have h12m : (12+(t+q)/10)%10=2+(t+q)/10 := by omega
  have hWrev : exitCarry (12::t::R).reverse 1=1 := by
    have hx : (12+exitCarry (t::R).reverse 1)/10=1 := by
      rw [htr]
      omega
    simpa only [List.reverse_cons,exit_append,exitCarry] using hx
  have hhiW : (digits (12::t::R).reverse 1).reverse=
      (2+(t+q)/10)::((t+q)%10)::(digits R.reverse 1).reverse := by
    simp only [ffba_sixteen_following_reverse_digits_cons,htr,h12m,q]

  have hAreal : ∃ v V, A=10::v::V := by
    cases A with
    | nil =>
      change (0:Nat)=10 at hAhead
      omega
    | cons a T =>
      have ha : a=10 := by simpa only [List.headD_cons] using hAhead
      subst a
      cases T with
      | nil =>
        change (1:Nat)=0 at hAtail
        omega
      | cons v V => exact ⟨v,V,rfl⟩
  obtain ⟨v,V,hAword⟩ := hAreal
  have hV : bounded V := by
    intro x hx
    apply hA x
    rw [hAword]
    exact List.mem_cons_of_mem 10 (List.mem_cons_of_mem v hx)
  have hvq : (v+exitCarry V.reverse 1)/10=0 := by
    simpa only [hAword,List.tail_cons,List.reverse_cons,exit_append,exitCarry]
      using hAtail
  have hv9 : v≤9 := by omega
  have hv4 : v≠4 := by simpa only [hAword,List.tail_cons,List.headD_cons] using hA4
  have hvne9 : v≠9 := by simpa only [hAword,List.tail_cons,List.headD_cons] using hA9
  have hv : v=(t+1)%10+2+(t+q)/10 := by
    have hh := congrArg (fun L : List Nat => L.tail.headD 0) hmap
    rw [hWword,hAword] at hh
    simp only [phase28Prefix,hhiW] at hh
    simpa only [digits,List.cons_append,List.zipWith_cons_cons,
      List.tail_cons,List.headD_cons,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,Nat.add_assoc] using hh.symm
  have hfactor28 : phase28Prefix W=10::v::phase28AfterSecond R t := by
    have hv' : (t+1)%10+(2+(t+q)/10)=v := by omega
    rw [hWword]
    simp only [phase28Prefix,hWrev,hhiW,digits,exitCarry,hv',
      List.cons_append,List.zipWith_cons_cons,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,phase28AfterSecond,q]
  have hres28 : phase28AfterSecond R t=V++[10] := by
    have hh : 10::v::phase28AfterSecond R t=10::v::(V++[10]) := by
      simpa only [hAword,List.cons_append] using hfactor28.symm.trans hmap
    exact (List.cons.inj (List.cons.inj hh).2).2
  have hp13 : p≠13 := by
    intro hp
    have hkb : k=0 ∨ k=1 := by omega
    rcases hkb with hk0|hk1
    · have ht : t=6 := by dsimp only [t]; rw [hp,hk0]
      rw [ht] at hv
      simp only [Nat.reduceAdd,Nat.reduceMod] at hv
      have hq0 : (6+q)/10=0 := Nat.div_eq_of_lt (by omega)
      rw [hq0] at hv
      exact hvne9 (by omega)
    · have ht : t=7 := by dsimp only [t]; rw [hp,hk1]
      rw [ht] at hv
      simp only [Nat.reduceAdd,Nat.reduceMod] at hv
      omega
  have hp10 : p=10 → k=0 := by
    intro hp
    by_cases hk0 : k=0
    · exact hk0
    · have hk1 : k=1 := by omega
      have ht : t=1 := by dsimp only [t]; rw [hp,hk1]
      rw [ht] at hv
      simp only [Nat.reduceAdd,Nat.reduceMod] at hv
      have hq0 : (1+q)/10=0 := Nat.div_eq_of_lt (by omega)
      rw [hq0] at hv
      exact False.elim (hv4 (by omega))
  have hp14 : p=14 → k=1 := by
    intro hp
    by_cases hk1 : k=1
    · exact hk1
    · have hk0 : k=0 := by omega
      have ht : t=8 := by dsimp only [t]; rw [hp,hk0]
      rw [ht] at hv
      simp only [Nat.reduceAdd,Nat.reduceMod] at hv
      omega
  exact ⟨p,Z,k,t,R,v,V,q,hPword,hZ,rfl,hk,rfl,ht9,rfl,hR,hWword,
    hAword,hV,rfl,hq,hv,hv9,hv4,hvne9,hres28,hp13,hp10,hp14⟩

abbrev FiveLaterRows (t c y f p k : Nat) : Prop :=
  (t=2 ∧ c=1 ∧ y=11 ∧ f=1 ∧ p=9 ∧ k=1) ∨
  (t=3 ∧ c=0 ∧ y=12 ∧ f=0 ∧ p=10 ∧ k=0) ∨
  (t=3 ∧ c=0 ∧ y=12 ∧ f=1 ∧ p=11) ∨
  (t=3 ∧ c=1 ∧ y=13 ∧ f=0 ∧ p=12) ∨
  (t=4 ∧ c=0 ∧ y=14 ∧ f=0 ∧ p=14 ∧ k=1)

private theorem retain_five_later_rows
    (t c y f p k : Nat) (hrows : SixLaterRows t c y f p k)
    (h13 : p≠13) (h10 : p=10 → k=0) (h14 : p=14 → k=1) :
    FiveLaterRows t c y f p k := by
  rcases hrows with h1|h2|h3|h4|h5|h6
  · exact Or.inl h1
  · exact Or.inr (Or.inl
      ⟨h2.1,h2.2.1,h2.2.2.1,h2.2.2.2.1,h2.2.2.2.2,h10 h2.2.2.2.2⟩)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  · exact False.elim (h13 h5.2.2.2.2)
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      ⟨h6.1,h6.2.1,h6.2.2.1,h6.2.2.2.1,h6.2.2.2.2,h14 h6.2.2.2.2⟩)))

private theorem early_later_correlation
    (g e w s d t c y f p k : Nat)
    (hlarge : LargeThirdRows (13+g) e w s d t)
    (hlater : FiveLaterRows t c y f p k) :
    (g=0 → t=2 ∨ t=3) ∧ (g=1 → t=4) := by
  have ht : t=2 ∨ t=3 ∨ t=4 := by
    rcases hlater with h1|h2|h3|h4|h5 <;> omega
  constructor
  · intro hg
    rcases hlarge with h1|h2|h3|h4|h5 <;> omega
  · intro hg
    rcases hlarge with h1|h2|h3|h4|h5 <;> omega

abbrev TwelveOneHeadSevenWords (Q : Nat → List Nat) (B : List Nat) : Prop :=
  ∃ J g K G H Y t N,
    B=12::10::3::J ∧ bounded J ∧ exitCarry J.reverse 1=0 ∧
    K=N152CarrySeparation.NeutralRunInverse.aligned J 0 1 ∧ bounded K ∧
    Q 16=(6::1::7::K)++[14] ∧
    G=phase16AfterThird K 7 ∧ bounded G ∧ Q 17=9::7::8::G ∧
    g=exitCarry G.reverse 1 ∧ g≤1 ∧
    H=N152CarrySeparation.NeutralRunInverse.aligned G 0 1 ∧ bounded H ∧
    Q 18=9::15::(16+g)::H ∧ Q 19=13::5::(13+g)::Y ∧ bounded Y ∧
    phase18AfterThird H (16+g)=Y++[4] ∧
    Phase19HeadSevenWords (13+g) Y (Q 20) (Q 21) (Q 22) (Q 23) ∧
    Q 23=7::t::N ∧ bounded N ∧
    SevenSmallLaterWords t N (Q 24) (Q 25) (Q 26) (Q 27) ∧
    Phase27FiveWords (Q 27) (Q 28) (Q 29) ∧
    FiveLaterRows t (exitCarry N.reverse 1)
      ((Q 25).tail.headD 0) (exitCarry (Q 25).tail.tail.reverse 0)
      ((Q 27).tail.headD 0) (exitCarry (Q 27).tail.tail.reverse 1) ∧
    (g=0 → t=2 ∨ t=3) ∧ (g=1 → t=4) ∧
    PhaseTwentyThreeTwentySevenTrace Q (Q 23) ∧
    PhaseTwentySevenThirtyOneTrace Q (Q 27) ∧
    (Q 29).headD 0=10 ∧ Head31Set ((Q 31).headD 0)

private theorem same_head_seven_complete_words
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 V B : List Nat) (hrow12 : Q 12=P0++[2])
    (htrace : PhaseTenTwelveOneTwoFourTrace Q V B)
    (hprior : TwelveOneHeadSixWords Q B)
    (h19one : exitCarry (Q 19).tail.tail.reverse 0=1)
    (h21one : exitCarry (Q 21).tail.tail.reverse 1=1)
    (h7 : (Q 23).headD 0=7) : TwelveOneHeadSevenWords Q B := by
  obtain ⟨b,J,c,g,K,G,H,Y,hBword,hb,hJ,hcdef,hc,hKdef,hK,hQ16,
    hGdef,hG,hQ17,hgdef,hg,heg,hHdef,hH,hQ18,hQ19,hY,hres18,
    hsmall,hseven⟩ := hprior
  obtain ⟨hb3,hc0⟩ := hseven h7
  subst b
  subst c
  have hJzero : exitCarry J.reverse 1=0 := hcdef.symm
  have hQ16word : Q 16=(6::1::7::K)++[14] := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,Nat.add_zero] using hQ16
  have hGword : G=phase16AfterThird K 7 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,Nat.add_zero] using hGdef
  have hQ17word : Q 17=9::7::8::G := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,Nat.add_zero] using hQ17
  have hQ18word : Q 18=9::15::(16+g)::H := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,Nat.add_zero] using hQ18
  have hQ19word : Q 19=13::5::(13+g)::Y := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,Nat.add_zero] using hQ19
  have hres18word : phase18AfterThird H (16+g)=Y++[4] := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,Nat.add_zero] using hres18
  have ht15 := htrace.2.2.2.1
  have ht18 := ht15.2.2.1.1
  have ht20 := ht15.2.2.1.2.1
  obtain ⟨_,_,_,_,_,h20,_,_,_⟩ := ht18
  obtain ⟨hW20,_,hS21,hm20,h22form,_,_,h22,hm22,_,_⟩ := ht20
  have h20bound : bounded (Q 20) := by simpa only [h20] using hW20
  have hmap20 : phase20Prefix (Q 20)=Q 21++[16] := by
    simpa only [h20] using hm20
  have h20form : Q 20=N152CarrySeparation.NeutralRunInverse.aligned
      (13::5::(13+g)::Y) 1 0 := by
    simpa only [hQ19word] using h20
  have h19actual : exitCarry ((13+g)::Y).reverse 0=1 := by
    simpa only [hQ19word,List.tail_cons] using h19one
  obtain ⟨B0,_,_,_,_,_,_,_,_,h23,h27,_,_,_,_,_,hs31,h29ten,_,h25tail,htwo⟩ :=
    returning_phase12_two_phase29_ten_trace Q h P0 hrow12
  have hheads : (Q 25).headD 0=7 ∧ (Q 27).headD 0=5 ∧
      exitCarry (Q 27).tail.reverse 1=1 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at htwo
    rcases htwo with ⟨h6,_,_,_,_,_⟩|⟨_,_,h25,_,h27head,h27port⟩
    · omega
    · exact ⟨h25,h27head,h27port⟩
  have h23copy := h23
  rcases h23copy with
    ⟨hC23,_,_,_,_,h24form,h24,hm24,h25,_,_,h26form,h26,_,hm26,_,_,_,_⟩
  have h27copy := h27
  rcases h27copy with
    ⟨hP27,_,_,_,h28form,h28,hm28,h29,h30form,_,_,h30,hm30,_,hcases29⟩
  have h29tail : exitCarry (Q 29).tail.reverse 1=0 := by
    rcases hcases29 with ⟨h9,_,_⟩|⟨_,hzero⟩|⟨h14,_,_⟩
    · omega
    · exact hzero
    · omega
  have h31head : Head31Set ((Q 31).headD 0) :=
    nine_nine_late_head31_support _ _ _ hs31
  have h29ne := phase29_ten_second_not_four_nine (Q 29) (Q 30) (Q 31)
    h29 h30 h29ten h29tail h30form hm30 h31head
  have ha : 13+g=13 ∨ 13+g=14 := by omega
  have hwords19 := phase19_thirteen_fourteen_head_seven_words
    (13+g) Y (Q 20) (Q 21) (Q 22) (Q 23)
    ha hY h20bound hS21 h22 hC23 h19actual h20form hmap20
    h21one h22form hm22
  have hwords19copy := hwords19
  rcases hwords19copy with
    ⟨e,w,K20,s,Z21,d,v,M22,N23,hedef,he,hwdef,hwlo,hw8,
      hK20def,hK20,hQ20word,hsdef,hs9,hs11,hZ21,hQ21word,hres20,
      hddef,hd,hsone,hvdef,hv4,hM22def,hM22,hQ22word,hNdef,hN23,
      hQ23word,hrows19⟩
  have h24actual : Q 24=N152CarrySeparation.NeutralRunInverse.aligned
      (7::(v+1)::N23) 1 1 := by simpa only [hQ23word] using h24form
  have hwords23 := phase23_seven_small_later_words
    (v+1) N23 (Q 24) (Q 25) (Q 26) (Q 27) (by omega) (by omega)
    hN23 h24 h25 h26 hP27 h24actual hm24 hheads.1 h25tail
    h26form hm26 hheads.2.2
  have hwords23copy := hwords23
  rcases hwords23copy with
    ⟨c23,u24,R24,y25,Y25,f25,v26,S26,p27,Z27,k27,hc23def,hc23,
      hu24def,hu24lo,hu24hi,hR24def,hR24,hQ24word,hQ25word,hY25,
      hy25def,hy25lo,hy25hi,hres24,hf25def,hf25,hS26def,hS26,
      hQ26word,hv26def,hv26lo,hv26hi,hp27def,hZ27,hQ27word,hres26,
      hk27def,hk27,hp27one,hrows23⟩

  have hp27lo : 9≤(Q 27).tail.headD 0 := by
    simp only [hQ27word,List.tail_cons,List.headD_cons]
    omega
  have hp27hi : (Q 27).tail.headD 0≤14 := by
    simp only [hQ27word,List.tail_cons,List.headD_cons]
    omega
  have hwords28 := phase27_five_second_ports (Q 27) (Q 28) (Q 29)
    hP27 h28 h29 hheads.2.1 hp27lo hp27hi hheads.2.2 h28form hm28
    h29ten h29tail h29ne.1 h29ne.2
  have hwords28copy := hwords28
  rcases hwords28copy with
    ⟨p',Z',k',t28,R28,v29,V29,q28,hPword',hZ',hkdef',hk',
      ht28def,ht28,hR28def,hR28,hQ28word,hQ29word,hV29,
      hq28def,hq28,hv29def,hv29hi,hv29ne4,hv29ne9,hres28,
      hpnot13,hp10,hp14⟩
  have hPidentity : 5::p'::Z'=5::p27::Z27 := hPword'.symm.trans hQ27word
  have hpidentity : p'=p27 := (List.cons.inj (List.cons.inj hPidentity).2).1
  have hZidentity : Z'=Z27 := (List.cons.inj (List.cons.inj hPidentity).2).2
  have hkidentity : k'=k27 := by
    rw [hkdef',hZidentity,← hk27def]
  have hfive : FiveLaterRows (v+1) c23 y25 f25 p27 k27 :=
    retain_five_later_rows (v+1) c23 y25 f25 p27 k27 hrows23
      (by simpa only [hpidentity] using hpnot13)
      (by simpa only [hpidentity,hkidentity] using hp10)
      (by simpa only [hpidentity,hkidentity] using hp14)
  have hfiveactual :
      FiveLaterRows (v+1) (exitCarry N23.reverse 1)
        ((Q 25).tail.headD 0) (exitCarry (Q 25).tail.tail.reverse 0)
        ((Q 27).tail.headD 0) (exitCarry (Q 27).tail.tail.reverse 1) := by
    simpa only [hQ25word,hQ27word,List.tail_cons,List.headD_cons,
      ← hc23def,← hf25def,← hk27def] using hfive
  have hlink := early_later_correlation g e w s d (v+1)
    c23 y25 f25 p27 k27 hrows19 hfive
  exact ⟨J,g,K,G,H,Y,v+1,N23,hBword,hJ,hJzero,hKdef,hK,hQ16word,
    hGword,hG,hQ17word,hgdef,hg,hHdef,hH,hQ18word,hQ19word,hY,
    hres18word,hwords19,hQ23word,hN23,hwords23,hwords28,hfiveactual,
    hlink.1,hlink.2,h23,h27,h29ten,h31head⟩

end ThirteenTwelveSixteenTwelveOneHeadSeven
theorem returning_phase10_twelve_one_sixteen_twelve_one_head_seven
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
            ThirteenTwelveSixteenTwelveOneHeadSix.TwelveOneHeadSixWords Q B) ∧
          (F.headD 0=16 → D.tail.headD 0=12 →
            exitCarry D.tail.tail.reverse 1=1 → (Q 23).headD 0=7 →
            ThirteenTwelveSixteenTwelveOneHeadSeven.TwelveOneHeadSevenWords Q B) := by
  obtain ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,hU,hUne,h7word,hUr,hUf,h8fromU,h8f,hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour,hset,hFset,hlinked,hlate,hcorrelation,hBsecond,hsixteen,hnotnine,hfollowing,htwelve0,htwelve1,hlater1,hthird23,hhead6⟩ :=
    returning_phase10_twelve_one_sixteen_twelve_one_head_six Q h R z hz hrow10 V B htrace
  have hhead7 : (F.headD 0=16 → D.tail.headD 0=12 →
            exitCarry D.tail.tail.reverse 1=1 → (Q 23).headD 0=7 →
            ThirteenTwelveSixteenTwelveOneHeadSeven.TwelveOneHeadSevenWords Q B) := by
    intro hF16 hd12 hone h7
    obtain ⟨_,_,_,_,h19one,_,_,_,hstates23⟩ := hlater1 hF16 hd12 hone
    have h21one : exitCarry (Q 21).tail.tail.reverse 1=1 := by
      rcases hstates23 with ⟨_,_,h6⟩|⟨h1,_,_⟩
      · omega
      · exact h1
    exact ThirteenTwelveSixteenTwelveOneHeadSeven.same_head_seven_complete_words
      Q h (0::4::N152CarrySeparation.NeutralRunInverse.aligned T 1 1)
      V B h12 hold (hhead6 hF16 hd12 hone) h19one h21one h7
  exact ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,hU,hUne,h7word,hUr,hUf,h8fromU,h8f,hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour,hset,hFset,hlinked,hlate,hcorrelation,hBsecond,hsixteen,hnotnine,hfollowing,htwelve0,htwelve1,hlater1,hthird23,hhead6,hhead7⟩

#print axioms ThirteenTwelveSixteenTwelveOneHeadSeven.phase19_thirteen_fourteen_head_seven_words
#print axioms ThirteenTwelveSixteenTwelveOneHeadSeven.phase23_seven_small_later_words
#print axioms ThirteenTwelveSixteenTwelveOneHeadSeven.phase27_five_second_ports
#print axioms returning_phase10_twelve_one_sixteen_twelve_one_head_seven
end UniformCapLeftTailDynamics
