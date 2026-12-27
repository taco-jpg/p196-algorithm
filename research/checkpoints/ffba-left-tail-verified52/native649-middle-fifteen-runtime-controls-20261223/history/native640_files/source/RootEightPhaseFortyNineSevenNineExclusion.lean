import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSevenNineSixty
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeTwoZeroCarryHeads
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSevenSmallThirdRaw

/-! The complete generic phase49 second9 words are incompatible with
the actual phase54--60 ports. The old zero-carry classifier is reused.
All following words are the original suffixes, and both terminal16/10
equations are retained until their literal cons cancellation. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeTwoSameJ PhaseFortyThreeTwoFiftyFive
open PhaseFortyThreeTwoSixty PhaseFortyThreeTwoZeroCarryHeads
open PhaseFortyThreeSevenSevenNineSixty
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyNineSevenNineExclusion

def nineZeroFiftyTail (B : List Nat) : List Nat :=
  List.zipWith (·+·) (digits B 1++[8+exitCarry B 1])
    (9::(digits B.reverse 0).reverse)

def seventeenFiftyTwoTail (D : List Nat) : List Nat :=
  List.zipWith (·+·) (digits D 1++[4+exitCarry D 1])
    ((7+exitCarry D.reverse 1)::(digits D.reverse 1).reverse)

private theorem bounded_reverse_port (D : List Nat) (i : Nat)
    (hD : bounded D) (hi : i≤1) : exitCarry D.reverse i≤1 := by
  exact exit_bound D.reverse i hi (fun x hx => hD x (List.mem_reverse.mp hx))

private theorem fixed_seventeen_carry (r : Nat) (hr : r≤1) :
    (17+r)/10=1 ∧ (17+r)%10=7+r := by
  constructor <;> omega

private theorem zero_reverse_nine_lower (c r d : Nat)
    (hzero : (c+r)/10=0) (hhead : d+9=c) :
    c=9 ∧ r=0 := by
  constructor <;> omega

private theorem reverse_low_head (b r : Nat) (hb : b≤7) (hr : r≤1) :
    (b+r)/10=0 := by omega

private theorem phase50_nine_zero_factor (B : List Nat)
    (hBr : exitCarry B.reverse 0=0) :
    twoFiftyResidual (9::B)=8::nineZeroFiftyTail B := by
  have hwhole : exitCarry (9::B).reverse 0=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hBr,
      Nat.reduceAdd,Nat.reduceDiv]
  have hhi : (digits (9::B).reverse 0).reverse=
      9::(digits B.reverse 0).reverse := by
    simpa only [hBr,Nat.reduceAdd,Nat.reduceMod] using
      (ffba_phase53_seven_raw_reverse_digits_cons 9 B 0)
  unfold twoFiftyResidual nineZeroFiftyTail
  rw [hwhole,hhi]
  simp only [digits,exitCarry,List.cons_append,List.zipWith_cons_cons,
    Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,Nat.zero_add]

private theorem phase52_seventeen_factor (D : List Nat) (hD : bounded D) :
    twoFiftyTwoResidual (17::D) 0=9::seventeenFiftyTwoTail D := by
  have hr := bounded_reverse_port D 1 hD (by decide)
  have hfixed := fixed_seventeen_carry (exitCarry D.reverse 1) hr
  have hwhole : exitCarry (17::D).reverse 1=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hfixed.1
  have hhi : (digits (17::D).reverse 1).reverse=
      (7+exitCarry D.reverse 1)::(digits D.reverse 1).reverse := by
    simpa only [hfixed.2] using
      (ffba_phase53_seven_raw_reverse_digits_cons 17 D 1)
  unfold twoFiftyTwoResidual seventeenFiftyTwoTail
  rw [hwhole,hhi]
  simp only [digits,exitCarry,List.cons_append,List.zipWith_cons_cons,
    Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,Nat.zero_add]

private theorem fixed_eighteen_carry (r : Nat) (hr : r≤1) :
    (18+r)/10=1 := by omega

/-- The complete terminal16 map has true inlet1 and reflected pad9.
The same following reverse1 outlet0 forces C.head9. The complete
terminal10 map then forces the actual following target head17. -/
theorem phase50_eight_zero_phase52_nine_high
    (B C Y F : List Nat)
    (hB : bounded B) (hC : bounded C) (hY : bounded Y) (hF : bounded F)
    (hBr : exitCarry B.reverse 0=0) (hCr : exitCarry C.reverse 1=0)
    (hYword : Y=N152CarrySeparation.NeutralRunInverse.aligned (8::C) 1 1)
    (hmap50 : twoFiftyResidual (9::B)=(8::C)++[16])
    (hmap52 : twoFiftyTwoResidual Y 0=(9::F)++[10]) :
    exitCarry (9::F).reverse 1=1 := by
  have hCne : C≠[] := by
    intro he
    have hh : (1:Nat)=0 := by simpa only [he,exitCarry] using hCr
    omega
  have hcut50 : nineZeroFiftyTail B=C++[16] := by
    have hh : 8::nineZeroFiftyTail B=8::(C++[16]) := by
      simpa only [List.cons_append] using
        (phase50_nine_zero_factor B hBr).symm.trans hmap50
    exact (List.cons.inj hh).2
  have hlen : B.length=C.length := by
    have hh : B.length+1=C.length+1 := by
      simpa [nineZeroFiftyTail,digits_length] using congrArg List.length hcut50
    exact Nat.add_right_cancel hh
  have hBne : B≠[] := by
    intro he
    apply hCne
    apply List.length_eq_zero.mp
    simpa only [he,List.length_nil] using hlen.symm
  obtain ⟨b,B0,hBword⟩ := List.exists_cons_of_ne_nil hBne
  obtain ⟨c,K,hCword⟩ := List.exists_cons_of_ne_nil hCne
  have hK : bounded K := by
    intro x hx
    apply hC x
    rw [hCword]
    exact List.mem_cons_of_mem c hx
  have hquot : (c+exitCarry K.reverse 1)/10=0 := by
    simpa only [hCword,List.reverse_cons,exit_append,exitCarry] using hCr
  have hhead : (b+1)%10+9=c := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hcut50
    simpa only [hBword,hCword,nineZeroFiftyTail,digits,
      List.cons_append,List.zipWith_cons_cons,List.headD_cons] using hh
  have hc := zero_reverse_nine_lower c (exitCarry K.reverse 1) ((b+1)%10)
    hquot hhead
  have hC9 : C=9::K := by simpa only [hc.1] using hCword
  let D := N152CarrySeparation.NeutralRunInverse.aligned C 0 1
  let E := N152CarrySeparation.NeutralRunInverse.aligned K 0 1
  have hYshape : Y=17::D := by
    have hh := hYword.trans (aligned_cons 8 C 1 1)
    simpa only [D,hCr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hh
  have hD : bounded D := by
    intro x hx
    apply hY x
    rw [hYshape]
    exact List.mem_cons_of_mem 17 hx
  have hDshape : D=18::E := by
    have hh : D=N152CarrySeparation.NeutralRunInverse.aligned (9::K) 0 1 := by
      simp only [D,hC9]
    have hcons := hh.trans (aligned_cons 9 K 0 1)
    simpa only [E,hc.2,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hcons
  have hE : bounded E := by
    intro x hx
    apply hD x
    rw [hDshape]
    exact List.mem_cons_of_mem 18 hx
  have hEr := bounded_reverse_port E 1 hE (by decide)
  have hDr : exitCarry D.reverse 1=1 := by
    rw [hDshape,List.reverse_cons,exit_append]
    change (18+exitCarry E.reverse 1)/10=1
    exact fixed_eighteen_carry (exitCarry E.reverse 1) hEr
  have hcut52 : seventeenFiftyTwoTail D=F++[10] := by
    have hh : 9::seventeenFiftyTwoTail D=9::(F++[10]) := by
      simpa only [List.cons_append] using
        (phase52_seventeen_factor D hD).symm.trans
          (by simpa only [hYshape] using hmap52)
    exact (List.cons.inj hh).2
  have hhead52 : (F++[10]).headD 0=17 := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hcut52
    unfold seventeenFiftyTwoTail at hh
    rw [hDr] at hh
    simpa only [hDshape,digits,List.cons_append,List.zipWith_cons_cons,
      List.headD_cons,Nat.reduceAdd,Nat.reduceMod] using hh.symm
  cases F with
  | nil =>
    have hbad : (10:Nat)=17 := by
      simpa only [List.nil_append,List.headD_cons] using hhead52
    omega
  | cons f H =>
    have hf : f=17 := by
      simpa only [List.cons_append,List.headD_cons] using hhead52
    have hH : bounded H := by
      intro x hx
      exact hF x (List.mem_cons_of_mem f hx)
    have hHr := bounded_reverse_port H 1 hH (by decide)
    have hFr : exitCarry (f::H).reverse 1=1 := by
      rw [List.reverse_cons,exit_append]
      change (f+exitCarry H.reverse 1)/10=1
      rw [hf]
      exact (fixed_seventeen_carry (exitCarry H.reverse 1) hHr).1
    rw [List.reverse_cons,exit_append]
    change (9+exitCarry (f::H).reverse 1)/10=1
    simpa only [hFr,Nat.reduceAdd,Nat.reduceDiv]

private theorem phase54_nine_ten_scalar
    (s e v f q b : Nat) (he : e≤1) (hf : f≤1)
    (hs : s=9 ∨ s=10) (hhigh : (s+e)/10=1)
    (hv : v=s%10+(s+e)%10) (hq : q=(v+f)/10)
    (hb : b=(v+1)%10+(15+q)%10) : 5≤b ∧ b≤7 := by
  rcases hs with hs9 | hs10
  · have he1 : e=1 := by omega
    have hv9 : v=9 := by
      simpa only [hs9,he1,Nat.reduceAdd,Nat.reduceMod] using hv
    have hq1 : q≤1 := by omega
    have hmod : (15+q)%10=5+q := by omega
    have hb' : b=5+q := by
      simpa only [hv9,Nat.reduceAdd,Nat.reduceMod,hmod,Nat.zero_add] using hb
    constructor <;> omega
  · have hvE : v=e := by
      have hm : (10+e)%10=e := by omega
      simpa only [hs10,Nat.reduceMod,hm,Nat.zero_add] using hv
    have hq0 : q=0 := by omega
    have hvmod : (v+1)%10=v+1 := Nat.mod_eq_of_lt (by omega)
    have hb' : b=v+1+5 := by
      simpa only [hq0,hvmod,Nat.reduceAdd,Nat.reduceMod] using hb
    constructor <;> omega

/-- For the actual head9/10 suffix with high reverse1, the complete
phase54 terminal4 residual has a head between5 and7. Its true reverse0
outlet is zero; empty targets are excluded by the same terminal4 head. -/
theorem phase54_nine_ten_reverse_zero
    (s : Nat) (E V A B : List Nat)
    (hE : bounded E) (hA : bounded A) (hB : bounded B)
    (hs : s=9 ∨ s=10) (hhigh : exitCarry (s::E).reverse 1=1)
    (hVword : V=N152CarrySeparation.NeutralRunInverse.aligned (s::E) 0 1)
    (hAword : A=V++[2])
    (hmap : phase54HeadResidual A 15=B++[4]) :
    exitCarry B.reverse 0=0 := by
  let v := s%10+(s+exitCarry E.reverse 1)%10
  let D := N152CarrySeparation.NeutralRunInverse.aligned E (s/10) 1
  have hVshape : V=v::D := by
    simpa only [v,D,Nat.add_zero] using hVword.trans (aligned_cons s E 0 1)
  have hAshape : A=v::(D++[2]) := by
    simpa only [hVshape,List.cons_append] using hAword
  have hD2 : bounded (D++[2]) := by
    intro x hx
    apply hA x
    rw [hAshape]
    exact List.mem_cons_of_mem v hx
  have he := bounded_reverse_port E 1 hE (by decide)
  have hf := bounded_reverse_port (D++[2]) 0 hD2 (by decide)
  have hhighQ : (s+exitCarry E.reverse 1)/10=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hhigh
  have hq : exitCarry A.reverse 0=(v+exitCarry (D++[2]).reverse 0)/10 := by
    simp only [hAshape,List.reverse_cons,exit_append,exitCarry]
  cases B with
  | nil =>
    have hh := congrArg (fun X : List Nat => X.headD 0) hmap
    have hhead : (4:Nat)=(v+1)%10+(15+exitCarry A.reverse 0)%10 := by
      simpa only [phase54HeadResidual,hAshape,digits,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons,List.nil_append] using hh.symm
    have hb := phase54_nine_ten_scalar s (exitCarry E.reverse 1) v
      (exitCarry (D++[2]).reverse 0) (exitCarry A.reverse 0) 4
      he hf hs hhighQ rfl hq hhead
    omega
  | cons b K =>
    have hh := congrArg (fun X : List Nat => X.headD 0) hmap
    have hhead : b=(v+1)%10+(15+exitCarry A.reverse 0)%10 := by
      simpa only [phase54HeadResidual,hAshape,digits,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons] using hh.symm
    have hb := phase54_nine_ten_scalar s (exitCarry E.reverse 1) v
      (exitCarry (D++[2]).reverse 0) (exitCarry A.reverse 0) b
      he hf hs hhighQ rfl hq hhead
    have hK : bounded K := by
      intro x hx
      exact hB x (List.mem_cons_of_mem b hx)
    have hKr := bounded_reverse_port K 0 hK (by decide)
    simpa only [List.reverse_cons,exit_append,exitCarry] using
      reverse_low_head b (exitCarry K.reverse 0) hb.2 hKr

private theorem sixty_nine_head_port
    (d r a q b c v e w : Nat)
    (hrows : FiftySixSixtyRows d r a q b c v e w)
    (hd : d=9) : r=0 := by
  rcases hrows with ⟨_,hr,_⟩ | ⟨hset,_⟩ | ⟨hset,_⟩
  · exact hr
  · rcases hset with h1 | h10 <;> omega
  · rcases hset with h3 | h12 <;> omega

private theorem two_sixty_high_target_port
    (p s t d a q b c e : Nat)
    (hrows : TwoSixtyRows p s t d a q b c e)
    (hs : s=1) : t=1 := by
  rcases hrows with h1 | h2 | h3
  · have hs0 := h1.2.1
    omega
  · have hs0 := h2.2.1
    omega
  · exact h3.2.2.1

/-- Reuse the accepted generic small-third obstruction on the literal
uniform phase54 source and its actual phase56 aligned image. -/
theorem phase53_seven_small_actual_impossible
    (Q : Nat → List Nat) (h54 : FiftyFourFiftyFiveTrace Q)
    (hRows : FiftySixSixtyHeadRows Q)
    (c : Nat) (D : List Nat) (hc : c≤1)
    (h53 : Q 53=9::7::c::D) : False := by
  obtain ⟨hEdges,h54bound,h55,h56,hmap54,h54f,h55f,h55r,h56word,
    T,U,h53T,hT,hTne,hTr,hTf,hUword,hU,hUne,hUlen,h54U,hUmap⟩ := h54
  have hTmatch : T=7::c::D := (List.cons.inj (h53T.symm.trans h53)).2
  have hD : bounded D := by
    intro x hx
    apply hT x
    rw [hTmatch]
    exact List.mem_cons_of_mem 7 (List.mem_cons_of_mem c hx)
  have hUactual :
      U=N152CarrySeparation.NeutralRunInverse.aligned (7::c::D) 0 1 := by
    simpa only [hTmatch] using hUword
  have hRawMap : PhaseFiftyThreeSevenSmallThirdRaw.phase54Prefix U=Q 55 := by
    change PhaseFortyThreeTwoFiftyFive.phase54Prefix U=Q 55
    exact hUmap
  have hHead : (Q 56).headD 0=9 → exitCarry (Q 56).tail.reverse 0=0 := by
    intro hd
    exact sixty_nine_head_port
      ((Q 56).headD 0) (exitCarry (Q 56).tail.reverse 0)
      ((Q 57).headD 0) (exitCarry (Q 57).tail.reverse 1)
      ((Q 58).headD 0) ((Q 59).headD 0)
      (exitCarry (Q 59).tail.reverse 1)
      ((Q 60).headD 0) (exitCarry (Q 60).tail.reverse 0) hRows hd
  exact PhaseFiftyThreeSevenSmallThirdRaw.phase53_seven_small_third_impossible
    c D U (Q 55) (Q 56) hc hD hU h55 hUactual hRawMap h56word hHead

/-- The generic complete head9 words contradict the actual universal
late ports. No physical K2 premise is used, and all three terminal
equations are consumed with their original suffix witnesses. -/
theorem nine_sixty_words_impossible
    (Q : Nat → List Nat) (hSame : TwoSameJWords Q)
    (hSixty : TwoSixtyWords Q) (h54 : FiftyFourFiftyFiveTrace Q)
    (hRows : FiftySixSixtyHeadRows Q) : False := by
  obtain ⟨p,R,X,J,Y,S,h49,h50,h51,h52,h53,
    hR,hRne,hX,hXne,hJ,hJne,hY,hYne,hS,hSne,
    hRf,hRr,hJf,hpdef,hp,hSr,hXmap,hYmap,
    hXlen,hJlen,hYlen,hSlen,hmap50,hdeep50,hmap52,hdeep52,
    hrows50,hrows52⟩ := hSame
  obtain ⟨p60,S60,V,A,B55,h53i,hp60def,hp60,hS60,hS60ne,hSf,hs60,
    hVword,hV,hVne,hVlen,hAword,hA,hAne,hAlen,h54i,h55i,
    hB55,hB55ne,hB55len,hAf,hB55f,ht55,hmap54,h56i,
    hp60zero,hrows60,hzero,hq60,hv60,hw60⟩ := hSixty
  have hJzero : exitCarry J.reverse 1=0 := by
    simpa only [h51,List.tail_cons] using hzero
  have hpzero : p=0 := hpdef.trans hJzero
  have h53zero : Q 53=9::7::S := by
    simpa only [hpzero,Nat.add_zero] using h53
  have h53izero : Q 53=9::7::S60 := by
    simpa only [hp60zero,Nat.add_zero] using h53i
  have hSsame : S60=S :=
    (List.cons.inj (List.cons.inj (h53izero.symm.trans h53zero)).2).2
  subst S60
  have h52zero : twoFiftyTwoResidual Y 0=S++[10] := by
    simpa only [hpzero] using hdeep52
  have hFirst := phase50_zero_carry_first_sources R X J Y S
    hR hX hJ hY hS hRne hXne hJne hYne hSne
    hRr hJzero hXmap hYmap hdeep50 h52zero
  obtain ⟨hXkeep,hYkeep,hRkeep,hJkeep,h50keep,h52keep,
    r,x,j,y,s,A0,B0,C0,D0,E0,hRcons,hXcons,hJcons,hYcons,hScons,
    hA0,hB0,hC0,hD0,hE0,hrho,hsigma,htau,hups,halpha,hheadRows⟩ := hFirst
  have hBadHigh : ∀ (k : Nat) (F : List Nat), bounded F →
      S=k::F → (k=9 ∨ k=10) → exitCarry S.reverse 1=1 → False := by
    intro k F hF hSshape hk hShigh
    have hVactual :
        V=N152CarrySeparation.NeutralRunInverse.aligned (k::F) 0 1 := by
      simpa only [hSshape] using hVword
    have hhigh : exitCarry (k::F).reverse 1=1 := by
      simpa only [hSshape] using hShigh
    have hmap15 : phase54HeadResidual A 15=B55++[4] := by
      simpa only [hp60zero,Nat.mul_zero,Nat.add_zero,hShigh,Nat.reduceAdd]
        using hmap54
    have ht1 : exitCarry B55.reverse 0=1 :=
      two_sixty_high_target_port p60 (exitCarry S.reverse 1)
        (exitCarry B55.reverse 0) ((Q 56).headD 0) ((Q 57).headD 0)
        (exitCarry (Q 57).tail.reverse 1) ((Q 58).headD 0)
        ((Q 59).headD 0) ((Q 60).headD 0) hrows60 hShigh
    have ht0 := phase54_nine_ten_reverse_zero k F V A B55
      hF hA hB55 hk hhigh hVactual hAword hmap15
    exact (by decide : (0:Nat)≠1) (ht0.symm.trans ht1)
  rcases hheadRows with hsmall | hnine | hten | hsmall
  · obtain ⟨hr,hr0,hx,hj,ht,hy,hs,hlam⟩ := hsmall
    have hs1 : s≤1 := by simpa only [hs] using hups
    have h53actual : Q 53=9::7::s::E0 := by
      simpa only [hScons] using h53zero
    exact phase53_seven_small_actual_impossible Q h54 hRows s E0 hs1 h53actual
  · obtain ⟨hr,hr1,hx,hb0,hj,hc0,hy,hs,hlam⟩ := hnine
    have hYactual :
        Y=N152CarrySeparation.NeutralRunInverse.aligned (8::C0) 1 1 := by
      simpa only [hJcons,hj] using hYmap
    have h50actual : twoFiftyResidual (9::B0)=(8::C0)++[16] := by
      simpa only [hXcons,hx,hJcons,hj] using hdeep50
    have h52actual : twoFiftyTwoResidual Y 0=(9::E0)++[10] := by
      simpa only [hScons,hs] using h52zero
    have hhigh := phase50_eight_zero_phase52_nine_high B0 C0 Y E0
      hB0 hC0 hY hE0 hb0 hc0 hYactual h50actual h52actual
    have hS9 : S=9::E0 := by simpa only [hs] using hScons
    have hShigh : exitCarry S.reverse 1=1 := by
      simpa only [hS9] using hhigh
    exact hBadHigh 9 E0 hE0 hS9 (Or.inl rfl) hShigh
  · obtain ⟨hr,hr1,hx,hb0,hj,hc1,hy,hs,hlam⟩ := hten
    have hS10 : S=10::E0 := by simpa only [hs] using hScons
    exact hBadHigh 10 E0 hE0 hS10 (Or.inr rfl) hlam
  · obtain ⟨hr,hr1,hx,hb1,hj,hc0,hy,hs,hlam⟩ := hsmall
    have hs1 : s≤1 := by simpa only [hs] using hups
    have h53actual : Q 53=9::7::s::E0 := by
      simpa only [hScons] using h53zero
    exact phase53_seven_small_actual_impossible Q h54 hRows s E0 hs1 h53actual

/-- Preserve the entire reviewed conditional producer. Both antecedents
that would produce the incompatible generic words are now excluded. -/
theorem nine_sixty_continuation_exclusion
    (Q : Nat → List Nat) (hNine : NineSixtyContinuation Q) :
    NineSixtyContinuation Q ∧
    (Q 49).tail.headD 0≠9 ∧ (Q 45).tail.tail.headD 0≠8 ∧
    ((Q 45).tail.tail.headD 0=5 ∨ (Q 45).tail.tail.headD 0=7) := by
  have h54 := hNine.1.2.2.2.1
  have hRows := hNine.1.2.2.2.2.2
  have hNo9 : (Q 49).tail.headD 0≠9 := by
    intro h9
    have hWords := hNine.2.2.1 h9
    exact nine_sixty_words_impossible Q hWords.1 hWords.2.2 h54 hRows
  have hNo8 : (Q 45).tail.tail.headD 0≠8 := by
    intro h8
    have hWords := hNine.2.2.2 h8
    exact nine_sixty_words_impossible Q hWords.1 hWords.2.2 h54 hRows
  have hOpening := hNine.2.1
  have hFiveSeven :
      (Q 45).tail.tail.headD 0=5 ∨ (Q 45).tail.tail.headD 0=7 := by
    rcases hOpening.2.2.1 with h5 | h7 | h8
    · exact Or.inl h5
    · exact Or.inr h7
    · exact False.elim (hNo8 h8)
  exact ⟨hNine,hNo9,hNo8,hFiveSeven⟩

theorem returning_phase43_seven_seven_nine_exclusion
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7) :
    (((((PhaseFortyThreeSevenLaterSources.SevenContinuationTrace Q ∧
      PhaseFortyThreeSevenPhaseFortyTwoLower.SevenPhase42LowerTrace Q ∧
      (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      PhaseFortyThreeSevenSevenEarlier.SevenSevenEarlierTrace Q) ∧
      PhaseFortyThreeSevenSevenSameJ.SevenSevenSameJTrace Q) ∧
      NineSixtyContinuation Q) ∧
    (Q 49).tail.headD 0≠9 ∧ (Q 45).tail.tail.headD 0≠8 ∧
    ((Q 45).tail.tail.headD 0=5 ∨ (Q 45).tail.tail.headD 0=7) := by
  have hkeep := returning_phase43_seven_seven_nine_sixty Q h hsix hp hk7
  have hnew := nine_sixty_continuation_exclusion Q hkeep.2
  exact ⟨hkeep,hnew.2⟩

theorem returning_phase12_two_second9_seven_seven_nine_exclusion
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9) (hk7 : (Q 43).tail.headD 0=7) :
    (((((PhaseTwelveTwoSecondNineContinuation.SecondNineContinuationTrace Q ∧
      PhaseFortyThreeSevenLaterSources.SevenContinuationTrace Q ∧
      PhaseFortyThreeSevenPhaseFortyTwoLower.SevenPhase42LowerTrace Q ∧
      (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      PhaseFortyThreeSevenSevenEarlier.SevenSevenEarlierTrace Q) ∧
      PhaseFortyThreeSevenSevenSameJ.SevenSevenSameJTrace Q) ∧
      NineSixtyContinuation Q) ∧
    (Q 49).tail.headD 0≠9 ∧ (Q 45).tail.tail.headD 0≠8 ∧
    ((Q 45).tail.tail.headD 0=5 ∨ (Q 45).tail.tail.headD 0=7) := by
  have hkeep := returning_phase12_two_second9_seven_seven_nine_sixty
    Q h P hrow12 h9 hk7
  have hnew := nine_sixty_continuation_exclusion Q hkeep.2
  exact ⟨hkeep,hnew.2⟩

end PhaseFortyNineSevenNineExclusion
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyNineSevenNineExclusion.phase50_eight_zero_phase52_nine_high
#print axioms UniformCapLeftTailDynamics.PhaseFortyNineSevenNineExclusion.phase54_nine_ten_reverse_zero
#print axioms UniformCapLeftTailDynamics.PhaseFortyNineSevenNineExclusion.phase53_seven_small_actual_impossible
#print axioms UniformCapLeftTailDynamics.PhaseFortyNineSevenNineExclusion.nine_sixty_words_impossible
#print axioms UniformCapLeftTailDynamics.PhaseFortyNineSevenNineExclusion.nine_sixty_continuation_exclusion
#print axioms UniformCapLeftTailDynamics.PhaseFortyNineSevenNineExclusion.returning_phase43_seven_seven_nine_exclusion
#print axioms UniformCapLeftTailDynamics.PhaseFortyNineSevenNineExclusion.returning_phase12_two_second9_seven_seven_nine_exclusion
