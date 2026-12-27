import P196.UniformCapLeftTailDynamics.RootEightPhaseThirteenActualSecondStates
import P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenHeadTenSecondPhysical
import P196.UniformCapLeftTailDynamics.RootEightPhaseEighteenTwentyTwoLowZeroExclusion

/-! The actual second-one case keeps its complete earlier and later words.
The phase14 terminal16 cut supplies a lower bound on the same B10 tail;
the phase16/18 join then selects its first coefficient six. -/
namespace UniformCapLeftTailDynamics.PhaseFourteenEighteenSmallOneSources
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTwelvePrefix PhaseFourteenPrefix PhaseSixteenPrefix PhaseEighteenPrefix
open PhaseFifteenNineteenHead PhaseFourteenHeadTenSecond
open PhaseTwentyTwoTwentyFourLowSources PhaseEighteenTwentyTwoLowSources
open PhaseEighteenTwentyTwoLowFollowing PhaseEighteenTwentyTwoLowZeroExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def phase14SecondTail (u r : Nat) (R : List Nat) : List Nat :=
  List.zipWith (·+·)
    (digits R ((r+u/10)/10)++[8+exitCarry R ((r+u/10)/10)])
    (((r+exitCarry R.reverse 0)%10)::(digits R.reverse 0).reverse)

def phase16OneTail (R : List Nat) : List Nat :=
  List.zipWith (·+·) (digits R 0++[4+exitCarry R 0])
    ((1+exitCarry R.reverse 1)::(digits R.reverse 1).reverse)

def phase16ThirteenTail (R : List Nat) : List Nat :=
  List.zipWith (·+·) (digits R 1++[4+exitCarry R 1])
    ((3+exitCarry R.reverse 1)::(digits R.reverse 1).reverse)

private theorem six_fifteen_mod_lower (r e : Nat)
    (hr : r=6 ∨ r=15) (he : e≤1) : 5≤(r+e)%10 := by
  have hc : e=0 ∨ e=1 := by omega
  rcases hr with hr|hr <;> rcases hc with he|he <;>
    subst r <;> subst e <;> decide

private theorem sum_lower (a p : Nat) (hp : 5≤p) : 5≤a+p := by
  omega

theorem phase14_drop_two_complete_factor (u r : Nat) (R : List Nat) :
    (phase14Prefix (u::r::R)).tail.tail=phase14SecondTail u r R := by
  simp only [phase14Prefix,phase14SecondTail,low22_reverse_digits_cons,
    digits,exitCarry,List.cons_append,List.zipWith_cons_cons,
    List.tail_cons,Nat.add_zero]

/-- This bound includes an empty remaining source. -/
theorem phase14_second_tail_head_lower (u r : Nat) (R : List Nat)
    (hR : bounded R) (hr : r=6 ∨ r=15) :
    5≤(phase14SecondTail u r R).headD 0 := by
  have he : exitCarry R.reverse 0≤1 :=
    exit_bound R.reverse 0 (by decide)
      (fun x hx => hR x (List.mem_reverse.mp hx))
  have hp := six_fifteen_mod_lower r (exitCarry R.reverse 0) hr he
  cases R with
  | nil =>
    change 5≤(8+(r+u/10)/10)+(r+0)%10
    exact sum_lower _ _ hp
  | cons x T =>
    change 5≤(x+(r+u/10)/10)%10+(r+exitCarry (x::T).reverse 0)%10
    exact sum_lower _ _ hp

/-- The lower bound is on C in the full terminal16 equation. -/
theorem phase14_head_ten_tail_lower (U C : List Nat)
    (hU : bounded U) (hCne : C≠[])
    (hsecond : U.tail.headD 0=6 ∨ U.tail.headD 0=15)
    (hmap : phase14Prefix U=(11::10::C)++[16]) :
    5≤C.headD 0 := by
  cases U with
  | nil =>
    rcases hsecond with hz|hz
    · exact False.elim ((by decide : (0:Nat)≠6) hz)
    · exact False.elim ((by decide : (0:Nat)≠15) hz)
  | cons u S =>
    cases S with
    | nil =>
      rcases hsecond with hz|hz
      · exact False.elim ((by decide : (0:Nat)≠6) hz)
      · exact False.elim ((by decide : (0:Nat)≠15) hz)
    | cons r R =>
      have hr : r=6 ∨ r=15 := by
        simpa only [List.tail_cons,List.headD_cons] using hsecond
      have hR : bounded R := fun x hx =>
        hU x (List.mem_cons_of_mem u (List.mem_cons_of_mem r hx))
      have hcut : phase14SecondTail u r R=C++[16] := by
        have ht := congrArg (fun A : List Nat => A.tail.tail) hmap
        simpa only [phase14_drop_two_complete_factor,List.cons_append,
          List.tail_cons] using ht
      have hl := phase14_second_tail_head_lower u r R hR hr
      cases C with
      | nil => exact False.elim (hCne rfl)
      | cons c T =>
        have hh := congrArg (fun A : List Nat => A.headD 0) hcut
        have hc : (phase14SecondTail u r R).headD 0=c := by
          simpa only [List.cons_append,List.headD_cons] using hh
        change 5≤c
        exact hc ▸ hl

theorem phase16_one_complete_factor (R : List Nat) (hR : bounded R) :
    phase16Prefix (1::R)=4::phase16OneTail R := by
  have he : exitCarry R.reverse 1≤1 :=
    exit_bound R.reverse 1 (by decide)
      (fun x hx => hR x (List.mem_reverse.mp hx))
  have hq : (1+exitCarry R.reverse 1)/10=0 :=
    Nat.div_eq_of_lt (by omega)
  have hm : (1+exitCarry R.reverse 1)%10=1+exitCarry R.reverse 1 :=
    Nat.mod_eq_of_lt (by omega)
  have hw : exitCarry (1::R).reverse 1=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hq
  simp only [phase16Prefix,phase16OneTail,low22_reverse_digits_cons,
    hw,hm,digits,exitCarry,List.cons_append,List.zipWith_cons_cons,
    Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

theorem phase16_thirteen_complete_factor (R : List Nat) (hR : bounded R) :
    phase16OneTail (13::R)=5::phase16ThirteenTail R := by
  have he : exitCarry R.reverse 1≤1 :=
    exit_bound R.reverse 1 (by decide)
      (fun x hx => hR x (List.mem_reverse.mp hx))
  have hq : (13+exitCarry R.reverse 1)/10=1 := by omega
  have hm : (13+exitCarry R.reverse 1)%10=3+exitCarry R.reverse 1 := by
    omega
  have hw : exitCarry (13::R).reverse 1=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hq
  simp only [phase16OneTail,phase16ThirteenTail,low22_reverse_digits_cons,
    hw,hm,digits,exitCarry,List.cons_append,List.zipWith_cons_cons,
    Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

private theorem one_mod_reverse_one_eleven (v c : Nat)
    (hv : v≤18) (hc : c≤1) (hm : v%10=1)
    (hq : (v+c)/10=1) : v=11 := by
  have hl : 9≤v := by omega
  omega

theorem phase18_one_second_head (V N : List Nat)
    (hV : bounded V) (hVr : exitCarry V.reverse 0=1)
    (h18 : phase18NineTail V=(1::N)++[4]) :
    V.headD 0=11 := by
  cases V with
  | nil =>
    change (0:Nat)=1 at hVr
    exact False.elim ((by decide : (0:Nat)≠1) hVr)
  | cons v H =>
    have hv : v≤18 := hV v List.mem_cons_self
    have hH : bounded H := fun x hx => hV x (List.mem_cons_of_mem v hx)
    have hc : exitCarry H.reverse 0≤1 :=
      exit_bound H.reverse 0 (by decide)
        (fun x hx => hH x (List.mem_reverse.mp hx))
    have hq : (v+exitCarry H.reverse 0)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hVr
    have hh := congrArg (fun A : List Nat => A.headD 0) h18
    have hm : v%10=1 := by
      simpa only [phase18NineTail,digits,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons,Nat.add_zero] using hh
    exact one_mod_reverse_one_eleven v (exitCarry H.reverse 0) hv hc hm hq

theorem low_one_eighteen_prefix (U A W B D Z : List Nat)
    (hSources : ThirteenSevenFollowingSources U A W B D Z)
    (hOne : A.tail.headD 0=1) :
    U=9::11::U.tail.tail := by
  obtain ⟨V,N,K,Y,L,a,w,s,v,hUword,hAword,hWword,hBword,hDword,
    hV,hN,hK,hY,hL,hVne,hVr,hAr,hBr,hKword,hLword,hCalign,hTalign,
    h18,h20,h22,hc,hk,hh,hd,ha,hw,hs,hv,hzero,hwform,hsform,
    hcarry,hvform,hpform,hstate⟩ := hSources
  have ha1 : a=1 := by
    simpa only [hAword,List.tail_cons,List.headD_cons] using hOne
  subst a
  have hVhead := phase18_one_second_head V N hV hVr h18
  cases V with
  | nil => exact False.elim (hVne rfl)
  | cons x T =>
    have hx : x=11 := hVhead
    subst x
    simpa only [hUword,List.tail_cons]

private theorem aligned_low_zero_eleven_scalar (t j : Nat)
    (hj : j≤1) (hz : (t+j)/10=0)
    (he : t%10+(t+j)%10=11) : t=5 ∧ j=1 := by
  have hlt : t+j<10 := by omega
  have ht : t<10 := by omega
  rw [Nat.mod_eq_of_lt ht,Nat.mod_eq_of_lt hlt] at he
  omega

theorem aligned_four_next_eleven (T U H : List Nat)
    (hT : bounded T)
    (hmap : U=N152CarrySeparation.NeutralRunInverse.aligned (4::T) 1 1)
    (hword : U=9::11::H) :
    ∃ J, T=5::J ∧ bounded J ∧ exitCarry J.reverse 1=1 ∧
      U=9::11::N152CarrySeparation.NeutralRunInverse.aligned J 0 1 := by
  have hc : exitCarry T.reverse 1≤1 :=
    exit_bound T.reverse 1 (by decide)
      (fun x hx => hT x (List.mem_reverse.mp hx))
  have hm : (4+exitCarry T.reverse 1)%10=4+exitCarry T.reverse 1 :=
    Nat.mod_eq_of_lt (by omega)
  have hh := congrArg (fun A : List Nat => A.headD 0) hmap
  have he : 9=5+(4+exitCarry T.reverse 1) := by
    simpa only [hword,aligned_cons,List.headD_cons,hm,
      Nat.reduceAdd,Nat.reduceMod] using hh
  have hzero : exitCarry T.reverse 1=0 := by omega
  cases T with
  | nil =>
    change (1:Nat)=0 at hzero
    exact False.elim ((by decide : (1:Nat)≠0) hzero)
  | cons t J =>
    have hJ : bounded J := fun x hx => hT x (List.mem_cons_of_mem t hx)
    have hj : exitCarry J.reverse 1≤1 :=
      exit_bound J.reverse 1 (by decide)
        (fun x hx => hJ x (List.mem_reverse.mp hx))
    have hz : (t+exitCarry J.reverse 1)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hzero
    have hn := congrArg (fun A : List Nat => A.tail.headD 0) hmap
    have he11 : t%10+(t+exitCarry J.reverse 1)%10=11 := by
      have hh11 : 11=t%10+(t+exitCarry J.reverse 1)%10 := by
        simpa only [hword,aligned_cons,List.headD_cons,List.tail_cons,
          Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] using hn
      exact hh11.symm
    obtain ⟨ht5,hj1⟩ := aligned_low_zero_eleven_scalar t
      (exitCarry J.reverse 1) hj hz he11
    subst t
    refine ⟨J,rfl,hJ,hj1,?_⟩
    simpa only [aligned_cons,hzero,hj1,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero] using hmap

private theorem phase16_large_source_six_scalar (c b r q : Nat)
    (hc : c≤18) (hb : b≤1) (hr : r≤18) (hq : q≤1)
    (hzero : (c+b)/10=0) (hlower : 5≤c)
    (hrform : r=(c+1)%10+(c+b)%10)
    (hf : r%10+(1+(r+q)/10)=5) :
    c=6 ∧ b=0 ∧ r=13 := by
  have hcb : c+b<10 := by omega
  have hc9 : c≤9 := by omega
  by_cases hnine : c=9
  · have hb0 : b=0 := by omega
    have hr9 : r=9 := by
      simpa only [hnine,hb0,Nat.reduceAdd,Nat.reduceMod] using hrform
    rw [hr9] at hf
    simp only [Nat.reduceMod] at hf
    omega
  · have hcp : c+1<10 := by omega
    have hlin : r=2*c+1+b := by
      rw [Nat.mod_eq_of_lt hcp,Nat.mod_eq_of_lt hcb] at hrform
      omega
    have hrlo : 11≤r := by omega
    have hdiv : (r+q)/10=1 := by omega
    have hmod : r%10=r-10 := by omega
    rw [hdiv,hmod] at hf
    omega

/-- Both whole phase16 and phase18 words select the same C=6::P. -/
theorem phase16_ten_one_source_six (C R E U H : List Nat)
    (hC : bounded C) (hR : bounded R) (hE : bounded E)
    (hCr : exitCarry C.reverse 1=0) (hClower : 5≤C.headD 0)
    (hRform : R=N152CarrySeparation.NeutralRunInverse.aligned C 1 1)
    (hEform : E=phase16Prefix (1::R))
    (hUform : U=N152CarrySeparation.NeutralRunInverse.aligned E 1 1)
    (hUword : U=9::11::H) :
    ∃ P J, C=6::P ∧ bounded P ∧ exitCarry P.reverse 1=0 ∧
      R=13::N152CarrySeparation.NeutralRunInverse.aligned P 0 1 ∧
      E=4::5::J ∧ bounded J ∧ exitCarry J.reverse 1=1 ∧
      J=phase16ThirteenTail
        (N152CarrySeparation.NeutralRunInverse.aligned P 0 1) ∧
      U=9::11::N152CarrySeparation.NeutralRunInverse.aligned J 0 1 := by
  let T := phase16OneTail R
  have hE4 : E=4::T := hEform.trans (phase16_one_complete_factor R hR)
  have hT : bounded T := by
    intro x hx
    apply hE x
    rw [hE4]
    exact List.mem_cons_of_mem 4 hx
  have hU4 : U=N152CarrySeparation.NeutralRunInverse.aligned (4::T) 1 1 := by
    simpa only [hE4] using hUform
  obtain ⟨J,hTword,hJ,hJr,hUfull⟩ :=
    aligned_four_next_eleven T U H hT hU4 hUword
  cases C with
  | nil =>
    change (1:Nat)=0 at hCr
    exact False.elim ((by decide : (1:Nat)≠0) hCr)
  | cons c P =>
    have hc : c≤18 := hC c List.mem_cons_self
    have hP : bounded P := fun x hx => hC x (List.mem_cons_of_mem c hx)
    have hb : exitCarry P.reverse 1≤1 :=
      exit_bound P.reverse 1 (by decide)
        (fun x hx => hP x (List.mem_reverse.mp hx))
    have hzero : (c+exitCarry P.reverse 1)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hCr
    let r := (c+1)%10+(c+exitCarry P.reverse 1)%10
    let S := N152CarrySeparation.NeutralRunInverse.aligned P ((c+1)/10) 1
    have hRword : R=r::S := by
      simpa only [aligned_cons,r,S] using hRform
    have hr : r≤18 := by
      apply hR r
      rw [hRword]
      exact List.mem_cons_self
    have hS : bounded S := by
      intro x hx
      apply hR x
      rw [hRword]
      exact List.mem_cons_of_mem r hx
    have hq : exitCarry S.reverse 1≤1 :=
      exit_bound S.reverse 1 (by decide)
        (fun x hx => hS x (List.mem_reverse.mp hx))
    have hh := congrArg (fun A : List Nat => A.headD 0) hTword
    have hf : r%10+(1+(r+exitCarry S.reverse 1)/10)=5 := by
      simpa only [T,hRword,phase16OneTail,digits,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,
        exit_append,exitCarry,Nat.add_zero] using hh
    obtain ⟨hc6,hPzero,_⟩ := phase16_large_source_six_scalar c
      (exitCarry P.reverse 1) r (exitCarry S.reverse 1)
      hc hb hr hq hzero hClower rfl hf
    subst c
    have hR13 : R=13::N152CarrySeparation.NeutralRunInverse.aligned P 0 1 := by
      simpa only [aligned_cons,hPzero,Nat.reduceAdd,Nat.reduceMod,
        Nat.reduceDiv] using hRform
    have hRtail : bounded (N152CarrySeparation.NeutralRunInverse.aligned P 0 1) := by
      intro x hx
      apply hR x
      rw [hR13]
      exact List.mem_cons_of_mem 13 hx
    have hJmap : J=phase16ThirteenTail
        (N152CarrySeparation.NeutralRunInverse.aligned P 0 1) := by
      have ht := congrArg List.tail hTword
      simpa only [T,hR13,phase16_thirteen_complete_factor _ hRtail,
        List.tail_cons] using ht.symm
    exact ⟨P,J,rfl,hP,hPzero,hR13,
      hE4.trans (congrArg (List.cons 4) hTword),hJ,hJr,hJmap,hUfull⟩

abbrev SmallOneEarlierSources (Q : Nat → List Nat) (B : List Nat) : Prop :=
  PhaseFifteenHeadTenSecond Q (Q 13) ∧
    ∃ P J, B=10::6::P ∧ bounded P ∧ exitCarry P.reverse 1=0 ∧
      Q 15=11::10::6::P ∧
      Q 16=(1::13::N152CarrySeparation.NeutralRunInverse.aligned P 0 1)++[14] ∧
      Q 17=4::5::J ∧ bounded J ∧ exitCarry J.reverse 1=1 ∧
      Q 18=9::11::N152CarrySeparation.NeutralRunInverse.aligned J 0 1 ∧
      J=phase16ThirteenTail
        (N152CarrySeparation.NeutralRunInverse.aligned P 0 1)

abbrev PhaseEighteenTwentyTwoLowOneTrace
    (Q : Nat → List Nat) (Z : List Nat) : Prop :=
  PhaseEighteenTwentyTwoLowNonzeroTrace Q Z ∧
    ∃ B, ActualPhaseThirteenHead13SecondTrace Q B ∧
      SmallOneEarlierSources Q B

/-- Preserve the complete low-history producer and the full actual Q13
origin. This selects a necessary prefix without excluding second one. -/
theorem returning_phase18_phase22_actual_low_one
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (Z : List Nat)
    (hFollowing : PhaseEighteenTwentyTwoLowNonzeroTrace Q Z)
    (hOne : (Q 19).tail.headD 0=1) :
    PhaseEighteenTwentyTwoLowOneTrace Q Z := by
  have h19 : (Q 19).headD 0=13 := hFollowing.1.1.2.2.1
  have hsmall : (Q 19).tail.headD 0<3 := by
    rw [hOne] <;> decide
  obtain ⟨B,hjoined,hB10,hBtail,h17head⟩ :=
    returning_phase13_head13_small_second_origin Q h h19 hsmall
  have htrace := hjoined.1
  have h14word := (returning_phase13_actual_zero_ports Q h).1
  have hTen := (returning_phase15_head_ten_second Q h (Q 13) B
    rfl h14word htrace hB10).2
  have hsecond : (Q 14).tail.headD 0=6 ∨ (Q 14).tail.headD 0=15 := by
    have hs := hTen.2
    rcases hs with ⟨_,_,_,_,hr,_⟩|⟨_,_,_,_,hr,_⟩|
      ⟨_,_,_,_,hr,_⟩|⟨_,_,_,_,hr,_⟩
    · exact Or.inl hr
    · exact Or.inr hr
    · exact Or.inl hr
    · exact Or.inr hr
  have h14accept := h 14 (by decide)
  change Accept (leftFrame (tableFrame 14) 0 8 16)
    (Q 14++[8,8]) (Q 15++[16,16]) at h14accept
  have hU14 : bounded (Q 14) := fun x hx =>
    h14accept.1 x (List.mem_append_left _ hx)
  have h18prefix := low_one_eighteen_prefix (Q 18) (Q 19) (Q 20)
    (Q 21) (Q 22) (Q 23) hFollowing.1.2 hOne
  cases B with
  | nil =>
    change (0:Nat)=10 at hB10
    exact False.elim ((by decide : (0:Nat)≠10) hB10)
  | cons b C =>
    have hb : b=10 := hB10
    subst b
    have hCzero : exitCarry C.reverse 1=0 := hBtail
    have hCne : C≠[] := by
      intro hz
      rw [hz] at hCzero
      change (1:Nat)=0 at hCzero
      exact (by decide : (1:Nat)≠0) hCzero
    have h16 := htrace.2.1
    rcases h16 with ⟨hB,_,h15,_,_,hD,hQ16,hQ17,hE,hQ18,_⟩
    have hC : bounded C := fun x hx => hB x (List.mem_cons_of_mem 10 hx)
    have hmap14 := htrace.1.2.2.2.1
    have hmap : phase14Prefix (Q 14)=(11::10::C)++[16] := by
      simpa only [h14word,h15] using hmap14
    have hlower := phase14_head_ten_tail_lower (Q 14) C
      hU14 hCne hsecond hmap
    let R := N152CarrySeparation.NeutralRunInverse.aligned C 1 1
    have hDword : N152CarrySeparation.NeutralRunInverse.aligned (10::C) 1 1=
        1::R := by
      simp only [aligned_cons,hCzero,Nat.reduceAdd,Nat.reduceMod,
        Nat.reduceDiv,R]
    change bounded (N152CarrySeparation.NeutralRunInverse.aligned (10::C) 1 1) at hD
    change Q 16=N152CarrySeparation.NeutralRunInverse.aligned (10::C) 1 1++[14] at hQ16
    change Q 17=phase16Prefix
      (N152CarrySeparation.NeutralRunInverse.aligned (10::C) 1 1) at hQ17
    change bounded (phase16Prefix
      (N152CarrySeparation.NeutralRunInverse.aligned (10::C) 1 1)) at hE
    change Q 18=N152CarrySeparation.NeutralRunInverse.aligned
      (phase16Prefix (N152CarrySeparation.NeutralRunInverse.aligned (10::C) 1 1))
      1 1 at hQ18
    have hR : bounded R := by
      intro x hx
      apply hD x
      rw [hDword]
      exact List.mem_cons_of_mem 1 hx
    have hQ17bound : bounded (Q 17) := by
      simpa only [hQ17] using hE
    have hEform : Q 17=phase16Prefix (1::R) := by
      simpa only [hDword] using hQ17
    have hUform : Q 18=N152CarrySeparation.NeutralRunInverse.aligned (Q 17) 1 1 := by
      simpa only [hQ17] using hQ18
    obtain ⟨P,J,hC6,hP,hPr,hR13,hE45,hJ,hJr,hJmap,hU9⟩ :=
      phase16_ten_one_source_six C R (Q 17) (Q 18) (Q 18).tail.tail
        hC hR hQ17bound hCzero hlower rfl hEform hUform h18prefix
    have hBword : 10::C=10::6::P := congrArg (List.cons 10) hC6
    have h15full : Q 15=11::10::6::P :=
      h15.trans (congrArg (List.cons 11) hBword)
    have h16full : Q 16=
        (1::13::N152CarrySeparation.NeutralRunInverse.aligned P 0 1)++[14] := by
      simpa only [hDword,hR13] using hQ16
    exact ⟨hFollowing,10::C,hjoined,hTen,P,J,hBword,hP,hPr,
      h15full,h16full,hE45,hJ,hJr,hU9,hJmap⟩

#print axioms phase14_drop_two_complete_factor
#print axioms phase14_second_tail_head_lower
#print axioms phase14_head_ten_tail_lower
#print axioms phase16_one_complete_factor
#print axioms phase16_thirteen_complete_factor
#print axioms phase18_one_second_head
#print axioms low_one_eighteen_prefix
#print axioms aligned_four_next_eleven
#print axioms phase16_ten_one_source_six
#print axioms returning_phase18_phase22_actual_low_one

end UniformCapLeftTailDynamics.PhaseFourteenEighteenSmallOneSources
