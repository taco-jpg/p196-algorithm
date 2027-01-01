import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyFiveOnePullback

/-! The same J1/K10 words force the phase39 following outlet1 when its
second cell is at most6 and differs from3. The later contrary outlet is
not assumed here. Complete phase34/36/38 words remain explicit. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting PhaseEightSixteenPrefix
open PhaseThirtyThreeTwelveSources PhaseThirtyThreeTwelveTerminalSources
open PhaseThirtyThreeTwelveFortyFiveHeads PhaseThirtyThreeTwelveCoupledTrace
open PhaseThirtyFiveOnePullback
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyFiveOneFollowingPort

def phase36OneTail (I : List Nat) (b : Nat) : List Nat :=
  List.zipWith (·+·) (digits I 0++[2+exitCarry I 0])
    (((b+exitCarry I.reverse 0)%10)::(digits I.reverse 0).reverse)

private theorem tail_bounded (A : List Nat) (hA : bounded A) :
    bounded A.tail := by
  cases A with
  | nil => exact hA
  | cons a A =>
    intro x hx
    exact hA x (List.mem_cons_of_mem a hx)

private theorem reverse_one_of_head_ge_ten
    (A : List Nat) (hA : bounded A) (hhead : 10≤A.headD 0) :
    exitCarry A.reverse 1=1 := by
  cases A with
  | nil =>
    change (10:Nat)≤0 at hhead
    omega
  | cons a A =>
    have ha : a≤18 := hA a List.mem_cons_self
    have htail : bounded A := by
      intro x hx
      exact hA x (List.mem_cons_of_mem a hx)
    have hr : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
      (fun x hx => htail x (List.mem_reverse.mp hx))
    change 10≤a at hhead
    rw [List.reverse_cons,exit_append]
    change (a+exitCarry A.reverse 1)/10=1
    omega

private theorem one_small_following_scalar
    (f n r b p : Nat) (hf : f≤1) (hn : n≤1) (hr : r≤1)
    (hb : b=6+2*f+n)
    (hp : p=(b+1)%10+(12+(b+r)/10)%10)
    (hp6 : p≤6) (hp3 : p≠3) :
    f=1 ∧ n=1 ∧ r=0 ∧ p=2 := by
  have hf1 : f=1 := by
    by_cases hf0 : f=0
    · have hb6 : 6≤b := by omega
      have hb7 : b≤7 := by omega
      have hq : (b+r)/10=0 := Nat.div_eq_of_lt (by omega)
      have hm : (b+1)%10=b+1 := Nat.mod_eq_of_lt (by omega)
      rw [hq,hm] at hp
      simp only [Nat.add_zero,Nat.reduceMod] at hp
      omega
    · omega
  have hn1 : n=1 := by
    by_cases hn0 : n=0
    · have hb8 : b=8 := by omega
      have hq : (b+r)/10=0 := Nat.div_eq_of_lt (by omega)
      rw [hq,hb8] at hp
      simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] at hp
      omega
    · omega
  have hb9 : b=9 := by omega
  have hq : (b+r)/10=r := by rw [hb9]; omega
  have hm : (12+r)%10=2+r := by omega
  rw [hq,hb9,hm] at hp
  simp only [Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] at hp
  exact ⟨hf1,hn1,by omega,by omega⟩

private theorem phase34_one_output_head_upper
    (M N : List Nat) (hM : bounded M)
    (hmap : phase34AfterCell 1 M=N++[10]) : N.headD 0≤11 := by
  cases N with
  | nil => decide
  | cons n N =>
    cases M with
    | nil =>
      have hh := congrArg (fun X : List Nat => X.headD 0) hmap
      change (6:Nat)=n at hh
      change n≤11
      omega
    | cons m M =>
      have hr : exitCarry (m::M).reverse 1≤1 :=
        exit_bound (m::M).reverse 1 (by decide)
          (fun x hx => hM x (List.mem_reverse.mp hx))
      have hpad : (1+exitCarry (m::M).reverse 1)%10=
          1+exitCarry (m::M).reverse 1 := Nat.mod_eq_of_lt (by omega)
      have hh := congrArg (fun X : List Nat => X.headD 0) hmap
      unfold phase34AfterCell at hh
      simp only [digits,Nat.reduceDiv,Nat.add_zero,hpad,
        List.cons_append,List.zipWith_cons_cons,List.headD_cons] at hh
      have hm : m%10<10 := Nat.mod_lt _ (by decide)
      change n≤11
      omega

private theorem ten_eleven_aligned_head
    (a e : Nat) (ha10 : 10≤a) (ha11 : a≤11) (he : e≤1) :
    a%10+(a+e)%10≤3 := by
  have hm : a%10=a-10 := by omega
  have heq : (a+e)%10=a+e-10 := by omega
  rw [hm,heq]
  omega

private theorem twelve_thirteen_aligned_head
    (a e : Nat) (ha12 : 12≤a) (ha13 : a≤13) (he : e≤1) :
    4≤a%10+(a+e)%10 ∧ a%10+(a+e)%10≤7 := by
  have hm : a%10=a-10 := by omega
  have heq : (a+e)%10=a+e-10 := by omega
  rw [hm,heq]
  constructor <;> omega

private theorem phase36_one_factor
    (I : List Nat) (f : Nat) (hI : bounded I) (hf : f≤1) :
    phase36AfterFourteen (10::(2+f)::I)=
      6::(3+f)::phase36OneTail I (2+f) := by
  have hr : exitCarry I.reverse 0≤1 := exit_bound I.reverse 0 (by decide)
    (fun x hx => hI x (List.mem_reverse.mp hx))
  have hmid : exitCarry ((2+f)::I).reverse 0=0 := by
    rw [List.reverse_cons,exit_append]
    change (2+f+exitCarry I.reverse 0)/10=0
    exact Nat.div_eq_of_lt (by omega)
  have hfull : exitCarry (10::(2+f)::I).reverse 0=1 := by
    rw [List.reverse_cons,exit_append]
    change (10+exitCarry ((2+f)::I).reverse 0)/10=1
    rw [hmid]
  have hd : (2+f+1)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (2+f+1)%10=3+f := by
    have hmod : (2+f+1)%10=2+f+1 := Nat.mod_eq_of_lt (by omega)
    omega
  have hh10 := ffba_twelve_nine_nine_reverse_digits_cons 10 ((2+f)::I) 0
  have hhb := ffba_twelve_nine_nine_reverse_digits_cons (2+f) I 0
  rw [hhb,hmid] at hh10
  unfold phase36AfterFourteen
  rw [hfull,hh10]
  simp only [digits,exitCarry,phase36OneTail,Nat.reduceAdd,Nat.reduceDiv,
    Nat.reduceMod,hd,hm,Nat.add_zero,Nat.zero_add,
    List.cons_append,List.zipWith_cons_cons]

private theorem phase8_second_twelve (b : Nat) (U : List Nat) :
    (phase8Prefix (12::b::U) 8).tail.headD 0=
      (b+1)%10+(12+(b+exitCarry U.reverse 0)/10)%10 := by
  have hh := ffba_twelve_nine_nine_reverse_digits_cons 12 (b::U) 0
  have hr : exitCarry (b::U).reverse 0=(b+exitCarry U.reverse 0)/10 := by
    simp only [List.reverse_cons,exit_append,exitCarry]
  unfold phase8Prefix
  rw [hh]
  simp only [digits,List.cons_append,List.zipWith_cons_cons,
    List.tail_cons,List.headD_cons,Nat.reduceAdd,Nat.reduceDiv,hr]

private theorem phase8_third_twelve_nine
    (b : Nat) (U : List Nat) (hr : exitCarry (b::U).reverse 0=0) :
    (phase8Prefix (12::9::b::U) 8).tail.tail.headD 0=(b+1)%10+9 := by
  have hh12 := ffba_twelve_nine_nine_reverse_digits_cons 12 (9::b::U) 0
  have hh9 := ffba_twelve_nine_nine_reverse_digits_cons 9 (b::U) 0
  rw [hh9] at hh12
  unfold phase8Prefix
  rw [hh12]
  simp only [digits,hr,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
    List.cons_append,List.zipWith_cons_cons,List.tail_cons,List.headD_cons]

private theorem phase36_one_tail_head
    (I U H : List Nat) (b h g : Nat)
    (hIword : I=b::U) (hg : exitCarry I.reverse 0=g)
    (hmap : phase36OneTail I 3=(h::H)++[4]) :
    h=b%10+(3+g)%10 := by
  have hh := congrArg (fun X : List Nat => X.headD 0) hmap
  unfold phase36OneTail at hh
  rw [hg,hIword] at hh
  simp only [digits,Nat.add_zero,List.cons_append,
    List.zipWith_cons_cons,List.headD_cons] at hh
  exact hh.symm

private theorem middle_aligned_head
    (M N I H : List Nat)
    (hM : bounded M) (hN : bounded N) (hI : bounded I) (hH : bounded H)
    (hNne : N≠[])
    (hmap34 : phase34AfterCell 1 M=N++[10])
    (hNrev : exitCarry N.reverse 1=1)
    (hIword : I=aligned N 0 1)
    (hmap36 : phase36OneTail I 3=H++[4])
    (hHrev : exitCarry H.reverse 0=1) :
    4≤(aligned H 0 0).headD 0 ∧ (aligned H 0 0).headD 0≤7 := by
  have hNupper := phase34_one_output_head_upper M N hM hmap34
  cases H with
  | nil =>
    change (0:Nat)=1 at hHrev
    omega
  | cons h B =>
    have hB : bounded B := by
      intro x hx
      exact hH x (List.mem_cons_of_mem h hx)
    let d := exitCarry B.reverse 0
    have hd : d≤1 := exit_bound B.reverse 0 (by decide)
      (fun x hx => hB x (List.mem_reverse.mp hx))
    have hHq : (h+d)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,d] using hHrev
    have hh9 : 9≤h := by omega
    cases N with
    | nil => exact False.elim (hNne rfl)
    | cons a A =>
      change a≤11 at hNupper
      have hA : bounded A := by
        intro x hx
        exact hN x (List.mem_cons_of_mem a hx)
      let e := exitCarry A.reverse 1
      have he : e≤1 := exit_bound A.reverse 1 (by decide)
        (fun x hx => hA x (List.mem_reverse.mp hx))
      have hsource : (a+e)/10=1 := by
        simpa only [List.reverse_cons,exit_append,exitCarry,e] using hNrev
      have ha9 : 9≤a := by omega
      let b := a%10+(a+e)%10
      let U := aligned A (a/10) 1
      have hIwhole : I=b::U := by
        simpa only [aligned_cons,Nat.add_zero,b,e,U] using hIword
      have hU : bounded U := by
        have hh : bounded (b::U) := by simpa only [hIwhole] using hI
        intro x hx
        exact hh x (List.mem_cons_of_mem b hx)
      have hu : exitCarry U.reverse 0≤1 := exit_bound U.reverse 0 (by decide)
        (fun x hx => hU x (List.mem_reverse.mp hx))
      let g := exitCarry I.reverse 0
      have hg : g≤1 := exit_bound I.reverse 0 (by decide)
        (fun x hx => hI x (List.mem_reverse.mp hx))
      have hcell : h=b%10+(3+g)%10 :=
        phase36_one_tail_head I U B b h g hIwhole rfl hmap36
      have h12 : 12≤h ∧ h≤13 := by
        by_cases haeq : a=9
        · have he1 : e=1 := by omega
          have hb9 : b=9 := by
            simp only [b,haeq,he1,Nat.reduceAdd,Nat.reduceMod]
          have hmod : (3+g)%10=3+g := Nat.mod_eq_of_lt (by omega)
          rw [hb9,hmod] at hcell
          simp only [Nat.reduceMod] at hcell
          constructor <;> omega
        · have ha10 : 10≤a := by omega
          have hb3 : b≤3 := ten_eleven_aligned_head a e ha10 hNupper he
          have hg0 : g=0 := by
            change exitCarry I.reverse 0=0
            rw [hIwhole,List.reverse_cons,exit_append]
            change (b+exitCarry U.reverse 0)/10=0
            exact Nat.div_eq_of_lt (by omega)
          have hbmod : b%10=b := Nat.mod_eq_of_lt (by omega)
          rw [hg0,hbmod] at hcell
          simp only [Nat.add_zero,Nat.reduceMod] at hcell
          omega
      have hhead : (aligned (h::B) 0 0).headD 0=h%10+(h+d)%10 := by
        simp only [aligned_cons,List.headD_cons,Nat.add_zero,d]
      rw [hhead]
      exact twelve_thirteen_aligned_head h d h12.1 h12.2 hd

/-- Complete phase34 and phase36 suffixes force the actual phase39
following outlet. The two small-second-cell hypotheses remain explicit. -/
theorem phase34_thirty_six_one_small_following
    (M N S R P : List Nat)
    (hM : bounded M) (hN : bounded N) (hNne : N≠[])
    (hInput : bounded (aligned (5::1::N) 0 1))
    (hS : bounded S) (hSne : S≠[]) (hR : bounded R) (hP : bounded P)
    (hmap34 : phase34AfterCell 1 M=N++[10])
    (hmap36 : phase36AfterFourteen (aligned (5::1::N) 0 1)=(6::S)++[4])
    (hSr : exitCarry S.reverse 0=0)
    (hRword : R=aligned (6::S) 0 0)
    (hPword : P=phase8Prefix R 8)
    (hp6 : P.tail.headD 0≤6) (hp3 : P.tail.headD 0≠3) :
    P.tail.headD 0=2 ∧
      14≤P.tail.tail.headD 0 ∧ P.tail.tail.headD 0≤17 ∧
      exitCarry P.tail.tail.reverse 1=1 := by
  let f := exitCarry N.reverse 1
  let I := aligned N 0 1
  have hf : f≤1 := exit_bound N.reverse 1 (by decide)
    (fun x hx => hN x (List.mem_reverse.mp hx))
  have hJr : exitCarry (1::N).reverse 1=0 := by
    rw [List.reverse_cons,exit_append]
    change (1+f)/10=0
    exact Nat.div_eq_of_lt (by omega)
  have hcell1 : (1+0)%10+(1+f)%10=2+f := by
    have hm : (1+f)%10=1+f := Nat.mod_eq_of_lt (by omega)
    rw [hm]
    simp only [Nat.reduceAdd,Nat.reduceMod]
    omega
  have hinner : aligned (1::N) 0 1=(2+f)::I := by
    rw [aligned_cons]
    exact congrArg (fun z : Nat => z::I) hcell1
  have hInputWord : aligned (5::1::N) 0 1=10::(2+f)::I := by
    rw [aligned_cons,hJr]
    simpa only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using
      congrArg (fun X : List Nat => 10::X) hinner
  have hInputBound : bounded (10::(2+f)::I) := by
    simpa only [hInputWord] using hInput
  have hI : bounded I := by
    intro x hx
    exact hInputBound x (List.mem_cons_of_mem 10
      (List.mem_cons_of_mem (2+f) hx))
  cases S with
  | nil => exact False.elim (hSne rfl)
  | cons a H =>
    have hH : bounded H := by
      intro x hx
      exact hS x (List.mem_cons_of_mem a hx)
    have hcut := hmap36
    rw [hInputWord,phase36_one_factor I f hI hf] at hcut
    simp only [List.cons_append] at hcut
    have hsmall := (List.cons.inj hcut).2
    have ha : a=3+f := (List.cons.inj hsmall).1.symm
    have hsmallMap : phase36OneTail I (2+f)=H++[4] :=
      (List.cons.inj hsmall).2
    let n := exitCarry H.reverse 0
    let R2 := aligned H 0 0
    have hn : n≤1 := exit_bound H.reverse 0 (by decide)
      (fun x hx => hH x (List.mem_reverse.mp hx))
    have had : (a+0)/10=0 := Nat.div_eq_of_lt (by omega)
    have halow : (a+0)%10=a := by
      have hh : (a+0)%10=a+0 := Nat.mod_eq_of_lt (by omega)
      omega
    have hahigh : (a+n)%10=a+n := Nat.mod_eq_of_lt (by omega)
    have hacell : (a+0)%10+(a+n)%10=2*a+n := by
      rw [halow,hahigh]
      omega
    have hRinner : aligned (a::H) 0 0=(2*a+n)::R2 := by
      rw [aligned_cons]
      change ((a+0)%10+(a+n)%10)::aligned H ((a+0)/10) 0=(2*a+n)::R2
      rw [had]
      exact congrArg (fun z : Nat => z::R2) hacell
    have hRfull : R=12::(2*a+n)::R2 := by
      rw [hRword,aligned_cons,hSr]
      simpa only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using
        congrArg (fun X : List Nat => 12::X) hRinner
    have hRbound : bounded (12::(2*a+n)::R2) := by
      simpa only [hRfull] using hR
    have hR2 : bounded R2 := by
      intro x hx
      exact hRbound x (List.mem_cons_of_mem 12
        (List.mem_cons_of_mem (2*a+n) hx))
    let r := exitCarry R2.reverse 0
    have hr : r≤1 := exit_bound R2.reverse 0 (by decide)
      (fun x hx => hR2 x (List.mem_reverse.mp hx))
    have hp : P.tail.headD 0=
        (2*a+n+1)%10+(12+(2*a+n+r)/10)%10 := by
      rw [hPword,hRfull]
      exact phase8_second_twelve (2*a+n) R2
    have hb : 2*a+n=6+2*f+n := by omega
    obtain ⟨hf1,hn1,hr0,hp2⟩ :=
      one_small_following_scalar f n r (2*a+n) (P.tail.headD 0)
        hf hn hr hb hp hp6 hp3
    have ha4 : a=4 := by omega
    have hsmall3 : phase36OneTail I 3=H++[4] := by
      simpa only [hf1,Nat.reduceAdd] using hsmallMap
    have hbounds : 4≤R2.headD 0 ∧ R2.headD 0≤7 :=
      middle_aligned_head M N I H hM hN hI hH hNne hmap34
        hf1 rfl hsmall3 hn1
    change exitCarry R2.reverse 0=0 at hr0
    cases hR2case : R2 with
    | nil =>
      have hbad : (4:Nat)≤0 := by
        simpa only [hR2case,List.headD_nil] using hbounds.1
      omega
    | cons b U =>
      have hb4 : 4≤b := by
        simpa only [hR2case,List.headD_cons] using hbounds.1
      have hb7 : b≤7 := by
        simpa only [hR2case,List.headD_cons] using hbounds.2
      have htailr : exitCarry (b::U).reverse 0=0 := by
        simpa only [hR2case] using hr0
      have hRactual : R=12::9::b::U := by
        simpa only [ha4,hn1,Nat.reduceMul,Nat.reduceAdd,hR2case] using hRfull
      have hpnext : P.tail.tail.headD 0=(b+1)%10+9 := by
        rw [hPword,hRactual]
        exact phase8_third_twelve_nine b U htailr
      have hbmod : (b+1)%10=b+1 := Nat.mod_eq_of_lt (by omega)
      rw [hbmod] at hpnext
      have hlo : 14≤P.tail.tail.headD 0 := by omega
      have hhi : P.tail.tail.headD 0≤17 := by omega
      have hP2 : bounded P.tail.tail := tail_bounded P.tail (tail_bounded P hP)
      exact ⟨hp2,hlo,hhi,reverse_one_of_head_ge_ten P.tail.tail hP2 (by omega)⟩

private theorem one_head_ten_residual
    (K L J : List Nat) (hsource : OneHeadSources K L J)
    (hK10 : K.headD 0=10) :
    ∃ M N, J=1::N ∧ bounded M ∧ bounded N ∧ N≠[] ∧
      phase34AfterCell 1 M=N++[10] := by
  obtain ⟨a,m,A,M,N,hKword,hLword,hJword,hA,hM,hN,hMword,hAf,
    hbranches,hmap,hlen,hnext⟩ := hsource
  have ha10 : a=10 := by
    simpa only [hKword,List.headD_cons] using hK10
  have hm1 : m=1 := by
    rcases hbranches with ⟨_,hm,_,_⟩|⟨ha14,_,_,_⟩
    · exact hm
    · omega
  have hlo : 2≤N.headD 0 := hnext ha10
  have hNne : N≠[] := by
    intro hz
    have hbad : (2:Nat)≤0 := by
      simpa only [hz,List.headD_nil] using hlo
    omega
  exact ⟨M,N,hJword,hM,hN,hNne,by simpa only [hm1] using hmap⟩

/-- Retain the complete original coupled trace and both J1 source arms.
Only the explicit K10 arm is joined to the same phase37/39 words here. -/
theorem returning_phase35_one_small_following
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    (Head12CompleteTrace Q ∧
      ((Q 35).tail.headD 0=5 →
        (Q 35).tail.tail.headD 0=1 →
        OneHeadSources (Q 33).tail.tail (Q 34).tail.tail (Q 35).tail.tail)) ∧
    ((Q 35).tail.headD 0=5 →
      (Q 35).tail.tail.headD 0=1 →
      (Q 33).tail.tail.headD 0=10 →
      (Q 39).tail.headD 0≤6 → (Q 39).tail.headD 0≠3 →
      (Q 39).tail.headD 0=2 ∧
        14≤(Q 39).tail.tail.headD 0 ∧ (Q 39).tail.tail.headD 0≤17 ∧
        exitCarry (Q 39).tail.tail.reverse 1=1) := by
  have hprior := returning_phase35_five_third_one_sources Q h
  refine ⟨hprior,?_⟩
  intro hsecond hthird hK10 hp6 hp3
  have hsource := hprior.2 hsecond hthird
  obtain ⟨_,h3138,h3740,_,_,_,_,_,hterminal,hlate,_⟩ := hprior.1
  obtain ⟨T,h33,hT,hTr,hTf,hterms⟩ := hterminal
  obtain ⟨b,K,u,L,s,J,V,hTb,hK,hKne,hLword,hL,h34,h35,hJ,hJne,
    hsourceRows,hKf,hJf,h36,h37,hV,hVne,hVtailne,hVhead,hVlo,hVhi,
    hVr,hVnine,hcut34,hcut36,_⟩ := hterms
  have hs5 : s=5 := by
    simpa only [h35,List.tail_cons,List.headD_cons] using hsecond
  have hlocal : OneHeadSources K L J := by
    simpa only [h33,hTb,h34,h35,List.tail_cons] using hsource
  have hKten : K.headD 0=10 := by
    simpa only [h33,hTb,List.tail_cons] using hK10
  obtain ⟨M,N,hJword,hM,hN,hNne,hmap34⟩ :=
    one_head_ten_residual K L J hlocal hKten
  have hNr : exitCarry N.reverse 1≤1 := exit_bound N.reverse 1 (by decide)
    (fun x hx => hN x (List.mem_reverse.mp hx))
  have hJzero : exitCarry J.reverse 1=0 := by
    rw [hJword,List.reverse_cons,exit_append]
    change (1+exitCarry N.reverse 1)/10=0
    exact Nat.div_eq_of_lt (by omega)
  have hV6 : V.headD 0=6 := by
    simpa only [hs5,hJzero,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub] using hVhead
  obtain ⟨S,hVword,hSne,hS⟩ :
      ∃ S, V=6::S ∧ S≠[] ∧ bounded S := by
    cases hcase : V with
    | nil => exact False.elim (hVne hcase)
    | cons v S =>
      have hv6 : v=6 := by
        simpa only [hcase,List.headD_cons] using hV6
      have hSne : S≠[] := by
        simpa only [hcase,List.tail_cons] using hVtailne
      have hbound : bounded (v::S) := by simpa only [hcase] using hV
      have hS : bounded S := by
        intro x hx
        exact hbound x (List.mem_cons_of_mem v hx)
      exact ⟨S,by simpa only [hv6],hSne,hS⟩
  have hSr : exitCarry S.reverse 0=0 := by
    simpa only [h37,hVword,List.tail_cons] using hlate.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hQ36,_,_,_,_,_,_,_⟩ := h3138
  have hInputWord : aligned (5::J) 0 1=10::aligned J 0 1 := by
    simpa only [hJzero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using
      aligned_cons 5 J 0 1
  have hInputBound : bounded (10::aligned J 0 1) := by
    have ht := tail_bounded (Q 36) hQ36
    simpa only [h36,hs5,hJzero,Nat.reduceMul,Nat.reduceAdd,List.tail_cons] using ht
  have hInputJ : bounded (aligned (5::J) 0 1) := by
    simpa only [hInputWord] using hInputBound
  have hInput : bounded (aligned (5::1::N) 0 1) := by
    simpa only [hJword] using hInputJ
  have hmap36 : phase36AfterFourteen (aligned (5::1::N) 0 1)=(6::S)++[4] := by
    simpa only [hs5,hJword,hVword] using hcut36
  obtain ⟨V0,R,P,h37old,hV0,hV0ne,hV0f,hV0r,hRword,hR,h38,
    hPword,hP,h39,_⟩ := h3740
  have hsame : V0=V := (List.cons.inj (h37old.symm.trans h37)).2
  have hRactual : R=aligned (6::S) 0 0 := by
    simpa only [hsame,hVword] using hRword
  have hp6actual : P.tail.headD 0≤6 := by simpa only [h39] using hp6
  have hp3actual : P.tail.headD 0≠3 := by simpa only [h39] using hp3
  have hraw := phase34_thirty_six_one_small_following M N S R P
    hM hN hNne hInput hS hSne hR hP hmap34 hmap36 hSr hRactual hPword
    hp6actual hp3actual
  simpa only [h39] using hraw

/-- The same literal Q39 double-tail outlet, for direct use by a later
contrary-outlet theorem. No independent suffix witness is introduced. -/
theorem returning_phase35_one_second_two_following_one
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsecond : (Q 35).tail.headD 0=5)
    (hthird : (Q 35).tail.tail.headD 0=1)
    (hK10 : (Q 33).tail.tail.headD 0=10)
    (hp6 : (Q 39).tail.headD 0≤6) (hp3 : (Q 39).tail.headD 0≠3) :
    (Q 39).tail.headD 0=2 ∧ exitCarry (Q 39).tail.tail.reverse 1=1 := by
  have hp := (returning_phase35_one_small_following Q h).2
    hsecond hthird hK10 hp6 hp3
  exact ⟨hp.1,hp.2.2.2⟩

#print axioms phase34_thirty_six_one_small_following
#print axioms returning_phase35_one_small_following
#print axioms returning_phase35_one_second_two_following_one
end PhaseThirtyFiveOneFollowingPort
end UniformCapLeftTailDynamics
