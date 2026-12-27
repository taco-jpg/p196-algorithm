import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeTwoSixty

/-! Pull the actual K2 zero reverse carry back through the SAME phase49--53
words. Complete terminal16/10 equations and actual following carries remain. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeTwoSameJ PhaseFortyThreeTwoTrailingSources
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
open PhaseTwelveTwoSecondNineContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeTwoZeroCarryHeads

/-- These are necessary correlated first-cell rows. Every carry in the
physical result is the outlet of its named actual following suffix. -/
def ZeroCarryHeadRows
    (r rho x sigma j tau y ups s alpha lam : Nat) : Prop :=
  (r=0 ∧ rho=0 ∧ x=0 ∧ j=9 ∧ tau=0 ∧ y=9 ∧ s=ups ∧ lam=0) ∨
  (r=4 ∧ rho=1 ∧ x=9 ∧ sigma=0 ∧ j=8 ∧ tau=0 ∧
    y=17 ∧ s=9 ∧ lam=alpha) ∨
  (r=4 ∧ rho=1 ∧ x=9 ∧ sigma=0 ∧ j=8 ∧ tau=1 ∧
    y=18 ∧ s=10 ∧ lam=1) ∨
  (r=4 ∧ rho=1 ∧ x=9 ∧ sigma=1 ∧ j=9 ∧ tau=0 ∧
    y=9 ∧ s=ups ∧ lam=0)

private theorem phase50_zero_reverse_head_scalar
    (x sigma j tau : Nat) (hx : x≤18) (hsigma : sigma≤1)
    (htau : tau≤1) (hzero : (j+tau)/10=0)
    (hmap : j=(x+1)%10+8+(x+sigma)/10) :
    (x=0 ∧ j=9 ∧ tau=0) ∨
      (x=9 ∧ sigma=0 ∧ j=8) ∨
      (x=9 ∧ sigma=1 ∧ j=9 ∧ tau=0) := by
  have hjlt : j+tau<10 := by omega
  by_cases hx9 : x=9
  · have hq : (9+sigma)/10=sigma := by omega
    have hj : j=8+sigma := by
      simpa only [hx9,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add,hq] using hmap
    by_cases hs0 : sigma=0
    · exact Or.inr (Or.inl ⟨hx9,hs0,by omega⟩)
    · have hs1 : sigma=1 := by omega
      exact Or.inr (Or.inr ⟨hx9,hs1,by omega,by omega⟩)
  · by_cases hxsmall : x<10
    · have hm : (x+1)%10=x+1 := Nat.mod_eq_of_lt (by omega)
      have hq : (x+sigma)/10=0 := Nat.div_eq_of_lt (by omega)
      rw [hm,hq] at hmap
      exact Or.inl ⟨by omega,by omega,by omega⟩
    · have hm : (x+1)%10=x-9 := by omega
      have hq : (x+sigma)/10=1 := by omega
      rw [hm,hq] at hmap
      exact False.elim (by omega)

private theorem aligned_zero_source_head_scalar
    (r rho x : Nat) (hrho : rho≤1)
    (hzero : (r+rho)/10=0)
    (hmap : x=r%10+(r+rho)%10) (hx : x=0 ∨ x=9) :
    (r=0 ∧ rho=0 ∧ x=0) ∨ (r=4 ∧ rho=1 ∧ x=9) := by
  have hsum : r+rho<10 := by omega
  have hrm : r%10=r := Nat.mod_eq_of_lt (by omega)
  have hsm : (r+rho)%10=r+rho := Nat.mod_eq_of_lt hsum
  rw [hrm,hsm] at hmap
  rcases hx with hx0|hx9
  · exact Or.inl ⟨by omega,by omega,hx0⟩
  · exact Or.inr ⟨by omega,by omega,hx9⟩

private theorem zero_carry_joined_head_scalar
    (r rho x sigma j tau y ups s alpha lam : Nat)
    (hsigma : sigma≤1) (htau : tau≤1) (hups : ups≤1) (halpha : alpha≤1)
    (hsource : (r=0 ∧ rho=0 ∧ x=0) ∨ (r=4 ∧ rho=1 ∧ x=9))
    (htarget : (x=0 ∧ j=9 ∧ tau=0) ∨
      (x=9 ∧ sigma=0 ∧ j=8) ∨
      (x=9 ∧ sigma=1 ∧ j=9 ∧ tau=0))
    (hy : y=(j+1)%10+(j+tau)%10)
    (hs : s=(y+1)%10+(y+ups)/10)
    (hlam : lam=(s+alpha)/10) :
    ZeroCarryHeadRows r rho x sigma j tau y ups s alpha lam := by
  rcases htarget with ⟨hx0,hj9,ht0⟩|⟨hx9,hs0,hj8⟩|⟨hx9,hs1,hj9,ht0⟩
  · have hr0 : r=0 ∧ rho=0 := by
      rcases hsource with hh|hh <;> omega
    have hy9 : y=9 := by simpa only [hj9,ht0,Nat.reduceAdd,Nat.reduceMod] using hy
    have hq : (9+ups)/10=ups := by omega
    have hsups : s=ups := by
      simpa only [hy9,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add,hq] using hs
    have hl0 : lam=0 := by
      rw [hsups] at hlam
      have hq0 : (ups+alpha)/10=0 := Nat.div_eq_of_lt (by omega)
      simpa only [hq0] using hlam
    exact Or.inl ⟨hr0.1,hr0.2,hx0,hj9,ht0,hy9,hsups,hl0⟩
  · have hr4 : r=4 ∧ rho=1 := by
      rcases hsource with hh|hh <;> omega
    by_cases ht0 : tau=0
    · have hy17 : y=17 := by
        simpa only [hj8,ht0,Nat.reduceAdd,Nat.reduceMod] using hy
      have hq : (17+ups)/10=1 := by omega
      have hs9 : s=9 := by
        simpa only [hy17,Nat.reduceAdd,Nat.reduceMod,hq] using hs
      have hqa : (9+alpha)/10=alpha := by omega
      have hla : lam=alpha := by simpa only [hs9,hqa] using hlam
      exact Or.inr (Or.inl ⟨hr4.1,hr4.2,hx9,hs0,hj8,ht0,hy17,hs9,hla⟩)
    · have ht1 : tau=1 := by omega
      have hy18 : y=18 := by
        simpa only [hj8,ht1,Nat.reduceAdd,Nat.reduceMod] using hy
      have hq : (18+ups)/10=1 := by omega
      have hs10 : s=10 := by
        simpa only [hy18,Nat.reduceAdd,Nat.reduceMod,hq] using hs
      have hqa : (10+alpha)/10=1 := by omega
      have hl1 : lam=1 := by simpa only [hs10,hqa] using hlam
      exact Or.inr (Or.inr (Or.inl ⟨hr4.1,hr4.2,hx9,hs0,hj8,ht1,hy18,hs10,hl1⟩))
  · have hr4 : r=4 ∧ rho=1 := by
      rcases hsource with hh|hh <;> omega
    have hy9 : y=9 := by simpa only [hj9,ht0,Nat.reduceAdd,Nat.reduceMod] using hy
    have hq : (9+ups)/10=ups := by omega
    have hsups : s=ups := by
      simpa only [hy9,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add,hq] using hs
    have hl0 : lam=0 := by
      rw [hsups] at hlam
      have hq0 : (ups+alpha)/10=0 := Nat.div_eq_of_lt (by omega)
      simpa only [hq0] using hlam
    exact Or.inr (Or.inr (Or.inr
      ⟨hr4.1,hr4.2,hx9,hs1,hj9,ht0,hy9,hsups,hl0⟩))

/-- Actual heads and actual suffix outlets, with both original complete
maps and both aligned words retained. No suffix is assumed nonempty. -/
abbrev ZeroCarryFirstWords (R X J Y S : List Nat) : Prop :=
  X=N152CarrySeparation.NeutralRunInverse.aligned R 0 0 ∧
  Y=N152CarrySeparation.NeutralRunInverse.aligned J 1 1 ∧
  exitCarry R.reverse 0=0 ∧ exitCarry J.reverse 1=0 ∧
  twoFiftyResidual X=J++[16] ∧ twoFiftyTwoResidual Y 0=S++[10] ∧
  ∃ (r x j y s : Nat) (A B C D E : List Nat),
    R=r::A ∧ X=x::B ∧ J=j::C ∧ Y=y::D ∧ S=s::E ∧
    bounded A ∧ bounded B ∧ bounded C ∧ bounded D ∧ bounded E ∧
    exitCarry A.reverse 0≤1 ∧ exitCarry B.reverse 0≤1 ∧
    exitCarry C.reverse 1≤1 ∧ exitCarry D.reverse 1≤1 ∧
    exitCarry E.reverse 1≤1 ∧
    ZeroCarryHeadRows r (exitCarry A.reverse 0) x (exitCarry B.reverse 0)
      j (exitCarry C.reverse 1) y (exitCarry D.reverse 1)
      s (exitCarry E.reverse 1) (exitCarry S.reverse 1)

/-- Pull the zero reverse carry through both complete maps and the
two original aligned words. The following suffixes may initially be empty. -/
theorem phase50_zero_carry_first_sources
    (R X J Y S : List Nat)
    (hR : bounded R) (hX : bounded X) (hJ : bounded J)
    (hY : bounded Y) (hS : bounded S)
    (hRne : R≠[]) (hXne : X≠[]) (hJne : J≠[]) (hYne : Y≠[]) (hSne : S≠[])
    (hRr : exitCarry R.reverse 0=0) (hJr : exitCarry J.reverse 1=0)
    (hXmap : X=N152CarrySeparation.NeutralRunInverse.aligned R 0 0)
    (hYmap : Y=N152CarrySeparation.NeutralRunInverse.aligned J 1 1)
    (hmap50 : twoFiftyResidual X=J++[16])
    (hmap52 : twoFiftyTwoResidual Y 0=S++[10]) :
    ZeroCarryFirstWords R X J Y S := by
  obtain ⟨r,A,hRcons⟩ := List.exists_cons_of_ne_nil hRne
  obtain ⟨x,B,hXcons⟩ := List.exists_cons_of_ne_nil hXne
  obtain ⟨j,C,hJcons⟩ := List.exists_cons_of_ne_nil hJne
  obtain ⟨y,D,hYcons⟩ := List.exists_cons_of_ne_nil hYne
  obtain ⟨s,E,hScons⟩ := List.exists_cons_of_ne_nil hSne
  have hA : bounded A := by
    intro a ha
    apply hR a
    rw [hRcons]
    exact List.mem_cons_of_mem r ha
  have hB : bounded B := by
    intro a ha
    apply hX a
    rw [hXcons]
    exact List.mem_cons_of_mem x ha
  have hC : bounded C := by
    intro a ha
    apply hJ a
    rw [hJcons]
    exact List.mem_cons_of_mem j ha
  have hD : bounded D := by
    intro a ha
    apply hY a
    rw [hYcons]
    exact List.mem_cons_of_mem y ha
  have hE : bounded E := by
    intro a ha
    apply hS a
    rw [hScons]
    exact List.mem_cons_of_mem s ha
  have hx : x≤18 := hX x (by rw [hXcons]; simp)
  have hrho : exitCarry A.reverse 0≤1 := exit_bound A.reverse 0 (by decide)
    (fun a ha => hA a (List.mem_reverse.mp ha))
  have hsigma : exitCarry B.reverse 0≤1 := exit_bound B.reverse 0 (by decide)
    (fun a ha => hB a (List.mem_reverse.mp ha))
  have htau : exitCarry C.reverse 1≤1 := exit_bound C.reverse 1 (by decide)
    (fun a ha => hC a (List.mem_reverse.mp ha))
  have hups : exitCarry D.reverse 1≤1 := exit_bound D.reverse 1 (by decide)
    (fun a ha => hD a (List.mem_reverse.mp ha))
  have halpha : exitCarry E.reverse 1≤1 := exit_bound E.reverse 1 (by decide)
    (fun a ha => hE a (List.mem_reverse.mp ha))
  have hRzero : (r+exitCarry A.reverse 0)/10=0 := by
    have hh := hRr
    rw [hRcons] at hh
    simpa only [List.reverse_cons,exit_append,exitCarry] using hh
  have hJzero : (j+exitCarry C.reverse 1)/10=0 := by
    have hh := hJr
    rw [hJcons] at hh
    simpa only [List.reverse_cons,exit_append,exitCarry] using hh
  have hXhead : x=r%10+(r+exitCarry A.reverse 0)%10 := by
    have hh := congrArg (fun T : List Nat => T.headD 0) hXmap
    rw [hXcons,hRcons] at hh
    simpa only [aligned_cons,List.headD_cons,Nat.add_zero] using hh
  have hJhead : j=(x+1)%10+8+(x+exitCarry B.reverse 0)/10 := by
    have hh := congrArg (fun T : List Nat => T.headD 0) hmap50
    rw [hXcons,hJcons] at hh
    simpa only [twoFiftyResidual,digits,List.cons_append,List.zipWith_cons_cons,
      List.headD_cons,List.reverse_cons,exit_append,exitCarry,Nat.add_assoc] using hh.symm
  have hYhead : y=(j+1)%10+(j+exitCarry C.reverse 1)%10 := by
    have hh := congrArg (fun T : List Nat => T.headD 0) hYmap
    rw [hYcons,hJcons] at hh
    simpa only [aligned_cons,List.headD_cons] using hh
  have hShead : s=(y+1)%10+(y+exitCarry D.reverse 1)/10 := by
    have hh := congrArg (fun T : List Nat => T.headD 0) hmap52
    rw [hYcons,hScons] at hh
    simpa only [twoFiftyTwoResidual,digits,List.cons_append,List.zipWith_cons_cons,
      List.headD_cons,List.reverse_cons,exit_append,exitCarry,Nat.zero_add] using hh.symm
  have hlam : exitCarry S.reverse 1=(s+exitCarry E.reverse 1)/10 := by
    rw [hScons]
    simp only [List.reverse_cons,exit_append,exitCarry]
  have htarget := phase50_zero_reverse_head_scalar
    x (exitCarry B.reverse 0) j (exitCarry C.reverse 1) hx hsigma htau hJzero hJhead
  have hxset : x=0 ∨ x=9 := by
    rcases htarget with hh|hh|hh
    · exact Or.inl hh.1
    · exact Or.inr hh.1
    · exact Or.inr hh.1
  have hsource := aligned_zero_source_head_scalar
    r (exitCarry A.reverse 0) x hrho hRzero hXhead hxset
  have hrows := zero_carry_joined_head_scalar
    r (exitCarry A.reverse 0) x (exitCarry B.reverse 0)
    j (exitCarry C.reverse 1) y (exitCarry D.reverse 1)
    s (exitCarry E.reverse 1) (exitCarry S.reverse 1)
    hsigma htau hups halpha hsource htarget hYhead hShead hlam
  exact ⟨hXmap,hYmap,hRr,hJr,hmap50,hmap52,
    r,x,j,y,s,A,B,C,D,E,hRcons,hXcons,hJcons,hYcons,hScons,
    hA,hB,hC,hD,hE,hrho,hsigma,htau,hups,halpha,hrows⟩

abbrev TwoZeroCarryHeadsTrace (Q : Nat → List Nat) : Prop :=
  ∃ R X J Y S : List Nat,
    Q 49=7::9::R ∧ Q 50=15::18::X ∧ Q 51=7::15::J ∧
    Q 52=15::10::Y ∧ Q 53=9::7::S ∧
    ZeroCarryFirstWords R X J Y S

/-- The given zero carry is identified through the actual Q51 equality.
The complete old same-word witness is returned unchanged. -/
theorem two_zero_carry_same_head_sources
    (Q : Nat → List Nat) (hwords : TwoSameJWords Q)
    (hpzero : exitCarry (Q 51).tail.tail.reverse 1=0) :
    TwoSameJWords Q ∧ TwoZeroCarryHeadsTrace Q := by
  have hkeep := hwords
  obtain ⟨p,R,X,J,Y,S,h49,h50,h51,h52,h53,
    hR,hRne,hX,hXne,hJ,hJne,hY,hYne,hS,hSne,
    hRf,hRr,hJf,hpdef,hp,hSr,hXmap,hYmap,
    hXlen,hJlen,hYlen,hSlen,hmap50,hdeep50,hmap52,hdeep52,
    hrows50,hrows52⟩ := hwords
  have hJzero : exitCarry J.reverse 1=0 := by
    simpa only [h51,List.tail_cons] using hpzero
  have hp0 : p=0 := hpdef.trans hJzero
  have hmap : twoFiftyTwoResidual Y 0=S++[10] := by
    simpa only [hp0] using hdeep52
  have hnew := phase50_zero_carry_first_sources R X J Y S
    hR hX hJ hY hS hRne hXne hJne hYne hSne
    hRr hJzero hXmap hYmap hdeep50 hmap
  have h52zero : Q 52=15::10::Y := by simpa only [hp0,Nat.add_zero] using h52
  have h53zero : Q 53=9::7::S := by simpa only [hp0,Nat.add_zero] using h53
  exact ⟨hkeep,R,X,J,Y,S,h49,h50,h51,h52zero,h53zero,hnew⟩

/-- Consume the existing phase56--60 result on the same Q and retain
both complete input witnesses before the new first-cell restriction. -/
theorem two_sixty_same_head_sources
    (Q : Nat → List Nat) (hsame : TwoSameJWords Q) (hsixty : TwoSixtyWords Q) :
    TwoSameJWords Q ∧ TwoSixtyWords Q ∧ TwoZeroCarryHeadsTrace Q := by
  have hkeep := hsixty
  obtain ⟨p,S,V,A,B,h53,hpdef,hp,hS,hSne,hSf,hs,hVword,hV,hVne,hVlen,
    hAword,hA,hAne,hAlen,h54,h55,hB,hBne,hBlen,hAf,hBf,ht,hmap54,h56,
    hp0,hrows,hzero,hq,hv,hw⟩ := hsixty
  have hnew := two_zero_carry_same_head_sources Q hsame hzero
  exact ⟨hnew.1,hkeep,hnew.2⟩

/-- Preserve the complete original K2 phase56--60 producer, then append
the same-word first-cell restriction. No new physical premise is added. -/
theorem returning_phase43_two_zero_carry_heads
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk2 : (Q 43).tail.headD 0=2) :
    TwoSameJTrace Q ∧ TwoTrailingTrace Q ∧
      FiftyFourFiftyFiveTrace Q ∧ TwoFiftyFiveWords Q ∧
      FiftySixSixtyTrace Q ∧ FiftySixSixtyHeadRows Q ∧ TwoSixtyWords Q ∧
      TwoZeroCarryHeadsTrace Q := by
  have hprior := returning_phase43_two_sixty Q h hsix hp hk2
  have hnew := two_sixty_same_head_sources Q hprior.1.2 hprior.2.2.2.2.2.2
  exact ⟨hprior.1,hprior.2.1,hprior.2.2.1,hprior.2.2.2.1,
    hprior.2.2.2.2.1,hprior.2.2.2.2.2.1,hprior.2.2.2.2.2.2,hnew.2.2⟩

/-- Retain the original terminal2/second9 continuation and every existing
K2 predicate before the new actual first-cell restriction. -/
theorem returning_phase12_two_second9_two_zero_carry_heads
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk2 : (Q 43).tail.headD 0=2) :
    SecondNineContinuationTrace Q ∧ TwoSameJTrace Q ∧ TwoTrailingTrace Q ∧
      FiftyFourFiftyFiveTrace Q ∧ TwoFiftyFiveWords Q ∧
      FiftySixSixtyTrace Q ∧ FiftySixSixtyHeadRows Q ∧ TwoSixtyWords Q ∧
      TwoZeroCarryHeadsTrace Q := by
  have hprior := returning_phase12_two_second9_two_sixty Q h P hrow12 h9 hk2
  have hnew := two_sixty_same_head_sources Q hprior.2.1.2 hprior.2.2.2.2.2.2.2
  exact ⟨hprior.1,hprior.2.1,hprior.2.2.1,hprior.2.2.2.1,hprior.2.2.2.2.1,
    hprior.2.2.2.2.2.1,hprior.2.2.2.2.2.2.1,hprior.2.2.2.2.2.2.2,hnew.2.2⟩

#print axioms phase50_zero_carry_first_sources
#print axioms two_zero_carry_same_head_sources
#print axioms two_sixty_same_head_sources
#print axioms returning_phase43_two_zero_carry_heads
#print axioms returning_phase12_two_second9_two_zero_carry_heads
end PhaseFortyThreeTwoZeroCarryHeads
end UniformCapLeftTailDynamics
