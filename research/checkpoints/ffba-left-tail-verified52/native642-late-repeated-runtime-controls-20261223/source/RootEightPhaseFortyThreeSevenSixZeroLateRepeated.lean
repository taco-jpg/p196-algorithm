import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSixZeroLateHeads
import Lean.PrivateName

/-! The complete phase52/54/56/58 maps distinguish the actual heads10/12.
All true inlets and terminal coefficients remain explicit. The generic
endpoints do not assume a second6 or low0 construction of the source F.
This source has not been compiled. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenSevenEarlier
open PhaseFortyThreeSevenSevenOpeningRows PhaseFortyThreeSevenEvenOpening
open PhaseFortyThreeSevenSixRefined PhaseFortyThreeSevenSixReverseZero
open PhaseFortyThreeSevenSevenSameJ PhaseFortyThreeSevenSevenSixtySources
open PhaseFortyThreeSevenSevenSixtyRefined PhaseFortyThreeSevenSixZeroLeading
open PhaseFortyThreeSevenSixZeroLateHeads
open PhaseFortyThreeThreeLater PhaseFortyThreeThreeSameJ
open PhaseFortyThreeThreeFiveFollowing PhaseFortyThreeThreeSixtySources
open PhaseFortyThreeSevenPhaseFortyTwoLower PhaseTwelveTwoSecondNineContinuation
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "ffba_six_late_repeated_peel_two" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeLater
    `UniformCapLeftTailDynamics.PhaseFortyThreeThreeLater.peel_two_before_terminal))

namespace PhaseFortyThreeSevenSixZeroLateRepeated

macro "ffba_six_late_repeated_five_row" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSixZeroLateHeads
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenSixZeroLateHeads.sixty_five_row))

macro "ffba_six_late_repeated_phase56_port" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSixZeroLateHeads
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenSixZeroLateHeads.phase56_three_following_port))

private def cutWord (A : List Nat) (low high pad head : Nat) : List Nat :=
  List.zipWith (·+·) (digits A low++[pad])
    (head::(digits A.reverse high).reverse)

private theorem cutWord_cons (a : Nat) (A : List Nat)
    (low high pad head : Nat) :
    cutWord (a::A) low high pad head =
      ((a+low)%10+head)::cutWord A ((a+low)/10) high pad
        ((a+exitCarry A.reverse high)%10) := by
  unfold cutWord
  rw [ffba_seven_six_zero_reverse_digits_cons a A high]
  simp only [digits,List.cons_append,List.zipWith_cons_cons]

private theorem cutWord_length (A : List Nat) (low high pad head : Nat) :
    (cutWord A low high pad head).length=A.length+1 := by
  simp only [cutWord,List.length_zipWith,List.length_append,
    List.length_cons,List.length_nil,digits_length,List.length_reverse,
    Nat.reduceAdd,Nat.min_self]

private theorem lower_from_reverse (a r : Nat) (hr : r≤1)
    (hq : (a+r)/10=1) : 9≤a := by omega

/-- The exact phase58 second-cell cut retains terminal10. -/
private theorem phase58_seventeen_cut
    (b : Nat) (W Z : List Nat) (hBW : bounded (b::W)) (hZ : bounded Z)
    (hmap : phase58Prefix (17::b::W)=Z++[10])
    (hport : exitCarry Z.tail.reverse 1=1) :
    ∃ K : List Nat,
      Z=14::((b+1)%10+7+exitCarry (b::W).reverse 1)::K ∧ bounded K ∧
      cutWord W ((b+1)/10) 1 (4+exitCarry W ((b+1)/10))
        ((b+exitCarry W.reverse 1)%10)=K++[10] ∧
      ((b+1)%10+7+exitCarry (b::W).reverse 1+
        exitCarry K.reverse 1)/10=1 := by
  have hr : exitCarry (b::W).reverse 1≤1 :=
    exit_bound (b::W).reverse 1 (by decide)
      (fun x hx => hBW x (List.mem_reverse.mp hx))
  have hwhole : exitCarry (17::b::W).reverse 1=1 := by
    rw [List.reverse_cons,exit_append]
    change (17+exitCarry (b::W).reverse 1)/10=1
    omega
  have hmod : (17+exitCarry (b::W).reverse 1)%10=
      7+exitCarry (b::W).reverse 1 := by omega
  have hfactor : phase58Prefix (17::b::W)=
      14::((b+1)%10+7+exitCarry (b::W).reverse 1)::
        cutWord W ((b+1)/10) 1 (4+exitCarry W ((b+1)/10))
          ((b+exitCarry W.reverse 1)%10) := by
    change cutWord (17::b::W) 1 1 (4+exitCarry (17::b::W) 1)
      (5+exitCarry (17::b::W).reverse 1)=_
    rw [hwhole,cutWord_cons,cutWord_cons]
    simp only [exitCarry,hmod,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_assoc]
  have hlen : 1≤(cutWord W ((b+1)/10) 1
      (4+exitCarry W ((b+1)/10))
      ((b+exitCarry W.reverse 1)%10)).length := by
    rw [cutWord_length]
    omega
  obtain ⟨K,hZword,hcut⟩ := ffba_six_late_repeated_peel_two 14
    ((b+1)%10+7+exitCarry (b::W).reverse 1) 10 _ Z hlen
      (hfactor.symm.trans hmap)
  have hK : bounded K := by
    intro x hx
    apply hZ x
    rw [hZword]
    exact List.mem_cons_of_mem 14 (List.mem_cons_of_mem _ hx)
  have hq : ((b+1)%10+7+exitCarry (b::W).reverse 1+
      exitCarry K.reverse 1)/10=1 := by
    simpa only [hZword,List.tail_cons,List.reverse_cons,exit_append,
      exitCarry] using hport
  exact ⟨K,hZword,hK,hcut,hq⟩

/-- The empty source is excluded by its actual final coefficient6.
For a nonempty small source, the same target's first cell is at most7. -/
private theorem phase58_one_small_suffix_impossible
    (W K : List Nat) (hW : bounded W) (hK : bounded K)
    (hsmall : W.headD 0≤6)
    (hcut : cutWord W 0 1 (4+exitCarry W 0)
      (1+exitCarry W.reverse 1)=K++[10])
    (hKr : exitCarry K.reverse 1=1) : False := by
  cases W with
  | nil =>
    have hh := congrArg (fun A : List Nat => A.reverse.headD 0) hcut
    have hbad : (6 : Nat)=10 := by
      simpa only [cutWord,digits,exitCarry,List.reverse_nil,List.nil_append,
        List.zipWith_cons_cons,List.zipWith_nil_left,List.reverse_append,
        List.reverse_cons,List.cons_append,List.headD_cons,
        Nat.reduceAdd] using hh
    omega
  | cons w V =>
    have hV : bounded V := fun x hx => hW x (List.mem_cons_of_mem w hx)
    have he : exitCarry V.reverse 1≤1 := exit_bound V.reverse 1 (by decide)
      (fun x hx => hV x (List.mem_reverse.mp hx))
    have hw : w≤6 := by simpa only [List.headD_cons] using hsmall
    have hWr : exitCarry (w::V).reverse 1=0 := by
      rw [List.reverse_cons,exit_append]
      change (w+exitCarry V.reverse 1)/10=0
      omega
    have hmod : w%10=w := Nat.mod_eq_of_lt (by omega)
    have hhead := congrArg (fun A : List Nat => A.headD 0) hcut
    rw [cutWord_cons] at hhead
    simp only [hWr,hmod,Nat.add_zero,List.headD_cons] at hhead
    cases K with
    | nil =>
      have hbad : w+1=10 := by
        simpa only [List.nil_append,List.headD_cons] using hhead
      omega
    | cons k P =>
      have hk : w+1=k := by
        simpa only [List.cons_append,List.headD_cons] using hhead
      have hP : bounded P := fun x hx => hK x (List.mem_cons_of_mem k hx)
      have hp : exitCarry P.reverse 1≤1 := exit_bound P.reverse 1 (by decide)
        (fun x hx => hP x (List.mem_reverse.mp hx))
      have hq : (k+exitCarry P.reverse 1)/10=1 := by
        simpa only [List.reverse_cons,exit_append,exitCarry] using hKr
      omega

/-- The phase58 target following outlet excludes a source second9. -/
theorem phase58_eight_nine_impossible
    (H W Z : List Nat) (hH : bounded H) (hW : bounded W) (hZ : bounded Z)
    (hHr : exitCarry H.reverse 1=1)
    (hWdef : W=aligned (8::9::H) 0 1)
    (h58 : phase58Prefix W=Z++[10])
    (hZr : exitCarry Z.tail.reverse 1=1) : False := by
  have h9 : exitCarry (9::H).reverse 1=1 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hHr,Nat.reduceAdd,
      Nat.reduceDiv]
  let V := aligned H 0 1
  have hWword : W=17::9::V := by
    simpa only [aligned_cons,h9,hHr,V,Nat.reduceAdd,Nat.reduceMod,
      Nat.reduceDiv] using hWdef
  have h9V : bounded (9::V) := by
    intro x hx
    apply hW x
    rw [hWword]
    exact List.mem_cons_of_mem 17 hx
  obtain ⟨K,hword,hK,hcut,hq⟩ := phase58_seventeen_cut 9 V Z h9V hZ
    (by simpa only [hWword] using h58) hZr
  have hr : exitCarry (9::V).reverse 1≤1 :=
    exit_bound (9::V).reverse 1 (by decide)
      (fun x hx => h9V x (List.mem_reverse.mp hx))
  have hk : exitCarry K.reverse 1≤1 := exit_bound K.reverse 1 (by decide)
    (fun x hx => hK x (List.mem_reverse.mp hx))
  simp only [Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] at hq
  omega

/-- At source second10, the actual next source cell is at least13.
The result uses the full phase58 equation and handles H=[] explicitly. -/
theorem phase58_eight_ten_large_tail
    (H W Z : List Nat) (hH : bounded H) (hW : bounded W) (hZ : bounded Z)
    (hWdef : W=aligned (8::10::H) 0 1)
    (h58 : phase58Prefix W=Z++[10])
    (hZr : exitCarry Z.tail.reverse 1=1) : 13≤H.headD 0 := by
  by_cases hnot : 13≤H.headD 0
  · exact hnot
  · exfalso
    have hsmall : H.headD 0≤12 := by omega
    have hr : exitCarry H.reverse 1≤1 := exit_bound H.reverse 1 (by decide)
      (fun x hx => hH x (List.mem_reverse.mp hx))
    have h10 : exitCarry (10::H).reverse 1=1 := by
      rw [List.reverse_cons,exit_append]
      change (10+exitCarry H.reverse 1)/10=1
      omega
    have hmod : (10+exitCarry H.reverse 1)%10=exitCarry H.reverse 1 := by omega
    let V := aligned H 1 1
    have hWword : W=17::exitCarry H.reverse 1::V := by
      simpa only [aligned_cons,h10,hmod,V,Nat.reduceAdd,Nat.reduceMod,
        Nat.reduceDiv,Nat.zero_add] using hWdef
    have hRV : bounded (exitCarry H.reverse 1::V) := by
      intro x hx
      apply hW x
      rw [hWword]
      exact List.mem_cons_of_mem 17 hx
    have hV : bounded V := fun x hx =>
      hRV x (List.mem_cons_of_mem (exitCarry H.reverse 1) hx)
    have hv : exitCarry V.reverse 1≤1 := exit_bound V.reverse 1 (by decide)
      (fun x hx => hV x (List.mem_reverse.mp hx))
    have hRVr : exitCarry (exitCarry H.reverse 1::V).reverse 1=0 := by
      rw [List.reverse_cons,exit_append]
      change (exitCarry H.reverse 1+exitCarry V.reverse 1)/10=0
      omega
    obtain ⟨K,hword,hK,hcut,hq⟩ := phase58_seventeen_cut
      (exitCarry H.reverse 1) V Z hRV hZ
      (by simpa only [hWword] using h58) hZr
    rw [hRVr] at hq
    have hk : exitCarry K.reverse 1≤1 := exit_bound K.reverse 1 (by decide)
      (fun x hx => hK x (List.mem_reverse.mp hx))
    have hrset : exitCarry H.reverse 1=0 ∨ exitCarry H.reverse 1=1 := by omega
    rcases hrset with hr0 | hr1
    · simp only [hr0,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at hq
      omega
    · have hKr : exitCarry K.reverse 1=1 := by
        simp only [hr1,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at hq
        omega
      have hcut' : cutWord V 0 1 (4+exitCarry V 0)
          (1+exitCarry V.reverse 1)=K++[10] := by
        have hvm : (1+exitCarry V.reverse 1)%10=1+exitCarry V.reverse 1 := by omega
        simpa only [hr1,Nat.reduceAdd,Nat.reduceDiv,hvm] using hcut
      have hVsmall : V.headD 0≤6 := by
        cases H with
        | nil => change (0 : Nat)≤6; decide
        | cons h P =>
          have hP : bounded P := fun x hx => hH x (List.mem_cons_of_mem h hx)
          have hp : exitCarry P.reverse 1≤1 := exit_bound P.reverse 1 (by decide)
            (fun x hx => hP x (List.mem_reverse.mp hx))
          have hh : h≤12 := by simpa only [List.headD_cons] using hsmall
          have hq' : (h+exitCarry P.reverse 1)/10=1 := by
            simpa only [List.reverse_cons,exit_append,exitCarry] using hr1
          have hb : (h+1)%10+(h+exitCarry P.reverse 1)%10≤6 := by omega
          simpa only [V,aligned_cons,List.headD_cons] using hb
      exact phase58_one_small_suffix_impossible V K hV hK hVsmall hcut' hKr

private theorem phase54_eleven_small_factor
    (v c : Nat) (C : List Nat) (hv : v≤5) (hC : bounded (c::C)) :
    phase54Prefix (11::v::c::C)=
      11::(v+2)::(c%10+v+exitCarry (c::C).reverse 0)::
        cutWord C (c/10) 0 (2+exitCarry C (c/10))
          ((c+exitCarry C.reverse 0)%10) := by
  have hr : exitCarry (c::C).reverse 0≤1 :=
    exit_bound (c::C).reverse 0 (by decide)
      (fun x hx => hC x (List.mem_reverse.mp hx))
  have hvr : exitCarry (v::c::C).reverse 0=0 := by
    rw [List.reverse_cons,exit_append]
    change (v+exitCarry (c::C).reverse 0)/10=0
    omega
  have hwhole : exitCarry (11::v::c::C).reverse 0=1 := by
    rw [List.reverse_cons,exit_append]
    change (11+exitCarry (v::c::C).reverse 0)/10=1
    simp only [hvr,Nat.reduceAdd,Nat.reduceDiv]
  have hq : (v+1)/10=0 := by omega
  have hm : (v+1)%10=v+1 := by omega
  have hm' : (v+exitCarry (c::C).reverse 0)%10=
      v+exitCarry (c::C).reverse 0 := by omega
  change cutWord (11::v::c::C) 1 0 (2+exitCarry (11::v::c::C) 1)
    (8+exitCarry (11::v::c::C).reverse 0)=_
  rw [hwhole,cutWord_cons,cutWord_cons,cutWord_cons]
  simp only [hvr,hq,hm,hm',exitCarry,Nat.reduceAdd,Nat.reduceDiv,
    Nat.reduceMod,Nat.add_zero,Nat.add_assoc]

private theorem phase56_three_factor
    (k : Nat) (X : List Nat) (hK : bounded (k::X)) :
    phase56Prefix (3::k::X)=
      8::(k%10+3+exitCarry (k::X).reverse 0)::
        cutWord X (k/10) 0 (8+exitCarry X (k/10))
          ((k+exitCarry X.reverse 0)%10) := by
  have hr : exitCarry (k::X).reverse 0≤1 :=
    exit_bound (k::X).reverse 0 (by decide)
      (fun x hx => hK x (List.mem_reverse.mp hx))
  have hwhole : exitCarry (3::k::X).reverse 0=0 := by
    rw [List.reverse_cons,exit_append]
    change (3+exitCarry (k::X).reverse 0)/10=0
    omega
  have hm : (3+exitCarry (k::X).reverse 0)%10=
      3+exitCarry (k::X).reverse 0 := by omega
  change cutWord (3::k::X) 1 0 (8+exitCarry (3::k::X) 1)
    (4+exitCarry (3::k::X).reverse 0)=_
  rw [hwhole,cutWord_cons,cutWord_cons]
  simp only [hm,exitCarry,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
    Nat.add_zero,Nat.add_assoc]

private theorem selected_tail_nil_impossible
    (n : Nat) (V B Z : List Nat) (hn : n=10 ∨ n=12)
    (hVdef : V=aligned [n] 0 1)
    (h54 : phase54Prefix (11::V)=11::B)
    (h56 : phase56Prefix (3::aligned B 1 0)=Z++[16]) : False := by
  have hright : (Z++[16]).reverse.headD 0=16 := by
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,List.headD_cons]
  rcases hn with rfl | rfl
  · have hV : V=[1] := hVdef
    rw [hV] at h54
    change 11::[3,3]=11::B at h54
    have hB : B=[3,3] := (List.cons.inj h54).2.symm
    rw [hB] at h56
    have hh := congrArg (fun A : List Nat => A.reverse.headD 0) h56
    have hleft : (phase56Prefix (3::aligned [3,3] 1 0)).reverse.headD 0=14 := rfl
    have hbad : (14 : Nat)=16 := hleft.symm.trans (hh.trans hright)
    omega
  · have hV : V=[5] := hVdef
    rw [hV] at h54
    change 11::[7,7]=11::B at h54
    have hB : B=[7,7] := (List.cons.inj h54).2.symm
    rw [hB] at h56
    have hh := congrArg (fun A : List Nat => A.reverse.headD 0) h56
    have hleft : (phase56Prefix (3::aligned [7,7] 1 0)).reverse.headD 0=13 := rfl
    have hbad : (13 : Nat)=16 := hleft.symm.trans (hh.trans hright)
    omega

private theorem selected_chain_scalar (n z b p k e q : Nat)
    (hn : n=10 ∨ n=12) (hz : z≤1) (hp : p≤1) (he : e≤1)
    (hb : b=2*(n-10)+z+2) (hk : k=2*b+1+p)
    (hq : q=k%10+3+(k+e)/10) (hqlo : 9≤q) (hq9 : q≠9) :
    z=1 ∧ ((n=10 ∧ b=3 ∧ (k=7 ∨ k=8)) ∨
      (n=12 ∧ b=7 ∧ k=16 ∧ p=1)) := by
  rcases hn with rfl | rfl
  · simp only [Nat.reduceSub,Nat.reduceMul,Nat.zero_add] at hb
    have hz1 : z=1 := by omega
    refine ⟨hz1,Or.inl ⟨rfl,?_,?_⟩⟩ <;> omega
  · simp only [Nat.reduceSub,Nat.reduceMul] at hb
    have hz1 : z=1 := by omega
    refine ⟨hz1,Or.inr ⟨rfl,?_,?_,?_⟩⟩ <;> omega

private theorem twelve_phase56_small_scalar (d p x e t h : Nat)
    (hd : d≤11) (hp : p≤1) (ht : t≤1) (hq : (d+p)/10=1)
    (hx : x=d%10+(d+p)%10) (he : e=(x+t)/10)
    (hh : h=(x+1)%10+(16+e)%10) : h≤10 := by
  have hdset : d=9 ∨ d=10 ∨ d=11 := by omega
  have hpcases : p=0 ∨ p=1 := by omega
  have htcases : t=0 ∨ t=1 := by omega
  rcases hdset with rfl | rfl | rfl
  all_goals rcases hpcases with rfl | rfl
  all_goals rcases htcases with rfl | rfl
  all_goals
    simp only [Nat.reduceAdd,Nat.reduceMod] at hx
    subst x
    simp only [Nat.reduceAdd,Nat.reduceDiv] at he
    subst e
    simp only [Nat.reduceAdd,Nat.reduceMod] at hh
    subst h
    simp_all

private theorem ten_repeated_scalar (a w c d p x e t h : Nat)
    (ha : a≤10) (hw : w≤1) (hq : (a+w)/10=1)
    (hc : c=(a+1)%10+(a+w)%10) (hd : d=c+1)
    (hp : p≤1) (ht : t≤1) (hx : x=d%10+(d+p)%10)
    (he : e=(x+t)/10) (hh : h=x%10+(7+e)%10) (hhlo : 13≤h) :
    a=10 ∧ w=1 := by
  have hc2 : c≤2 := by
    clear hd hp ht hx he hh hhlo d p x e t h
    have hacases : a=9 ∨ a=10 := by omega
    have hwcases : w=0 ∨ w=1 := by omega
    rcases hacases with rfl | rfl
    all_goals rcases hwcases with rfl | rfl
    all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hq hc
    all_goals omega
  have hd3 : d≤3 := by omega
  have hx7 : x≤7 := by omega
  have he0 : e=0 := by omega
  constructor <;> omega

private theorem selected_alignment_scalar (n z : Nat)
    (hn : n=10 ∨ n=12) (hz : z≤1) :
    n/10=1 ∧ n%10+(n+z)%10=2*(n-10)+z ∧
      2*(n-10)+z≤5 ∧ 2*(n-10)+z+2≤7 := by
  rcases hn with rfl | rfl
  all_goals exact ⟨by omega,by omega,by omega,by omega⟩

private theorem small_aligned_scalar (b p : Nat) (hb : b≤7) (hp : p≤1) :
    (b+1)/10=0 ∧ (b+1)%10=b+1 ∧ (b+p)%10=b+p ∧
      b+1+(b+p)=2*b+1+p := by
  exact ⟨by omega,by omega,by omega,by omega⟩

private theorem nine_reverse_one (r : Nat) (hr : r≤1)
    (hq : (9+r)/10=1) : r=1 := by omega

private theorem selected_middle_scalar (n a w c v s r d p b k e q : Nat)
    (hn : n=10 ∨ n=12) (ha : a≤n) (hw : w≤1)
    (hA : (a+w)/10=1) (hc : c=(a+1)%10+(a+w)%10)
    (hv : v=2*(n-10)+1) (hs : s≤1) (hr : r=(c+s)/10)
    (hd : d=c%10+v+r) (hp : p≤1) (hb : b=v+2)
    (hk : k=2*b+1+p) (he : e≤1)
    (hq : q=k%10+3+(k+e)/10) (hqlo : 9≤q) (hq9 : q≠9)
    (hpzero : d≤3 → p=0) :
    r=0 ∧ d=c+v ∧ q=10 ∧
      ((n=10 ∧ c≤2 ∧ d≤3 ∧ p=0 ∧ k=7) ∨
        (n=12 ∧ c≤6 ∧ d≤11 ∧ p=1 ∧ k=16)) := by
  rcases hn with rfl | rfl
  · have hc2 : c≤2 := by omega
    have hv1 : v=1 := by omega
    have hr0 : r=0 := by omega
    have hd' : d=c+v := by omega
    have hd3 : d≤3 := by omega
    have hp0 := hpzero hd3
    refine ⟨hr0,hd',?_,Or.inl ⟨rfl,hc2,hd3,hp0,?_⟩⟩ <;> omega
  · have hc6 : c≤6 := by omega
    have hv5 : v=5 := by omega
    have hr0 : r=0 := by omega
    have hd' : d=c+v := by omega
    have hd11 : d≤11 := by omega
    refine ⟨hr0,hd',?_,Or.inr ⟨rfl,hc6,hd11,?_,?_⟩⟩ <;> omega

private theorem small_reverse_zero (d p : Nat) (hd : d≤3) (hp : p≤1) :
    (d+p)/10=0 := by omega

private theorem incompatible_bounds (h : Nat) (hlo : 13≤h) (hhi : h≤10) :
    False := by omega

/-- The two complete later maps use the same words. No source alignment
definition is assumed beyond the actual phase54 input. -/
theorem phase54_fiftyeight_ten_twelve_preimage
    (n : Nat) (A V B Z W R : List Nat)
    (hn : n=10 ∨ n=12) (hA : bounded A) (hAhead : A.headD 0≤n)
    (hV : bounded V) (hB : bounded B) (hI : bounded (aligned B 1 0))
    (hZ : bounded Z) (hW : bounded W) (hR : bounded R)
    (hVdef : V=aligned (n::A) 0 1)
    (h54 : phase54Prefix (11::V)=11::B)
    (h56 : phase56Prefix (3::aligned B 1 0)=Z++[16])
    (hZr : exitCarry Z.tail.reverse 1=1)
    (hWdef : W=aligned Z 0 1)
    (h58 : phase58Prefix W=R++[10])
    (hRr : exitCarry R.tail.reverse 1=1) :
    n=10 ∧ A.headD 0=10 ∧ exitCarry A.tail.reverse 1=1 := by
  have hAne : A≠[] := by
    intro hnA
    exact selected_tail_nil_impossible n V B Z hn
      (by simpa only [hnA] using hVdef) h54 h56
  obtain ⟨a,A0,hAword⟩ := List.exists_cons_of_ne_nil hAne
  have ha : a≤n := by simpa only [hAword,List.headD_cons] using hAhead
  have hA0 : bounded A0 := by
    intro x hx
    apply hA x
    rw [hAword]
    exact List.mem_cons_of_mem a hx
  let z := exitCarry A.reverse 1
  let w := exitCarry A0.reverse 1
  have hz : z≤1 := exit_bound A.reverse 1 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  have hw : w≤1 := exit_bound A0.reverse 1 (by decide)
    (fun x hx => hA0 x (List.mem_reverse.mp hx))
  have hzq : z=(a+w)/10 := by
    dsimp [z,w]
    rw [hAword,List.reverse_cons,exit_append]
    rfl
  let v := 2*(n-10)+z
  let c := (a+1)%10+(a+w)%10
  let C := aligned A0 ((a+1)/10) 1
  have hsc := selected_alignment_scalar n z hn hz
  have hVfirst : V=v::aligned A 1 1 := by
    have hstep := aligned_cons n A 0 1
    change aligned (n::A) 0 1=
      (n%10+(n+z)%10)::aligned A (n/10) 1 at hstep
    have hword : aligned (n::A) 0 1=v::aligned A 1 1 := by
      simpa only [hsc.1,hsc.2.1,v] using hstep
    exact hVdef.trans hword
  have hCword : aligned A 1 1=c::C := by
    simpa only [hAword,c,C,w] using (aligned_cons a A0 1 1)
  have hVword : V=v::c::C := by rw [hVfirst,hCword]
  have hCfull : bounded (c::C) := by
    intro x hx
    apply hV x
    rw [hVword]
    exact List.mem_cons_of_mem v hx
  have hC : bounded C := fun x hx => hCfull x (List.mem_cons_of_mem c hx)
  let s := exitCarry C.reverse 0
  let r := exitCarry (c::C).reverse 0
  have hs : s≤1 := exit_bound C.reverse 0 (by decide)
    (fun x hx => hC x (List.mem_reverse.mp hx))
  have hr : r≤1 := exit_bound (c::C).reverse 0 (by decide)
    (fun x hx => hCfull x (List.mem_reverse.mp hx))
  have hrq : r=(c+s)/10 := by
    dsimp [r,s]
    rw [List.reverse_cons,exit_append]
    rfl
  let b := v+2
  let d := c%10+v+r
  let D := cutWord C (c/10) 0 (2+exitCarry C (c/10))
    ((c+exitCarry C.reverse 0)%10)
  have h54actual : phase54Prefix (11::v::c::C)=11::B := by
    simpa only [hVword] using h54
  have hBword : B=b::d::D := by
    have hh := (phase54_eleven_small_factor v c C hsc.2.2.1 hCfull).symm.trans h54actual
    simpa only [b,d,D,r] using (List.cons.inj hh).2.symm
  have hDfull : bounded (d::D) := by
    intro x hx
    apply hB x
    rw [hBword]
    exact List.mem_cons_of_mem b hx
  have hD : bounded D := fun x hx => hDfull x (List.mem_cons_of_mem d hx)
  let p := exitCarry (d::D).reverse 0
  let pp := exitCarry D.reverse 0
  have hp : p≤1 := exit_bound (d::D).reverse 0 (by decide)
    (fun x hx => hDfull x (List.mem_reverse.mp hx))
  have hpp : pp≤1 := exit_bound D.reverse 0 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have hpq : p=(d+pp)/10 := by
    dsimp [p,pp]
    rw [List.reverse_cons,exit_append]
    rfl
  let k := 2*b+1+p
  let x := d%10+(d+pp)%10
  let X0 := aligned D (d/10) 0
  have hb7 : b≤7 := hsc.2.2.2
  have hbs := small_aligned_scalar b p hb7 hp
  have hIfirst : aligned B 1 0=k::aligned (d::D) 0 0 := by
    rw [hBword]
    have hstep := aligned_cons b (d::D) 1 0
    change aligned (b::d::D) 1 0=
      ((b+1)%10+(b+p)%10)::aligned (d::D) ((b+1)/10) 0 at hstep
    simpa only [hbs.1,hbs.2.1,hbs.2.2.1,hbs.2.2.2,k] using hstep
  have hXword : aligned (d::D) 0 0=x::X0 := by
    simpa only [x,X0,pp,Nat.add_zero] using (aligned_cons d D 0 0)
  have hIword : aligned B 1 0=k::x::X0 := by rw [hIfirst,hXword]
  have hK : bounded (k::x::X0) := by simpa only [hIword] using hI
  have hX : bounded (x::X0) := fun y hy => hK y (List.mem_cons_of_mem k hy)
  have hX0 : bounded X0 := fun y hy => hX y (List.mem_cons_of_mem x hy)
  let t := exitCarry X0.reverse 0
  let e := exitCarry (x::X0).reverse 0
  have ht : t≤1 := exit_bound X0.reverse 0 (by decide)
    (fun y hy => hX0 y (List.mem_reverse.mp hy))
  have he : e≤1 := exit_bound (x::X0).reverse 0 (by decide)
    (fun y hy => hX y (List.mem_reverse.mp hy))
  have heq : e=(x+t)/10 := by
    dsimp [e,t]
    rw [List.reverse_cons,exit_append]
    rfl
  have hKr : exitCarry (k::x::X0).reverse 0=(k+e)/10 := by
    rw [List.reverse_cons,exit_append]
    rfl
  let q := k%10+3+(k+e)/10
  let P := cutWord (x::X0) (k/10) 0 (8+exitCarry (x::X0) (k/10))
    ((k+e)%10)
  have hfactor : phase56Prefix (3::k::x::X0)=8::q::P := by
    simpa only [hKr,q,P,e] using (phase56_three_factor k (x::X0) hK)
  have hPpos : 1≤P.length := by
    dsimp [P]
    rw [cutWord_length]
    exact Nat.succ_le_succ (Nat.zero_le _)
  have h56actual : phase56Prefix (3::k::x::X0)=Z++[16] := by
    simpa only [hIword] using h56
  obtain ⟨H,hZword,hcut⟩ := ffba_six_late_repeated_peel_two 8 q 16 P Z hPpos
    (hfactor.symm.trans h56actual)
  have hH : bounded H := by
    intro y hy
    apply hZ y
    rw [hZword]
    exact List.mem_cons_of_mem 8 (List.mem_cons_of_mem q hy)
  have hHr : exitCarry H.reverse 1≤1 := exit_bound H.reverse 1 (by decide)
    (fun y hy => hH y (List.mem_reverse.mp hy))
  have hQ : (q+exitCarry H.reverse 1)/10=1 := by
    simpa only [hZword,List.tail_cons,List.reverse_cons,exit_append,
      exitCarry] using hZr
  have hqlo : 9≤q := lower_from_reverse q (exitCarry H.reverse 1) hHr hQ
  have hq9 : q≠9 := by
    intro hnq
    have hHr1 := nine_reverse_one (exitCarry H.reverse 1) hHr
      (by simpa only [hnq] using hQ)
    exact phase58_eight_nine_impossible H W R hH hW hR hHr1
      (by simpa only [hZword,hnq] using hWdef) h58 hRr
  have hchain := selected_chain_scalar n z b p k e q hn hz hp he rfl rfl rfl hqlo hq9
  have hz1 : z=1 := hchain.1
  have hAq : (a+w)/10=1 := hzq.symm.trans hz1
  have hpzero : d≤3 → p=0 := by
    intro hd3
    exact hpq.trans (small_reverse_zero d pp hd3 hpp)
  have hmid := selected_middle_scalar n a w c v s r d p b k e q hn ha hw hAq
    rfl (by simp only [v,hz1]) hs hrq rfl hp rfl rfl he rfl hqlo hq9 hpzero
  have hq10 : q=10 := hmid.2.2.1
  have hlarge : 13≤H.headD 0 := phase58_eight_ten_large_tail H W R hH hW hR
    (by simpa only [hZword,hq10] using hWdef) h58 hRr
  have hHne : H≠[] := by
    intro hnH
    have hbad : (13 : Nat)≤0 := by simpa only [hnH,List.headD_nil] using hlarge
    exact (by decide : ¬ (13 : Nat)≤0) hbad
  obtain ⟨h,H0,hHword⟩ := List.exists_cons_of_ne_nil hHne
  have hhlo : 13≤h := by simpa only [hHword,List.headD_cons] using hlarge
  have hh : h=(x+k/10)%10+(k+e)%10 := by
    have hcell := congrArg (fun L : List Nat => L.headD 0) hcut
    dsimp [P] at hcell
    rw [cutWord_cons] at hcell
    simpa only [hHword,List.cons_append,List.headD_cons] using hcell.symm
  rcases hmid.2.2.2 with hten | htwelve
  · have hv1 : v=1 := by
      simp only [v,hten.1,hz1,Nat.reduceSub,Nat.reduceMul,Nat.zero_add]
    have hd' : d=c+1 := by simpa only [hv1] using hmid.2.1
    have htenhead : h=x%10+(7+e)%10 := by
      simpa only [hten.2.2.2.2,Nat.reduceDiv,Nat.add_zero] using hh
    have hnew := ten_repeated_scalar a w c d pp x e t h
      (by simpa only [hten.1] using ha) hw hAq rfl hd' hpp ht rfl heq htenhead hhlo
    refine ⟨hten.1,?_,?_⟩
    · simpa only [hAword,List.headD_cons] using hnew.1
    · simpa only [hAword,List.tail_cons,w] using hnew.2
  · have hsmall := twelve_phase56_small_scalar d pp x e t h htwelve.2.2.1 hpp ht
      (hpq.symm.trans htwelve.2.2.2.1) rfl heq
      (by simpa only [htwelve.2.2.2.2,Nat.reduceDiv] using hh)
    exact False.elim (incompatible_bounds h hhlo hsmall)

/-- The complete phase52 terminal10 cut bounds the actual next cell.
Both empty following words are allowed and handled explicitly. -/
theorem phase52_zero_two_following_bound
    (f : Nat) (G A : List Nat) (hG : bounded G) (hf : f≤2)
    (hcut : List.zipWith (·+·) (digits (f::G) 1++[4+exitCarry (f::G) 1])
      (9::(digits (f::G).reverse 1).reverse)=((f+10)::A)++[10]) :
    A.headD 0≤f+10 := by
  cases A with
  | nil => exact Nat.zero_le _
  | cons a K =>
    have he : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
      (fun x hx => hG x (List.mem_reverse.mp hx))
    have hq : (f+1)/10=0 := by omega
    have hm : (f+exitCarry G.reverse 1)%10=f+exitCarry G.reverse 1 := by omega
    have hh := congrArg (fun W : List Nat => W.tail.headD 0) hcut
    rw [ffba_seven_six_zero_reverse_digits_cons f G 1] at hh
    cases G with
    | nil =>
      simp only [digits,exitCarry,List.reverse_nil,List.cons_append,
        List.nil_append,List.zipWith_cons_cons,List.tail_cons,List.headD_cons,
        hq,Nat.add_zero,Nat.reduceAdd] at hh
      change a≤f+10
      omega
    | cons g E =>
      have hg : g%10<10 := Nat.mod_lt _ (by decide)
      have heq : g%10+f+exitCarry (g::E).reverse 1=a := by
        simpa only [digits,List.cons_append,List.zipWith_cons_cons,
          List.tail_cons,List.headD_cons,hq,hm,Nat.add_zero,Nat.add_assoc] using hh
      change a≤f+10
      omega

private theorem zero_two_source_scalar (n f e : Nat)
    (hn : n=10 ∨ n=12) (hq : (f+e)/10=0)
    (hhead : n=(f+1)%10+9) : f≤2 ∧ n=f+10 := by
  rcases hn with hn | hn <;> constructor <;> omega

/-- Generic SAME-word output. The preceding source F need not be an
aligned image. Full terminal10/16/10 equations and actual outlets remain
the premises; the head10 conclusion alone is not a descent theorem. -/
theorem phase52_fiftyeight_ten_twelve_sources
    (F T V B Z W R : List Nat)
    (hF : bounded F) (hT : bounded T) (hV : bounded V) (hB : bounded B)
    (hI : bounded (aligned B 1 0)) (hZ : bounded Z) (hW : bounded W)
    (hR : bounded R) (hFne : F≠[]) (hFr : exitCarry F.reverse 1=0)
    (hHeads : T.headD 0=10 ∨ T.headD 0=12)
    (hThead : T.headD 0=(F.headD 0+1)%10+9)
    (h52 : List.zipWith (·+·) (digits F 1++[4+exitCarry F 1])
      (9::(digits F.reverse 1).reverse)=T++[10])
    (hVdef : V=aligned T 0 1)
    (h54 : phase54Prefix (11::V)=11::B)
    (h56 : phase56Prefix (3::aligned B 1 0)=Z++[16])
    (hZr : exitCarry Z.tail.reverse 1=1)
    (hWdef : W=aligned Z 0 1)
    (h58 : phase58Prefix W=R++[10])
    (hRr : exitCarry R.tail.reverse 1=1) :
    T.headD 0=10 ∧ T.tail.headD 0=10 ∧ exitCarry T.tail.tail.reverse 1=1 := by
  have hTne : T≠[] := by
    intro hnT
    have hzero : T.headD 0=0 := by simp only [hnT,List.headD_nil]
    rcases hHeads with hh | hh
    · exact (by decide : (0 : Nat)≠10) (hzero.symm.trans hh)
    · exact (by decide : (0 : Nat)≠12) (hzero.symm.trans hh)
  obtain ⟨n,A,hTword⟩ := List.exists_cons_of_ne_nil hTne
  have hn : n=10 ∨ n=12 := by simpa only [hTword,List.headD_cons] using hHeads
  have hA : bounded A := by
    intro x hx
    apply hT x
    rw [hTword]
    exact List.mem_cons_of_mem n hx
  obtain ⟨f,G,hFword⟩ := List.exists_cons_of_ne_nil hFne
  have hG : bounded G := by
    intro x hx
    apply hF x
    rw [hFword]
    exact List.mem_cons_of_mem f hx
  have hFq : (f+exitCarry G.reverse 1)/10=0 := by
    simpa only [hFword,List.reverse_cons,exit_append,exitCarry] using hFr
  have hhead : n=(f+1)%10+9 := by
    simpa only [hTword,hFword,List.headD_cons] using hThead
  have hsmall := zero_two_source_scalar n f (exitCarry G.reverse 1) hn hFq hhead
  have hcut : List.zipWith (·+·) (digits (f::G) 1++[4+exitCarry (f::G) 1])
      (9::(digits (f::G).reverse 1).reverse)=((f+10)::A)++[10] := by
    simpa only [hFword,hTword,hsmall.2] using h52
  have hAupper : A.headD 0≤n := by
    simpa only [hsmall.2] using phase52_zero_two_following_bound f G A hG hsmall.1 hcut
  have hnew := phase54_fiftyeight_ten_twelve_preimage n A V B Z W R hn hA hAupper
    hV hB hI hZ hW hR (by simpa only [hTword] using hVdef)
    h54 h56 hZr hWdef h58 hRr
  simpa only [hTword,List.headD_cons,List.tail_cons] using hnew

theorem phase52_fiftyeight_head_twelve_impossible
    (F T V B Z W R : List Nat)
    (hF : bounded F) (hT : bounded T) (hV : bounded V) (hB : bounded B)
    (hI : bounded (aligned B 1 0)) (hZ : bounded Z) (hW : bounded W)
    (hR : bounded R) (hFne : F≠[]) (hFr : exitCarry F.reverse 1=0)
    (hHead : T.headD 0=12) (hThead : T.headD 0=(F.headD 0+1)%10+9)
    (h52 : List.zipWith (·+·) (digits F 1++[4+exitCarry F 1])
      (9::(digits F.reverse 1).reverse)=T++[10])
    (hVdef : V=aligned T 0 1) (h54 : phase54Prefix (11::V)=11::B)
    (h56 : phase56Prefix (3::aligned B 1 0)=Z++[16])
    (hZr : exitCarry Z.tail.reverse 1=1) (hWdef : W=aligned Z 0 1)
    (h58 : phase58Prefix W=R++[10]) (hRr : exitCarry R.tail.reverse 1=1) : False := by
  have hnew := phase52_fiftyeight_ten_twelve_sources F T V B Z W R
    hF hT hV hB hI hZ hW hR hFne hFr (Or.inr hHead) hThead
    h52 hVdef h54 h56 hZr hWdef h58 hRr
  exact (by decide : (10 : Nat)≠12) (hnew.1.symm.trans hHead)

theorem phase52_fiftyeight_head_ten_following
    (F T V B Z W R : List Nat)
    (hF : bounded F) (hT : bounded T) (hV : bounded V) (hB : bounded B)
    (hI : bounded (aligned B 1 0)) (hZ : bounded Z) (hW : bounded W)
    (hR : bounded R) (hFne : F≠[]) (hFr : exitCarry F.reverse 1=0)
    (hHead : T.headD 0=10) (hThead : T.headD 0=(F.headD 0+1)%10+9)
    (h52 : List.zipWith (·+·) (digits F 1++[4+exitCarry F 1])
      (9::(digits F.reverse 1).reverse)=T++[10])
    (hVdef : V=aligned T 0 1) (h54 : phase54Prefix (11::V)=11::B)
    (h56 : phase56Prefix (3::aligned B 1 0)=Z++[16])
    (hZr : exitCarry Z.tail.reverse 1=1) (hWdef : W=aligned Z 0 1)
    (h58 : phase58Prefix W=R++[10]) (hRr : exitCarry R.tail.reverse 1=1) :
    T.tail.headD 0=10 ∧ exitCarry T.tail.tail.reverse 1=1 := by
  exact (phase52_fiftyeight_ten_twelve_sources F T V B Z W R
    hF hT hV hB hI hZ hW hR hFne hFr (Or.inl hHead) hThead
    h52 hVdef h54 h56 hZr hWdef h58 hRr).2

private theorem phase59_following_port
    (Q : Nat → List Nat) (h : FiftySixSixtyHeadRows Q) :
    exitCarry (Q 59).tail.reverse 1=1 := by
  rcases h with ⟨hd,hr,ha,hq,hb,hc,hv,he,hw⟩ |
    ⟨hd,ha,hq,hb,hc,hv,he,hw⟩ | ⟨hd,ha,hq,hb,hc,hv,he,hw⟩
  all_goals exact hv

def SevenSixZeroLateRepeatedFacts (Q : Nat → List Nat) : Prop :=
  (Q 53).tail.tail.headD 0≠12 ∧
  ((Q 53).tail.tail.headD 0=10 ∨ (Q 53).tail.tail.headD 0=11 ∨
    (Q 53).tail.tail.headD 0=13 ∨ (Q 53).tail.tail.headD 0=15) ∧
  ((Q 53).tail.tail.headD 0=10 →
    (Q 53).tail.tail.tail.headD 0=10 ∧
      exitCarry (Q 53).tail.tail.tail.tail.reverse 1=1)

/-- The complete previous result is retained before the new actual
restriction. The phase52 and phase54 source tails are identified from
the same Q53 equality; no second6-only inlet is used by the raw result. -/
theorem seven_six_zero_late_repeated
    (Q : Nat → List Nat) (hLeading : SevenSixZeroLeadingTrace Q)
    (hSixty : ThreeSixtySourceTrace Q) (hUniform : FiftySixSixtyTrace Q)
    (hHeadRows : FiftySixSixtyHeadRows Q) :
    (SevenSixZeroLeadingTrace Q ∧ ThreeSixtySourceTrace Q ∧
      FiftySixSixtyTrace Q ∧ FiftySixSixtyHeadRows Q ∧
      SevenSixZeroLateHeadFacts Q) ∧ SevenSixZeroLateRepeatedFacts Q := by
  have hkeep := seven_six_zero_late_heads Q hLeading hSixty hUniform hHeadRows
  obtain ⟨L,M,P,A,K,D,R,E,U,F,T,h43,h44,h45,h46,h47,h48,h49,
    h50,h51,h52,h53,hMdef,hAdef,hDdef,hEdef,hFdef,
    hE,hU,hF,hT,hEne,hUne,hFne,hTne,hDr,hUr,hFr,hTr,
    hMap44,hMap46,hMap48,hMap50,hMap52,hCut46,hCut48,hCut50,hCut52,
    hLeadingRows,h46Rows,hLset,hFhead,hThead,hTlo,hThi⟩ := hLeading
  obtain ⟨z,s,t,q,a,d,R0,X0,J0,Y0,S0,T0,V,B,
    h49c,h50c,h51c,h52c,h53c,hSTc,h54c,h55c,h56c,
    hR0,hX0,hJ0,hY0,hS0,hT0,hT0ne,hV,hB,hBne,
    ht,hq,hS0r,hT0f,hBf,hVdef,ha,hd,hMap54,hBlen,
    hMap50c,hMap52c,hRows60,hRows52,hRows50⟩ := hSixty
  have hSsame : S0=5::T := (List.cons.inj (h53c.symm.trans h53)).2
  have hsplit : s::T0=5::T := hSTc.symm.trans hSsame
  have hs : s=5 := (List.cons.inj hsplit).1
  have hTsame : T0=T := (List.cons.inj hsplit).2
  have hselected := ffba_six_late_repeated_five_row s t q a d hRows60 hs
  have hVactual : V=aligned T 0 1 := by simpa only [hTsame] using hVdef
  have h54actual : phase54Prefix (11::V)=11::B := by
    simpa only [hselected.2.2.1] using hMap54
  have h56actual : Q 56=3::aligned B 1 0 := by
    simpa only [hselected.2.2.2] using h56c
  obtain ⟨hEdges,h56b,h57b,h58b,h59b,h60b,h61b,
    hMap56,h57f,h57r,h58word,hMap58,h59f,h59r,h60word,hMap60⟩ := hUniform
  have hI : bounded (aligned B 1 0) := by
    intro x hx
    apply h56b x
    rw [h56actual]
    exact List.mem_cons_of_mem 3 hx
  have h56map : phase56Prefix (3::aligned B 1 0)=Q 57++[16] := by
    simpa only [h56actual] using hMap56
  have h56head : (Q 56).headD 0=3 := by
    simp only [h56actual,List.headD_cons]
  have h57port := ffba_six_late_repeated_phase56_port Q hHeadRows h56head
  have h59port := phase59_following_port Q hHeadRows
  have hnot12 : T.headD 0≠12 := by
    intro hh
    exact phase52_fiftyeight_head_twelve_impossible F T V B (Q 57) (Q 58) (Q 59)
      hF hT hV hB hI h57b h58b h59b hFne hFr hh hThead hCut52
      hVactual h54actual h56map h57port h58word hMap58 h59port
  have hten : T.headD 0=10 →
      T.tail.headD 0=10 ∧ exitCarry T.tail.tail.reverse 1=1 := by
    intro hh
    exact phase52_fiftyeight_head_ten_following F T V B (Q 57) (Q 58) (Q 59)
      hF hT hV hB hI h57b h58b h59b hFne hFr hh hThead hCut52
      hVactual h54actual h56map h57port h58word hMap58 h59port
  have hOld : T.headD 0=10 ∨ T.headD 0=11 ∨ T.headD 0=12 ∨
      T.headD 0=13 ∨ T.headD 0=15 := by
    simpa only [h53,List.tail_cons] using hkeep.2.2.2.2.1
  have hNew : T.headD 0=10 ∨ T.headD 0=11 ∨ T.headD 0=13 ∨ T.headD 0=15 := by
    rcases hOld with h10 | h11 | h12 | h13 | h15
    · exact Or.inl h10
    · exact Or.inr (Or.inl h11)
    · exact False.elim (hnot12 h12)
    · exact Or.inr (Or.inr (Or.inl h13))
    · exact Or.inr (Or.inr (Or.inr h15))
  have hFacts : SevenSixZeroLateRepeatedFacts Q := by
    simpa only [SevenSixZeroLateRepeatedFacts,h53,List.tail_cons] using
      (show T.headD 0≠12 ∧
        (T.headD 0=10 ∨ T.headD 0=11 ∨ T.headD 0=13 ∨ T.headD 0=15) ∧
        (T.headD 0=10 → T.tail.headD 0=10 ∧ exitCarry T.tail.tail.reverse 1=1)
        from ⟨hnot12,hNew,hten⟩)
  exact ⟨hkeep,hFacts⟩

theorem returning_phase43_seven_six_zero_late_repeated
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h6 : (Q 49).tail.headD 0=6) :
    (
    (
    (((((((SevenContinuationTrace Q ∧ SevenPhase42LowerTrace Q ∧
      (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧ SevenSixZeroFollowingTrace Q) ∧
      SevenSixZeroLeadingTrace Q
    ) ∧ SevenSixZeroLateHeadFacts Q
    ) ∧ SevenSixZeroLateRepeatedFacts Q := by
  have hkeep := returning_phase43_seven_six_zero_late_heads Q h hsix hp hk7 h6
  have hprior := hkeep.1
  have hUniform := hprior.1.1.1.2
  have hnew := seven_six_zero_late_repeated Q hprior.2 hprior.1.1.2.2.2
    hUniform.2.1 hUniform.2.2.1
  exact ⟨hkeep,hnew.2⟩

theorem returning_phase12_two_second9_seven_six_zero_late_repeated
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h6 : (Q 49).tail.headD 0=6) :
    (
    (
    (((((((SecondNineContinuationTrace Q ∧ SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧
      (Q 49).headD 0=7) ∧ SevenSevenEarlierTrace Q) ∧
      SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧ SevenSixZeroFollowingTrace Q) ∧
      SevenSixZeroLeadingTrace Q
    ) ∧ SevenSixZeroLateHeadFacts Q
    ) ∧ SevenSixZeroLateRepeatedFacts Q := by
  have hkeep := returning_phase12_two_second9_seven_six_zero_late_heads Q h P hrow12 h9 hk7 h6
  have hprior := hkeep.1
  have hUniform := hprior.1.1.1.2
  have hnew := seven_six_zero_late_repeated Q hprior.2 hprior.1.1.2.2.2
    hUniform.2.1 hUniform.2.2.1
  exact ⟨hkeep,hnew.2⟩

#print axioms phase58_eight_nine_impossible
#print axioms phase58_eight_ten_large_tail
#print axioms phase54_fiftyeight_ten_twelve_preimage
#print axioms phase52_zero_two_following_bound
#print axioms phase52_fiftyeight_ten_twelve_sources
#print axioms phase52_fiftyeight_head_twelve_impossible
#print axioms phase52_fiftyeight_head_ten_following
#print axioms seven_six_zero_late_repeated
#print axioms returning_phase43_seven_six_zero_late_repeated
#print axioms returning_phase12_two_second9_seven_six_zero_late_repeated
end PhaseFortyThreeSevenSixZeroLateRepeated
end UniformCapLeftTailDynamics
