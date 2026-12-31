import P196.UniformCapLeftTailDynamics.RootEightB581DHeadTenZeroPositivePredecessor

/-! The first zero/positive predecessor row has a complete following-word
restriction. The accepted zero-scan obstruction excludes two simultaneous
positive following ports. All original records and literal borders remain.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThirtyNinePrefixFilters
open PhaseThirtyEightZeroScanReverseObstruction
open PhaseTwentyTwentyFourSixTenSourcePeeling
open B581DHeadTenZeroPositivePredecessor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DHeadTenFirstRowFollowing

private theorem head_word (X : List Nat) (n : Nat)
    (hX : X≠[]) (hn : X.headD 0=n) : X=n::X.tail := by
  cases X with
  | nil => exact False.elim (hX rfl)
  | cons x A => exact congrArg (fun k : Nat => k::A) hn

private theorem four_following_reverse_zero (e v r : Nat)
    (he : e≤1) (hv : v≤1) (hr : r≤1)
    (hOut : (((9+e)%10+(1+(9+e+v)/10))+r)/10=1) :
    e=0 := by
  by_cases hZero : e=0
  · exact hZero
  · have hOne : e=1 := by omega
    have hDiv : (9+e+v)/10=1 := by omega
    have hMod : (9+e)%10=0 := by omega
    rw [hDiv,hMod] at hOut
    omega

structure FirstRowFollowingData
    (W V P Z U T S L : List Nat) (a : Nat) : Prop where
  earlier : ZeroPositivePredecessorData W V P Z U T S L a
  source37_tail_word : Z.tail=4::Z.tail.tail
  source37_following_nonempty : Z.tail.tail≠[]
  source37_following_reverse : exitCarry Z.tail.tail.reverse 0=0
  source37_following_state : Terminal16State (Z.tail.tail++[4,10]) 0
  phase36_following :
    paddedScan (aligned P.tail.tail 1 1) 0 0
      (exitCarry (aligned P.tail.tail 1 1).reverse 0) 2=Z.tail.tail++[4]
  image38_following_bounded : bounded (aligned Z.tail.tail 0 0)
  following_cut : ∃ v r q,
    v=exitCarry (aligned Z.tail.tail 0 0).reverse 0 ∧
    r=exitCarry U.tail.tail.reverse 1 ∧
    q=exitCarry (aligned U.tail.tail 1 1).reverse 1 ∧
    v≤1 ∧ r≤1 ∧ q≤1 ∧ v+r≤1 ∧
    aligned Z.tail 1 0=9::aligned Z.tail.tail 0 0 ∧
    U.tail=(10+v)::U.tail.tail ∧
    phase38Scan (aligned Z.tail.tail 0 0) 0 ((9+v)%10)=U.tail.tail ∧
    aligned U.tail 0 1=(2*v+r)::aligned U.tail.tail 1 1 ∧
    exitCarry (aligned U.tail 0 1).reverse 1=0 ∧
    T.tail=(1+2*v+r)::T.tail.tail ∧
    paddedScan (aligned U.tail.tail 1 1) 0 1 (2*v+r+q) 4=
      T.tail.tail++[10] ∧
    Terminal16State (T.tail.tail++[10,13]) (2*v+r)
  target41_tail_nonempty : T.tail≠[]
  target41_tail_reverse : exitCarry T.tail.reverse 1=0
  image42_word : aligned T 0 1=8::aligned T.tail 0 1
  image42_reverse : exitCarry (aligned T 0 1).reverse 0=0
  image42_following_reverse : exitCarry (aligned T.tail 0 1).reverse 0=0
  source43_word : S=11::11::S.tail.tail
  phase42_following :
    paddedScan (aligned T.tail 0 1) 0 0 8 2=S.tail.tail++[4]

/-- This is a full-word restriction, with the zero-scan theorem applied
to the SAME phase38 residual. It does not exclude the entire original arm. -/
theorem phase37_four_following_complete
    (W V P Z U T S L : List Nat) (a : Nat)
    (hData : ZeroPositivePredecessorData W V P Z U T S L a)
    (hFour : Z.tail.headD 0=4) :
    FirstRowFollowingData W V P Z U T S L a := by
  have hEarly := hData.earlier.earlier.earlier
  have hLate := hData.earlier.later
  have hFull := hLate.full_data
  obtain ⟨s,r0,v0,c0,k0,hsDef,hrDef,hvDef,hcDef,hkDef,hsBound,hrBound,
    hvBound,hcBound,hkBound,hPositive,hCases,hZWord,hUWord,hTWord,hSWord,
    hImageZ,hImageZR,hImageU,hImageUR,hImage42,hMap38,hMap40,hMap42,
    hState41,hTailState41⟩ := hLate.literal_cut
  have hs0 : s=0 := hsDef.trans hData.tail37_reverse
  have hr1 : r0=1 := hrDef.trans hData.tail39_reverse
  have hENe : Z.tail≠[] := by
    intro hn
    have hh := hFour
    simp only [hn,List.headD_nil] at hh
    omega
  have hEWord : Z.tail=4::Z.tail.tail := head_word Z.tail 4 hENe hFour
  have hD : bounded Z.tail.tail := fun x hx => hFull.bounded37 x
    (List.mem_of_mem_tail (List.mem_of_mem_tail hx))
  obtain ⟨q36,hq36Def,hq36,hMap36⟩ := hData.phase36_residual
  have hMap36Exact :
      paddedScan (aligned P.tail.tail 1 1) 0 0
        (exitCarry (aligned P.tail.tail 1 1).reverse 0) 2=Z.tail.tail++[4] := by
    simpa only [hFour,Nat.sub_self,Nat.zero_add,hq36Def] using hMap36
  have hDNe : Z.tail.tail≠[] := by
    intro hn
    have hl := congrArg List.length hMap36Exact
    rw [padded_scan_length,aligned_length] at hl
    simp only [hn,List.length_append,List.length_cons,List.length_nil] at hl
    have hPNil : P.tail.tail=[] := List.length_eq_zero.mp (by omega)
    have hh := congrArg (fun X : List Nat => X.headD 0) hMap36Exact
    simp only [hPNil,hn,aligned,paddedScan,digits,exitCarry,
      List.reverse_nil,List.zipWith_nil_left,List.nil_append,
      List.zipWith_cons_cons,List.headD_cons,Nat.reduceAdd] at hh
    omega
  let e := exitCarry Z.tail.tail.reverse 0
  have he : e≤1 := exit_bound Z.tail.tail.reverse 0 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  let J := aligned Z.tail.tail 0 0
  have hImageE : aligned Z.tail 1 0=(9+e)::J := by
    have hHead : (4+1)%10+(4+e)%10=9+e := by omega
    rw [hEWord,aligned_cons]
    change ((4+1)%10+(4+e)%10)::J=(9+e)::J
    exact congrArg (fun n : Nat => n::J) hHead
  have hImageEAtBound : bounded (aligned Z.tail 1 0) := fun x hx =>
    hFull.image38_bounded x
      (by rw [hImageZ]; exact List.mem_cons_of_mem (1+s) hx)
  have hJ : bounded J := fun x hx => hImageEAtBound x
    (by rw [hImageE]; exact List.mem_cons_of_mem (9+e) hx)
  let v := exitCarry J.reverse 0
  have hv : v≤1 := exit_bound J.reverse 0 (by decide)
    (fun x hx => hJ x (List.mem_reverse.mp hx))
  have hv0Eq : v0=(9+e+v)/10 := by
    have hh := hvDef
    rw [hImageE,List.reverse_cons,exit_append] at hh
    exact hh
  let m := (9+e)%10+(1+(9+e+v)/10)
  let R0 := phase38Scan J ((9+e)/10) ((9+e+v)%10)
  have hCut0 : m::R0=U.tail := by
    have hh := hMap38
    rw [hs0,hv0Eq,hImageE,phase38_scan_cons] at hh
    exact hh
  have hR0 : bounded R0 := fun x hx => hFull.bounded39 x
    (List.mem_of_mem_tail
      (by rw [←hCut0]; exact List.mem_cons_of_mem m hx))
  let rr := exitCarry R0.reverse 1
  have hrr : rr≤1 := exit_bound R0.reverse 1 (by decide)
    (fun x hx => hR0 x (List.mem_reverse.mp hx))
  have hOut : (m+rr)/10=1 := by
    have hh := hData.tail39_reverse
    rw [←hCut0,List.reverse_cons,exit_append] at hh
    exact hh
  have he0 : e=0 :=
    four_following_reverse_zero e v rr he hv hrr hOut
  have hDReverse : exitCarry Z.tail.tail.reverse 0=0 := he0
  have hImageEZero : aligned Z.tail 1 0=9::J := by
    simpa only [he0,Nat.add_zero] using hImageE
  have hv0v : v0=v := by
    rw [he0] at hv0Eq
    omega
  have hHead38 : 9+(1+v)=10+v := by omega
  have hCut38 :
      (10+v)::phase38Scan J 0 ((9+v)%10)=U.tail := by
    have hh := hMap38
    rw [hs0,hv0v,hImageEZero,phase38_scan_cons] at hh
    simpa only [Nat.add_zero,Nat.reduceMod,Nat.reduceDiv,hHead38] using hh
  have hMap38Next : phase38Scan J 0 ((9+v)%10)=U.tail.tail := by
    exact congrArg List.tail hCut38
  have hFWord : U.tail=(10+v)::U.tail.tail := by
    rw [hMap38Next] at hCut38
    exact hCut38.symm
  have hR : bounded U.tail.tail := fun x hx => hFull.bounded39 x
    (List.mem_of_mem_tail (List.mem_of_mem_tail hx))
  let r := exitCarry U.tail.tail.reverse 1
  have hr : r≤1 := exit_bound U.tail.tail.reverse 1 (by decide)
    (fun x hx => hR x (List.mem_reverse.mp hx))
  have hPorts : v+r≤1 := by
    by_cases hv0 : v=0
    · omega
    · have hv1 : v=1 := by omega
      by_cases hr0 : r=0
      · omega
      · have hrOne : r=1 := by omega
        have hZeroMap : phase38Scan J 0 0=U.tail.tail := by
          simpa only [hv1,Nat.reduceAdd,Nat.reduceMod] using hMap38Next
        have hBound : bounded (phase38Scan J 0 0) := by
          simpa only [hZeroMap] using hR
        have hReverse : exitCarry (phase38Scan J 0 0).reverse 1=1 := by
          simpa only [hZeroMap] using hrOne
        exact False.elim (phase38_zero_scan_reverse_one_impossible
          J hJ hBound hv1 hReverse)
  let K := aligned U.tail.tail 1 1
  have hForwardF : (10+v)/10=1 := by omega
  have hHeadF : (10+v)%10+(10+v+r)%10=2*v+r := by omega
  have hImageF : aligned U.tail 0 1=(2*v+r)::K := by
    rw [hFWord,aligned_cons]
    change ((10+v)%10+(10+v+r)%10)::
      aligned U.tail.tail ((10+v)/10) 1=(2*v+r)::K
    simpa only [hForwardF] using
      congrArg (fun n : Nat => n::K) hHeadF
  have hImageFBound : bounded (aligned U.tail 0 1) := fun x hx =>
    hFull.image40_bounded x
      (by rw [hImageU]; exact List.mem_cons_of_mem (9+2*s+r0) hx)
  have hK : bounded K := fun x hx => hImageFBound x
    (by rw [hImageF]; exact List.mem_cons_of_mem (2*v+r) hx)
  let q := exitCarry K.reverse 1
  have hq : q≤1 := exit_bound K.reverse 1 (by decide)
    (fun x hx => hK x (List.mem_reverse.mp hx))
  have hSmall : 2*v+r≤2 := by omega
  have hImageFReverse : exitCarry (aligned U.tail 0 1).reverse 1=0 := by
    rw [hImageF,List.reverse_cons,exit_append]
    change (2*v+r+q)/10=0
    omega
  have hc0 : c0=0 := hcDef.trans hImageFReverse
  have hMap40Zero :
      paddedScan (aligned U.tail 0 1) 1 1 0 4=T.tail++[10] := by
    simpa only [hs0,hr1,hc0,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub]
      using hMap40
  have hNextHead : (2*v+r+1)%10+0=1+2*v+r := by omega
  have hNextForward : (2*v+r+1)/10=0 := by omega
  have hNextPad : (2*v+r+q)%10=2*v+r+q := by omega
  have hCut40 :
      (1+2*v+r)::paddedScan K 0 1 (2*v+r+q) 4=T.tail++[10] := by
    have hh := hMap40Zero
    rw [hImageF,padded_scan_cons] at hh
    change ((2*v+r+1)%10+0)::
      paddedScan K ((2*v+r+1)/10) 1 ((2*v+r+q)%10) 4=T.tail++[10] at hh
    simpa only [hNextHead,hNextForward,hNextPad] using hh
  have hTNe : T.tail≠[] := by
    intro hn
    have hh := congrArg (fun X : List Nat => X.headD 0) hCut40
    simp only [hn,List.nil_append,List.headD_cons] at hh
    omega
  have hTHead : T.tail.headD 0=1+2*v+r := by
    cases hWord : T.tail with
    | nil => exact False.elim (hTNe hWord)
    | cons t G =>
      have hh := congrArg (fun X : List Nat => X.headD 0) hCut40
      simpa only [hWord,List.cons_append,List.headD_cons] using hh.symm
  have hGWord : T.tail=(1+2*v+r)::T.tail.tail :=
    head_word T.tail (1+2*v+r) hTNe hTHead
  have hMap40Next :
      paddedScan K 0 1 (2*v+r+q) 4=T.tail.tail++[10] := by
    have hh := hCut40
    rw [hGWord,List.cons_append] at hh
    exact (List.cons.inj hh).2
  have hG : bounded T.tail.tail := fun x hx => hFull.bounded41 x
    (List.mem_of_mem_tail (List.mem_of_mem_tail hx))
  let b := exitCarry T.tail.tail.reverse 1
  have hb : b≤1 := exit_bound T.tail.tail.reverse 1 (by decide)
    (fun x hx => hG x (List.mem_reverse.mp hx))
  have hTReverse : exitCarry T.tail.reverse 1=0 := by
    rw [hGWord,List.reverse_cons,exit_append]
    change (1+2*v+r+b)/10=0
    omega
  have hTWordFour : T=4::T.tail := by
    simpa only [hs0,hr1,Nat.reduceMul,Nat.reduceAdd] using hTWord
  have hImageT : aligned T 0 1=8::aligned T.tail 0 1 := by
    rw [hTWordFour]
    simpa only [hTReverse,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
      using (aligned_cons 4 T.tail 0 1)
  have hTailImageBound : bounded (aligned T.tail 0 1) := fun x hx =>
    hFull.image42_bounded x
      (by rw [hImageT]; exact List.mem_cons_of_mem 8 hx)
  have hTailHead :
      (1+2*v+r)%10+(1+2*v+r+b)%10=2+4*v+2*r+b := by omega
  have hTailForward : (1+2*v+r)/10=0 := by omega
  have hImageG :
      aligned T.tail 0 1=(2+4*v+2*r+b)::aligned T.tail.tail 0 1 := by
    rw [hGWord,aligned_cons]
    change ((1+2*v+r)%10+(1+2*v+r+b)%10)::
      aligned T.tail.tail ((1+2*v+r)/10) 1=
        (2+4*v+2*r+b)::aligned T.tail.tail 0 1
    simpa only [hTailForward] using
      congrArg (fun n : Nat => n::aligned T.tail.tail 0 1) hTailHead
  have hImageGBound : bounded (aligned T.tail.tail 0 1) := fun x hx =>
    hTailImageBound x
      (by rw [hImageG]; exact List.mem_cons_of_mem (2+4*v+2*r+b) hx)
  have hImageGCarry : exitCarry (aligned T.tail.tail 0 1).reverse 0≤1 :=
    exit_bound (aligned T.tail.tail 0 1).reverse 0 (by decide)
      (fun x hx => hImageGBound x (List.mem_reverse.mp hx))
  have hTailImageReverse : exitCarry (aligned T.tail 0 1).reverse 0=0 := by
    rw [hImageG,List.reverse_cons,exit_append]
    change (2+4*v+2*r+b+exitCarry (aligned T.tail.tail 0 1).reverse 0)/10=0
    omega
  have hImageTReverse : exitCarry (aligned T 0 1).reverse 0=0 := by
    simp only [hImageT,List.reverse_cons,exit_append,exitCarry,
      hTailImageReverse,Nat.reduceAdd,Nat.reduceDiv]
  have hk0 : k0=0 := hkDef.trans hImageTReverse
  have hCut42 :
      11::paddedScan (aligned T.tail 0 1) 0 0 8 2=S.tail++[4] := by
    have hh := hMap42
    rw [hk0,hImageT,padded_scan_cons] at hh
    simpa only [List.reverse_cons,exit_append,exitCarry,hTailImageReverse,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hh
  have hSNe : S.tail≠[] := by
    intro hn
    have hh := congrArg (fun X : List Nat => X.headD 0) hCut42
    simp only [hn,List.nil_append,List.headD_cons] at hh
    omega
  have hSHead : S.tail.headD 0=11 := by
    cases hWord : S.tail with
    | nil => exact False.elim (hSNe hWord)
    | cons z H =>
      have hh := congrArg (fun X : List Nat => X.headD 0) hCut42
      simpa only [hWord,List.cons_append,List.headD_cons] using hh.symm
  have hSTailWord : S.tail=11::S.tail.tail := head_word S.tail 11 hSNe hSHead
  have hSFullWord : S=11::11::S.tail.tail := by
    exact hSWord.trans (congrArg (fun X : List Nat => 11::X) hSTailWord)
  have hMap42Next :
      paddedScan (aligned T.tail 0 1) 0 0 8 2=S.tail.tail++[4] := by
    have hh := hCut42
    rw [hSTailWord,List.cons_append] at hh
    exact (List.cons.inj hh).2
  have hEState : Terminal16State (Z.tail++[4,10]) 4 := by
    simpa only [hData.earlier.earlier.target33_reverse,
      hData.earlier.phase35_tail_reverse,Nat.reduceMul,Nat.reduceAdd]
      using hEarly.tail37_state
  have hDState : Terminal16State (Z.tail.tail++[4,10]) 0 := by
    have hh : Terminal16State (4::(Z.tail.tail++[4,10])) 4 := by
      simpa only [hEWord,List.cons_append] using hEState
    exact terminal16_normal_step (Z.tail.tail++[4,10]) 4 4 hh
      (by decide) (by decide)
  have hGState : Terminal16State (T.tail.tail++[10,13]) (2*v+r) := by
    have hh : Terminal16State ((1+2*v+r)::(T.tail.tail++[10,13])) 1 := by
      simpa only [hs0,hr1,Nat.reduceMul,Nat.reduceAdd,hGWord,List.cons_append]
        using hTailState41
    have hn := terminal16_normal_step (T.tail.tail++[10,13]) 1
      (1+2*v+r) hh (by omega) (by omega)
    have hSub : 1+2*v+r-1=2*v+r := by omega
    simpa only [hSub] using hn
  refine
    { earlier := hData
      source37_tail_word := hEWord
      source37_following_nonempty := hDNe
      source37_following_reverse := hDReverse
      source37_following_state := hDState
      phase36_following := hMap36Exact
      image38_following_bounded := hJ
      following_cut := ?_
      target41_tail_nonempty := hTNe
      target41_tail_reverse := hTReverse
      image42_word := hImageT
      image42_reverse := hImageTReverse
      image42_following_reverse := hTailImageReverse
      source43_word := hSFullWord
      phase42_following := hMap42Next }
  exact ⟨v,r,q,rfl,rfl,rfl,hv,hr,hq,hPorts,hImageEZero,hFWord,
    hMap38Next,hImageF,hImageFReverse,hGWord,hMap40Next,hGState⟩

#print axioms phase37_four_following_complete
end B581DHeadTenFirstRowFollowing
end UniformCapLeftTailDynamics
