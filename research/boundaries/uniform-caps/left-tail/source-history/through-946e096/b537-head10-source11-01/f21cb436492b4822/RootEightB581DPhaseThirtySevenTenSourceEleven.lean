import P196.UniformCapLeftTailDynamics.RootEightB581DPhaseThirtyEightFortyFourSourcePartition

/-! The phase37 head10 / phase43 head11 branch.
All complete maps and the original nonempty target guards are retained.
The two following source ports remain independent.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThirtyNinePrefixFilters
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open B581DPhaseThirtyEightFortyFourSourcePartition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DPhaseThirtySevenTenSourceEleven

private theorem head_word (L : List Nat) (n : Nat)
    (hL : L≠[]) (hn : L.headD 0=n) : L=n::L.tail := by
  cases L with
  | nil => exact False.elim (hL rfl)
  | cons x A => exact congrArg (fun k : Nat => k::A) hn

private theorem ten_source_arithmetic (s v : Nat) (hs : s≤1) (hv : v≤1) :
    (10+1)%10+(10+s)%10=1+s ∧
    (1+s+v)/10=0 ∧ (1+s)/10=0 ∧
    (1+s)%10+3=4+s ∧ (1+s+v)%10=1+s+v := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

private theorem four_five_image (s r : Nat) (hs : s≤1) (hr : r≤1) :
    (4+s+1)%10+(4+s+r)%10=9+2*s+r ∧ (4+s+1)/10=0 := by
  constructor <;> omega

private theorem twelve_prefix (d k : Nat) (hd : d≤1) (hk : k≤1) :
    (12+d+k)/10=1 ∧ (12+d)%10+9=11+d ∧
      (12+k)%10=2+k := by
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem zero_quotient_head (n b : Nat) (h : (n+b)/10=0) :
    n≤9 := by
  omega

private theorem small_output_classification
    (s r c : Nat) (hs : s≤1) (hr : r≤1) (hc : c≤1)
    (hSmall : (9+2*s+r)%10+3+(9+2*s+r+c)/10≤9) :
    1≤s+r ∧
    ((s=0 ∧ r=1) ∨ (s=1 ∧ r=0) ∨ (s=1 ∧ r=1)) ∧
    (9+2*s+r)/10=1 ∧ (9+2*s+r+c)/10=1 ∧
    (9+2*s+r+c)%10=2*s+r+c-1 ∧
    (9+2*s+r)%10+3+(9+2*s+r+c)/10=3+2*s+r := by
  have hPositive : 1≤s+r := by
    by_cases hZero : s+r=0
    · have hs0 : s=0 := by omega
      have hr0 : r=0 := by omega
      subst s
      subst r
      simp only [Nat.mul_zero,Nat.add_zero,Nat.reduceMod] at hSmall
      omega
    · omega
  have hLower : 10≤9+2*s+r := by omega
  have hUpper : 9+2*s+r≤12 := by omega
  have hForward : (9+2*s+r)/10=1 := by omega
  have hReflected : (9+2*s+r+c)/10=1 := by omega
  have hRows : (s=0 ∧ r=1) ∨ (s=1 ∧ r=0) ∨ (s=1 ∧ r=1) := by
    omega
  refine ⟨hPositive,hRows,hForward,hReflected,?_,?_⟩ <;> omega

structure HeadTenSourceElevenData
    (Z U T S P : List Nat) (a : Nat) : Prop where
  full_data : CompleteWordData Z U T S P a
  coefficient40 : a=3
  source37_head : Z.headD 0=10
  source43_head : S.headD 0=11
  source37_reverse : exitCarry Z.reverse 0=1
  target39_reverse : exitCarry U.reverse 1=0
  target41_reverse : exitCarry T.reverse 1=0
  literal_cut : ∃ s r v c k,
    s=exitCarry Z.tail.reverse 0 ∧
    r=exitCarry U.tail.reverse 1 ∧
    v=exitCarry (aligned Z.tail 1 0).reverse 0 ∧
    c=exitCarry (aligned U.tail 0 1).reverse 1 ∧
    k=exitCarry (aligned T 0 1).reverse 0 ∧
    s≤1 ∧ r≤1 ∧ v≤1 ∧ c≤1 ∧ k≤1 ∧ 1≤s+r ∧
    ((s=0 ∧ r=1) ∨ (s=1 ∧ r=0) ∨ (s=1 ∧ r=1)) ∧
    Z=10::Z.tail ∧ U=(4+s)::U.tail ∧
    T=(3+2*s+r)::T.tail ∧ S=11::S.tail ∧
    aligned Z 1 0=(1+s)::aligned Z.tail 1 0 ∧
    exitCarry (aligned Z 1 0).reverse 0=0 ∧
    aligned U 1 1=(9+2*s+r)::aligned U.tail 0 1 ∧
    exitCarry (aligned U 1 1).reverse 1=1 ∧
    exitCarry (12::aligned T 0 1).reverse 0=1 ∧
    phase38Scan (aligned Z.tail 1 0) 0 (1+s+v)=U.tail ∧
    paddedScan (aligned U.tail 0 1) 1 1 (2*s+r+c-1) 4=T.tail++[10] ∧
    paddedScan (aligned T 0 1) 1 0 (2+k) 2=S.tail++[4] ∧
    Terminal16State (T++[10,13]) 3 ∧
    Terminal16State (T.tail++[10,13]) (2*s+r)

/-- Full phase38/40/42 coupling for the remaining head10/source11 branch. -/
theorem phase37_head_ten_source_eleven
    (Z U T S P : List Nat) (a : Nat)
    (hData : CompleteWordData Z U T S P a)
    (hTen : Z.headD 0=10) (hEleven : S.headD 0=11) :
    HeadTenSourceElevenData Z U T S P a := by
  have hNotNine : S.headD 0≠9 := by
    intro hNine
    have hBad : (11 : Nat)=9 := hEleven.symm.trans hNine
    exact (by decide : ¬(11 : Nat)=9) hBad
  obtain ⟨hZReverse,hUReverse,ha,_⟩ :=
    phase38_phase44_source_nine_excluded_partition Z U T S P a hData hNotNine
  have hSWord : S=11::S.tail := head_word S 11 hData.nonempty43 hEleven
  let d := exitCarry T.reverse 1
  have hd : d≤1 := exit_bound T.reverse 1 (by decide)
    (fun x hx => hData.bounded41 x (List.mem_reverse.mp hx))
  let K := aligned T 0 1
  let k := exitCarry K.reverse 0
  have hk : k≤1 := exit_bound K.reverse 0 (by decide)
    (fun x hx => hData.image42_bounded x (List.mem_reverse.mp hx))
  obtain ⟨hPrefixDiv,hPrefixHead,hPrefixPad⟩ := twelve_prefix d k hd hk
  have hPrefix42 :
      ((2*(a+3)+exitCarry T.reverse 1)::aligned T 0 1)=(12+d)::K := by
    simpa only [ha] using
      (rfl : ((2*(3+3)+exitCarry T.reverse 1)::aligned T 0 1)=(12+d)::K)
  have hPrefix42Reverse : exitCarry ((12+d)::K).reverse 0=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry,k] using hPrefixDiv
  have hd0 : d=0 := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hData.map42
    rw [hPrefix42,hPrefix42Reverse,padded_scan_cons] at hh
    change (12+d)%10+9=(S++[4]).headD 0 at hh
    rw [hPrefixHead,hSWord,List.cons_append,List.headD_cons] at hh
    omega
  have hTReverse : exitCarry T.reverse 1=0 := hd0
  have hPrefix42Zero : exitCarry (12::K).reverse 0=1 := by
    simpa only [hd0,Nat.add_zero] using hPrefix42Reverse

  have hZWord : Z=10::Z.tail := head_word Z 10 hData.nonempty37 hTen
  have hZTail : bounded Z.tail := fun x hx => hData.bounded37 x
    (by rw [hZWord]; exact List.mem_cons_of_mem 10 hx)
  let s := exitCarry Z.tail.reverse 0
  have hs : s≤1 := exit_bound Z.tail.reverse 0 (by decide)
    (fun x hx => hZTail x (List.mem_reverse.mp hx))
  let G := aligned Z.tail 1 0
  have hFirst38 := (ten_source_arithmetic s 0 hs (by decide)).1
  have hImage38Word : aligned Z 1 0=(1+s)::G := by
    rw [hZWord,aligned_cons]
    change ((10+1)%10+(10+s)%10)::G=(1+s)::G
    rw [hFirst38]
  have hG : bounded G := fun x hx => hData.image38_bounded x
    (by rw [hImage38Word]; exact List.mem_cons_of_mem (1+s) hx)
  let v := exitCarry G.reverse 0
  have hv : v≤1 := exit_bound G.reverse 0 (by decide)
    (fun x hx => hG x (List.mem_reverse.mp hx))
  obtain ⟨_,hImage38Div,hForward38,hHead38,hPad38⟩ :=
    ten_source_arithmetic s v hs hv
  have hImage38Reverse : exitCarry (aligned Z 1 0).reverse 0=0 := by
    simpa only [hImage38Word,List.reverse_cons,exit_append,exitCarry,v]
      using hImage38Div
  have hFull38 : (4+s)::phase38Scan G 0 (1+s+v)=U := by
    have hh := hData.map38
    rw [hZReverse,hImage38Reverse,hImage38Word,phase38_scan_cons] at hh
    change ((1+s)%10+3)::phase38Scan G ((1+s)/10) ((1+s+v)%10)=U at hh
    simpa only [hForward38,hHead38,hPad38] using hh
  have hUHead : U.headD 0=4+s := by
    simpa only [List.headD_cons] using
      (congrArg (fun X : List Nat => X.headD 0) hFull38).symm
  have hUWord : U=(4+s)::U.tail := head_word U (4+s) hData.nonempty39 hUHead
  have hMap38Tail : phase38Scan G 0 (1+s+v)=U.tail :=
    congrArg List.tail hFull38

  have hUTail : bounded U.tail := fun x hx => hData.bounded39 x
    (by rw [hUWord]; exact List.mem_cons_of_mem (4+s) hx)
  let r := exitCarry U.tail.reverse 1
  have hr : r≤1 := exit_bound U.tail.reverse 1 (by decide)
    (fun x hx => hUTail x (List.mem_reverse.mp hx))
  let H := aligned U.tail 0 1
  obtain ⟨hFirst40,hForwardSource40⟩ := four_five_image s r hs hr
  have hImage40Word : aligned U 1 1=(9+2*s+r)::H := by
    rw [hUWord,aligned_cons]
    change ((4+s+1)%10+(4+s+r)%10)::
      aligned U.tail ((4+s+1)/10) 1=(9+2*s+r)::H
    rw [hFirst40,hForwardSource40]
  have hH : bounded H := fun x hx => hData.image40_bounded x
    (by rw [hImage40Word]; exact List.mem_cons_of_mem (9+2*s+r) hx)
  let c := exitCarry H.reverse 1
  have hc : c≤1 := exit_bound H.reverse 1 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have hImage40ReverseEq :
      exitCarry (aligned U 1 1).reverse 1=(9+2*s+r+c)/10 := by
    simp only [hImage40Word,List.reverse_cons,exit_append,exitCarry,c]
  have hTBase : T=T.headD 0::T.tail :=
    head_word T (T.headD 0) hData.nonempty41 rfl
  have hTHead :
      T.headD 0=(9+2*s+r)%10+3+(9+2*s+r+c)/10 := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hData.map40
    rw [ha,hImage40ReverseEq,hImage40Word,padded_scan_cons] at hh
    rw [hTBase,List.cons_append,List.headD_cons] at hh
    simpa only [List.headD_cons,Nat.add_zero,Nat.add_assoc] using hh.symm
  let b := exitCarry T.tail.reverse 1
  have hTQuotient : (T.headD 0+b)/10=0 := by
    have hh := hTReverse
    rw [hTBase,List.reverse_cons,exit_append,exitCarry] at hh
    exact hh
  have hSmall :
      (9+2*s+r)%10+3+(9+2*s+r+c)/10≤9 := by
    rw [←hTHead]
    exact zero_quotient_head (T.headD 0) b hTQuotient
  obtain ⟨hPositive,hRows,hForward40,hReflected40,hPad40,hScalarHead40⟩ :=
    small_output_classification s r c hs hr hc hSmall
  have hTHeadExact : T.headD 0=3+2*s+r := hTHead.trans hScalarHead40
  have hTWord : T=(3+2*s+r)::T.tail :=
    head_word T (3+2*s+r) hData.nonempty41 hTHeadExact
  have hImage40Reverse : exitCarry (aligned U 1 1).reverse 1=1 :=
    hImage40ReverseEq.trans hReflected40
  have hMap40Tail :
      paddedScan H 1 1 (2*s+r+c-1) 4=T.tail++[10] := by
    have hh := hData.map40
    rw [ha,hImage40ReverseEq,hImage40Word,padded_scan_cons] at hh
    rw [hTWord,List.cons_append] at hh
    have ht := (List.cons.inj hh).2
    change paddedScan H ((9+2*s+r)/10) 1 ((9+2*s+r+c)%10) 4=
      T.tail++[10] at ht
    simpa only [hForward40,hPad40] using ht
  have hMap42Tail : paddedScan K 1 0 (2+k) 2=S.tail++[4] := by
    have hh := hData.map42
    rw [ha,hTReverse] at hh
    change paddedScan (12::K) 0 0
      (8+exitCarry (12::K).reverse 0) 2=S++[4] at hh
    rw [hPrefix42Zero,padded_scan_cons] at hh
    change 11::paddedScan K 1 0 ((12+k)%10) 2=S++[4] at hh
    rw [hSWord,List.cons_append] at hh
    have ht := (List.cons.inj hh).2
    simpa only [hPrefixPad] using ht

  have hMap40State : T++[10]=paddedScan (aligned U 1 1) 0 1
      (3+exitCarry (aligned U 1 1).reverse 1) 4 := by
    simpa only [ha] using hData.map40.symm
  have hTState : Terminal16State (T++[10,13]) 3 := by
    have hh := padded_terminal16_state (aligned U 1 1) (T++[10]) 0 1
      (3+exitCarry (aligned U 1 1).reverse 1) 4 3
      hData.image40_bounded (by decide) (by decide) (by decide)
      rfl hMap40State
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
  have hTailState :
      Terminal16State (T.tail++[10,13]) (2*s+r) := by
    have hConsState :
        Terminal16State ((3+2*s+r)::(T.tail++[10,13])) 3 := by
      have hh := hTState
      rw [hTWord,List.cons_append] at hh
      exact hh
    have hh := terminal16_normal_step (T.tail++[10,13]) 3 (3+2*s+r)
      hConsState (by omega) (by omega)
    have hSub : (3+2*s+r)-3=2*s+r := by omega
    simpa only [hSub] using hh

  refine
    { full_data := hData
      coefficient40 := ha
      source37_head := hTen
      source43_head := hEleven
      source37_reverse := hZReverse
      target39_reverse := hUReverse
      target41_reverse := hTReverse
      literal_cut := ?_ }
  exact ⟨s,r,v,c,k,rfl,rfl,rfl,rfl,rfl,hs,hr,hv,hc,hk,hPositive,hRows,
    hZWord,hUWord,hTWord,hSWord,hImage38Word,hImage38Reverse,hImage40Word,
    hImage40Reverse,hPrefix42Zero,hMap38Tail,hMap40Tail,hMap42Tail,
    hTState,hTailState⟩

end B581DPhaseThirtySevenTenSourceEleven
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581DPhaseThirtySevenTenSourceEleven.phase37_head_ten_source_eleven
