import P196.UniformCapLeftTailDynamics.RootEightB581DPhaseThirtyEightFortyFourSourcePartition

/-! Complete phase38/40/42 propagation of the literal phase37 prefix [11,13].
The entire prior23-field record is retained; no scalar port is assumed.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThirtyNinePrefixFilters
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open B581DPhaseThirtyEightFortyFourSourcePartition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DElevenThirteenSourceTwelve

private theorem thirteen_prefix_decimal
    (r q : Nat) (hr : r≤1) (hq : q≤1) :
    (13+r)/10=1 ∧ (13+r)%10=3+r ∧
    (7+r)/10=0 ∧ (7+r)%10=7+r ∧
    (7+r+q)/10=0 ∧ (7+r+q)%10=7+r+q := by
  have hrCases : r=0 ∨ r=1 := by omega
  have hqCases : q=0 ∨ q=1 := by omega
  rcases hrCases with rfl|rfl <;>
    rcases hqCases with rfl|rfl <;> decide

private theorem large_head_reverse
    (x c : Nat) (hx0 : 10≤x) (hx1 : x≤17) (hc : c≤1) :
    (x+c)/10=1 := by omega

private theorem high_image_remainders
    (c : Nat) (hc : c≤1) :
    (16+c)%10=6+c ∧ (13+c)%10=3+c := by
  have hCases : c=0 ∨ c=1 := by omega
  rcases hCases with rfl|rfl <;> decide

structure ElevenThirteenContinuationData
    (D U T S P : List Nat) : Prop where
  full_data : CompleteWordData (11::13::D) U T S P 3
  source37_reverse : exitCarry (11::13::D).reverse 0=1
  target39_reverse : exitCarry U.reverse 1=0
  target41_reverse : exitCarry T.reverse 1=1
  source43_head : S.headD 0=12
  literal_cut : ∃ r q U0 T0 S0,
    r=exitCarry D.reverse 0 ∧
    q=exitCarry (aligned D 1 0).reverse 0 ∧ r≤1 ∧ q≤1 ∧
    U=7::(11+r)::U0 ∧ T=10::T0 ∧ S=12::S0 ∧
    phase38Scan (aligned D 1 0) 0 (7+r+q)=U0 ∧
    paddedScan (aligned ((11+r)::U0) 0 1) 1 1
      (6+exitCarry (aligned ((11+r)::U0) 0 1).reverse 1) 4=T0++[10] ∧
    paddedScan (aligned T 0 1) 1 0
      (3+exitCarry (aligned T 0 1).reverse 0) 2=S0++[4]

theorem phase37_eleven_thirteen_source_twelve
    (D U T S P : List Nat)
    (hData : CompleteWordData (11::13::D) U T S P 3) :
    ElevenThirteenContinuationData D U T S P := by
  have hD : bounded D := fun x hx => hData.bounded37 x
    (List.mem_cons_of_mem 11 (List.mem_cons_of_mem 13 hx))
  let r := exitCarry D.reverse 0
  have hr : r≤1 := exit_bound D.reverse 0 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have h13Reverse : (13+r)/10=1 :=
    large_head_reverse 13 r (by decide) (by decide) hr
  have h13Mod : (13+r)%10=3+r :=
    (thirteen_prefix_decimal r 0 hr (by decide)).2.1
  have hTail37Reverse : exitCarry (13::D).reverse 0=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry,r] using h13Reverse
  have hZReverse : exitCarry (11::13::D).reverse 0=1 := by
    simp only [List.reverse_cons,exit_append,exitCarry]
    change (11+(13+r)/10)/10=1
    simpa only [h13Reverse]
  let G := aligned D 1 0
  have hTailImage : aligned (13::D) 1 0=(7+r)::G := by
    rw [aligned_cons]
    change ((13+1)%10+(13+r)%10)::G=(7+r)::G
    simp only [Nat.reduceAdd,Nat.reduceMod,h13Mod]
    have hSum : 4+(3+r)=7+r := by omega
    rw [hSum]
  have hImage38Word : aligned (11::13::D) 1 0=4::(7+r)::G := by
    rw [aligned_cons,hTail37Reverse]
    change 4::aligned (13::D) 1 0=4::(7+r)::G
    rw [hTailImage]
  have hG : bounded G := fun x hx => hData.image38_bounded x
    (by rw [hImage38Word]
        exact List.mem_cons_of_mem 4 (List.mem_cons_of_mem (7+r) hx))
  let q := exitCarry G.reverse 0
  have hq : q≤1 := exit_bound G.reverse 0 (by decide)
    (fun x hx => hG x (List.mem_reverse.mp hx))
  obtain ⟨_,_,h7Div,h7Mod,h7SumDiv,h7SumMod⟩ :=
    thirteen_prefix_decimal r q hr hq
  have hTailImageReverse : exitCarry ((7+r)::G).reverse 0=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry,q] using h7SumDiv
  have hImage38Reverse : exitCarry (aligned (11::13::D) 1 0).reverse 0=0 := by
    rw [hImage38Word]
    simp only [List.reverse_cons,exit_append,exitCarry]
    change (4+(7+r+q)/10)/10=0
    simpa only [h7SumDiv]
  have hScan38 :
      phase38Scan (4::(7+r)::G) 0 3=
        7::(11+r)::phase38Scan G 0 (7+r+q) := by
    rw [phase38_scan_cons]
    simp only [Nat.add_zero,Nat.reduceMod,Nat.reduceDiv,hTailImageReverse,
      Nat.reduceAdd]
    rw [phase38_scan_cons]
    change 7::((7+r)%10+4)::phase38Scan G ((7+r)/10)
      ((7+r+q)%10)=7::(11+r)::phase38Scan G 0 (7+r+q)
    rw [h7Mod,h7Div,h7SumMod]
    have hSecond : 7+r+4=11+r := by omega
    rw [hSecond]
  let U0 := phase38Scan G 0 (7+r+q)
  have hUWord : U=7::(11+r)::U0 := by
    have hh := hData.map38
    rw [hZReverse,hImage38Reverse,hImage38Word] at hh
    exact (hScan38.symm.trans hh).symm
  have hU0 : bounded U0 := fun x hx => hData.bounded39 x
    (by rw [hUWord]
        exact List.mem_cons_of_mem 7 (List.mem_cons_of_mem (11+r) hx))
  let u := exitCarry U0.reverse 1
  have hu : u≤1 := exit_bound U0.reverse 1 (by decide)
    (fun x hx => hU0 x (List.mem_reverse.mp hx))
  have hTail39Quotient : (11+r+u)/10=1 :=
    large_head_reverse (11+r) u (by omega) (by omega) hu
  have hTail39Reverse : exitCarry ((11+r)::U0).reverse 1=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry,u] using hTail39Quotient
  have hUReverse : exitCarry U.reverse 1=0 := by
    rw [hUWord]
    simp only [List.reverse_cons,exit_append,exitCarry]
    change (7+(11+r+u)/10)/10=0
    simpa only [hTail39Quotient]
  let H := aligned ((11+r)::U0) 0 1
  have hImage40Word : aligned U 1 1=16::H := by
    simpa only [hUWord,aligned_cons,hTail39Reverse,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,H]
  have hH : bounded H := fun x hx => hData.image40_bounded x
    (by rw [hImage40Word]; exact List.mem_cons_of_mem 16 hx)
  let c := exitCarry H.reverse 1
  have hc : c≤1 := exit_bound H.reverse 1 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have h16Div : (16+c)/10=1 :=
    large_head_reverse 16 c (by decide) (by decide) hc
  have h16Mod : (16+c)%10=6+c := (high_image_remainders c hc).1
  have hImage40Reverse : exitCarry (aligned U 1 1).reverse 1=1 := by
    simpa only [hImage40Word,List.reverse_cons,exit_append,exitCarry,c]
      using h16Div
  have hMap40 :
      10::paddedScan H 1 1 (6+c) 4=T++[10] := by
    have hh := hData.map40
    rw [hImage40Reverse,hImage40Word,padded_scan_cons] at hh
    simpa only [Nat.add_zero,Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd,h16Mod]
      using hh
  obtain ⟨t,T0,hTShape⟩ : ∃ t T0, T=t::T0 := by
    cases T with
    | nil => exact False.elim (hData.nonempty41 rfl)
    | cons t T0 => exact ⟨t,T0,rfl⟩
  have hMap40Cons :
      10::paddedScan H 1 1 (6+c) 4=t::(T0++[10]) := by
    simpa only [hTShape,List.cons_append] using hMap40
  have ht : t=10 := (List.cons.inj hMap40Cons).1.symm
  have hTWord : T=10::T0 := by simpa only [ht] using hTShape
  have hMap40Tail : paddedScan H 1 1 (6+c) 4=T0++[10] :=
    (List.cons.inj hMap40Cons).2
  have hT0 : bounded T0 := fun x hx => hData.bounded41 x
    (by rw [hTWord]; exact List.mem_cons_of_mem 10 hx)
  let v := exitCarry T0.reverse 1
  have hv : v≤1 := exit_bound T0.reverse 1 (by decide)
    (fun x hx => hT0 x (List.mem_reverse.mp hx))
  have hTQuotient : (10+v)/10=1 :=
    large_head_reverse 10 v (by decide) (by decide) hv
  have hTReverse : exitCarry T.reverse 1=1 := by
    simpa only [hTWord,List.reverse_cons,exit_append,exitCarry,v] using hTQuotient
  let K := aligned T 0 1
  let k := exitCarry K.reverse 0
  have hk : k≤1 := exit_bound K.reverse 0 (by decide)
    (fun x hx => hData.image42_bounded x (List.mem_reverse.mp hx))
  have h13Div : (13+k)/10=1 :=
    large_head_reverse 13 k (by decide) (by decide) hk
  have h13ModK : (13+k)%10=3+k := (high_image_remainders k hk).2
  have hImage42Reverse : exitCarry (13::K).reverse 0=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry,k] using h13Div
  have hMap42 : 12::paddedScan K 1 0 (3+k) 2=S++[4] := by
    have hh := hData.map42
    rw [hTReverse] at hh
    change paddedScan (13::K) 0 0
      (8+exitCarry (13::K).reverse 0) 2=S++[4] at hh
    rw [hImage42Reverse,padded_scan_cons] at hh
    simpa only [Nat.add_zero,Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd,h13ModK]
      using hh
  obtain ⟨s,S0,hSShape⟩ : ∃ s S0, S=s::S0 := by
    cases S with
    | nil => exact False.elim (hData.nonempty43 rfl)
    | cons s S0 => exact ⟨s,S0,rfl⟩
  have hMap42Cons : 12::paddedScan K 1 0 (3+k) 2=s::(S0++[4]) := by
    simpa only [hSShape,List.cons_append] using hMap42
  have hs : s=12 := (List.cons.inj hMap42Cons).1.symm
  have hSWord : S=12::S0 := by simpa only [hs] using hSShape
  have hMap42Tail : paddedScan K 1 0 (3+k) 2=S0++[4] :=
    (List.cons.inj hMap42Cons).2
  refine
    { full_data := hData
      source37_reverse := hZReverse
      target39_reverse := hUReverse
      target41_reverse := hTReverse
      source43_head := by simp only [hSWord,List.headD_cons]
      literal_cut := ?_ }
  exact ⟨r,q,U0,T0,S0,rfl,rfl,hr,hq,hUWord,hTWord,hSWord,rfl,
    hMap40Tail,hMap42Tail⟩

end B581DElevenThirteenSourceTwelve
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581DElevenThirteenSourceTwelve.phase37_eleven_thirteen_source_twelve
