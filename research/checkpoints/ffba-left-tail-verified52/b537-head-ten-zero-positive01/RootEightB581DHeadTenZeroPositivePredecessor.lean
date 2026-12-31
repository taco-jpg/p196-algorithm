import P196.UniformCapLeftTailDynamics.RootEightB581DHeadTenSourceElevenEarlierCut

/-! The zero/positive phase37/39 tail arm has three correlated SAME-word
predecessor cases. Full earlier/later records and literal borders are retained.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThirtyNinePrefixFilters
open PhaseTwentyTwentyFourSixTenSourcePeeling
open B581DHeadTenSourceElevenEarlierCut B581DPhaseThirtySevenTenSourceEleven
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DHeadTenZeroPositivePredecessor

private theorem head_word (X : List Nat) (n : Nat)
    (hX : X≠[]) (hn : X.headD 0=n) : X=n::X.tail := by
  cases X with
  | nil => exact False.elim (hX rfl)
  | cons x A => exact congrArg (fun k : Nat => k::A) hn

private theorem phase36_head_lower (g q x : Nat)
    (hX : x=g%10+(4+(g+q)/10)) : 4≤x := by omega

private theorem zero_positive_head_cases
    (x e v r j m : Nat) (hx4 : 4≤x)
    (he : e≤1) (hv : v≤1) (hr : r≤1)
    (hX : (x+e)/10=0)
    (hJ : j=(x+1)%10+(x+e)%10)
    (hM : m=j%10+(1+(j+v)/10))
    (hOut : (m+r)/10=1) : x=4 ∨ x=8 ∨ x=9 := by
  have hx9 : x≤9 := by
    clear hJ hM hOut
    omega
  by_cases hFour : x=4
  · exact Or.inl hFour
  · by_cases hEight : 8≤x
    · exact Or.inr (by clear hJ hM hOut; omega)
    · have hx5 : 5≤x := by clear hJ hM hOut; omega
      have hx7 : x≤7 := by clear hJ hM hOut; omega
      have hFirst : (x+1)%10=x+1 := by omega
      have hSecond : (x+e)%10=x+e := by omega
      rw [hFirst,hSecond] at hJ
      have hj11 : 11≤j := by omega
      have hj16 : j≤16 := by omega
      have hDiv : (j+v)/10=1 := by omega
      have hMod : j%10=j-10 := by omega
      rw [hDiv,hMod] at hM
      have hm8 : m≤8 := by omega
      have hZero : (m+r)/10=0 := by omega
      exact False.elim ((by decide : (0 : Nat)≠1)
        (hZero.symm.trans hOut))

private theorem phase36_three_rows (b beta q g x : Nat)
    (hb9 : 9≤b) (hb14 : b≤14) (hbNotTen : b≠10)
    (hBeta : beta≤1) (hq : q≤1)
    (hB : (b+beta)/10=1)
    (hG : g=(b+1)%10+(b+beta)%10)
    (hX : x=g%10+(4+(g+q)/10))
    (hCases : x=4 ∨ x=8 ∨ x=9) :
    (b=9 ∧ beta=1 ∧ g=0 ∧ x=4) ∨
    (b=11 ∧ beta=1 ∧ g=4 ∧ x=8) ∨
    (b=12 ∧ beta=0 ∧ g=5 ∧ x=9) := by
  by_cases hNine : b=9
  · have hBetaOne : beta=1 := by
      clear hG hX hCases
      omega
    have hGZero : g=0 := by
      simpa only [hNine,hBetaOne,Nat.reduceAdd,Nat.reduceMod] using hG
    have hDiv : q/10=0 := by omega
    have hFour : x=4 := by
      simpa only [hGZero,Nat.reduceMod,Nat.zero_add,hDiv,Nat.reduceAdd] using hX
    exact Or.inl ⟨hNine,hBetaOne,hGZero,hFour⟩
  · have hb11 : 11≤b := by omega
    have hFirst : (b+1)%10=b-9 := by omega
    have hSecond : (b+beta)%10=b+beta-10 := by omega
    rw [hFirst,hSecond] at hG
    have hg3 : 3≤g := by omega
    have hg10 : g≤10 := by omega
    by_cases hSmall : g≤8
    · have hMod : g%10=g := by omega
      have hDiv : (g+q)/10=0 := by omega
      rw [hMod,hDiv] at hX
      rcases hCases with hFour | hEight | hNineX
      · omega
      · exact Or.inr (Or.inl ⟨by omega,by omega,by omega,hEight⟩)
      · exact Or.inr (Or.inr ⟨by omega,by omega,by omega,hNineX⟩)
    · have hLarge : g=9 ∨ g=10 := by omega
      rcases hLarge with hGNine | hGTen
      · have hx13 : 13≤x := by
          rw [hGNine] at hX
          simp only [Nat.reduceMod] at hX
          omega
        rcases hCases with h | h | h <;> omega
      · have hDiv : (10+q)/10=1 := by omega
        have hFive : x=5 := by
          simpa only [hGTen,Nat.reduceMod,hDiv,Nat.reduceAdd] using hX
        rcases hCases with h | h | h <;> omega

private theorem phase34_predecessors (v delta b : Nat)
    (hv6 : 6≤v) (hv8 : v≤8) (hDelta : delta≤1)
    (hHead : b=2*v+delta-3) :
    (b=9 → v=6 ∧ delta=0) ∧
    (b=11 → v=7 ∧ delta=0) ∧
    (b=12 → v=7 ∧ delta=1) := by
  constructor
  · intro h
    constructor <;> omega
  · constructor
    · intro h
      constructor <;> omega
    · intro h
      constructor <;> omega

private theorem phase32_predecessors (w c v g y : Nat)
    (hw15 : 15≤w) (hw16 : w≤16) (hc : c≤1) (hv : v≤1)
    (hG : g=(w+1)%10+(w+c)%10)
    (hHead : g%10+(3+(g+v)/10)=y) :
    (y=6 → w=15 ∧ c=1) ∧ (y=7 → w=16 ∧ c=0) := by
  have hFirst : (w+1)%10=w-9 := by omega
  have hSecond : (w+c)%10=w+c-10 := by omega
  rw [hFirst,hSecond] at hG
  have hg11 : 11≤g := by omega
  have hg14 : g≤14 := by omega
  have hDiv : (g+v)/10=1 := by omega
  have hMod : g%10=g-10 := by omega
  rw [hDiv,hMod] at hHead
  constructor <;> intro h <;> constructor <;> omega

private theorem rows_image (b beta g x : Nat)
    (h : (b=9 ∧ beta=1 ∧ g=0 ∧ x=4) ∨
      (b=11 ∧ beta=1 ∧ g=4 ∧ x=8) ∨
      (b=12 ∧ beta=0 ∧ g=5 ∧ x=9)) :
    g≤5 ∧ g=x-4 := by
  rcases h with ⟨_,_,hg,hx⟩ | ⟨_,_,hg,hx⟩ | ⟨_,_,hg,hx⟩ <;>
    constructor <;> omega

private theorem phase38_tail_head_cases
    (Z U T S L : List Nat) (a : Nat)
    (hLate : HeadTenSourceElevenData Z U T S L a)
    (hZ : exitCarry Z.tail.reverse 0=0)
    (hU : exitCarry U.tail.reverse 1=1)
    (hENe : Z.tail≠[]) (hx4 : 4≤Z.tail.headD 0) :
    Z.tail.headD 0=4 ∨ Z.tail.headD 0=8 ∨ Z.tail.headD 0=9 := by
  obtain ⟨s,r,v,c,k,hsDef,hrDef,hvDef,hcDef,hkDef,hsBound,hrBound,
    hvBound,hcBound,hkBound,hPositive,hCases,hZWord,hUWord,hTWord,hSWord,
    hImageZ,hImageZR,hImageU,hImageUR,hImage42,hMap38,hMap40,hMap42,
    hState41,hTailState41⟩ := hLate.literal_cut
  let x := Z.tail.headD 0
  have hEWord : Z.tail=x::Z.tail.tail := head_word Z.tail x hENe rfl
  have hTailBound : bounded Z.tail.tail := fun y hy =>
    hLate.full_data.bounded37 y
      (List.mem_of_mem_tail (List.mem_of_mem_tail hy))
  let e := exitCarry Z.tail.tail.reverse 0
  have he : e≤1 := exit_bound Z.tail.tail.reverse 0 (by decide)
    (fun y hy => hTailBound y (List.mem_reverse.mp hy))
  have hX : (x+e)/10=0 := by
    have hh := hZ
    rw [hEWord,List.reverse_cons,exit_append] at hh
    exact hh
  let j := (x+1)%10+(x+e)%10
  let K := aligned Z.tail.tail ((x+1)/10) 0
  have hImageE : aligned Z.tail 1 0=j::K := by
    rw [hEWord,aligned_cons]
  have hImageTail : bounded (aligned Z.tail 1 0) := fun y hy =>
    hLate.full_data.image38_bounded y
      (by rw [hImageZ]; exact List.mem_cons_of_mem (1+s) hy)
  have hK : bounded K := fun y hy => hImageTail y
    (by rw [hImageE]; exact List.mem_cons_of_mem j hy)
  let v0 := exitCarry K.reverse 0
  have hv0 : v0≤1 := exit_bound K.reverse 0 (by decide)
    (fun y hy => hK y (List.mem_reverse.mp hy))
  have hImageReverse : exitCarry (aligned Z.tail 1 0).reverse 0=(j+v0)/10 := by
    rw [hImageE,List.reverse_cons,exit_append]
  have hs0 : s=0 := hsDef.trans hZ
  have hvEq : v=(j+v0)/10 := hvDef.trans hImageReverse
  let m := j%10+(1+(j+v0)/10)
  let R := phase38Scan K (j/10) ((j+v0)%10)
  have hFull : m::R=U.tail := by
    have hh := hMap38
    rw [hs0,hvEq,hImageE,phase38_scan_cons] at hh
    exact hh
  have hR : bounded R := fun y hy => hLate.full_data.bounded39 y
    (List.mem_of_mem_tail
      (by rw [←hFull]; exact List.mem_cons_of_mem m hy))
  let ro := exitCarry R.reverse 1
  have hro : ro≤1 := exit_bound R.reverse 1 (by decide)
    (fun y hy => hR y (List.mem_reverse.mp hy))
  have hOut : (m+ro)/10=1 := by
    have hh := hU
    rw [←hFull,List.reverse_cons,exit_append] at hh
    exact hh
  exact zero_positive_head_cases x e v0 ro j m hx4 he hv0 hro hX rfl rfl hOut

structure ZeroPositivePredecessorData
    (W V P Z U T S L : List Nat) (a : Nat) : Prop where
  earlier : EarlierHeadTenSourceElevenData W V P Z U T S L a
  tail37_reverse : exitCarry Z.tail.reverse 0=0
  tail39_reverse : exitCarry U.tail.reverse 1=1
  head33_cases : V.tail.headD 0=6 ∨ V.tail.headD 0=7
  head35_cases : P.tail.headD 0=9 ∨ P.tail.headD 0=11 ∨ P.tail.headD 0=12
  head37_cases : Z.tail.headD 0=4 ∨ Z.tail.headD 0=8 ∨ Z.tail.headD 0=9
  correlated_predecessors :
    (W.tail.headD 0=15 ∧ exitCarry W.tail.tail.reverse 0=1 ∧
      V.tail.headD 0=6 ∧ exitCarry V.tail.tail.reverse 1=0 ∧
      P.tail.headD 0=9 ∧ exitCarry P.tail.tail.reverse 1=1 ∧ Z.tail.headD 0=4) ∨
    (W.tail.headD 0=16 ∧ exitCarry W.tail.tail.reverse 0=0 ∧
      V.tail.headD 0=7 ∧ exitCarry V.tail.tail.reverse 1=0 ∧
      P.tail.headD 0=11 ∧ exitCarry P.tail.tail.reverse 1=1 ∧ Z.tail.headD 0=8) ∨
    (W.tail.headD 0=16 ∧ exitCarry W.tail.tail.reverse 0=0 ∧
      V.tail.headD 0=7 ∧ exitCarry V.tail.tail.reverse 1=1 ∧
      P.tail.headD 0=12 ∧ exitCarry P.tail.tail.reverse 1=0 ∧ Z.tail.headD 0=9)
  image36 : aligned P.tail 1 1=
    (Z.tail.headD 0-4)::aligned P.tail.tail 1 1
  phase36_residual : ∃ q,
    q=exitCarry (aligned P.tail.tail 1 1).reverse 0 ∧ q≤1 ∧
    paddedScan (aligned P.tail.tail 1 1) 0 0 (Z.tail.headD 0-4+q) 2=
      Z.tail.tail++[4]
  state31 : Terminal16State (W.tail.tail++[10]) (W.tail.headD 0-8)
  state33 : Terminal16State (V.tail.tail++[16,16]) (V.tail.headD 0-3)
  state35 : Terminal16State (P.tail.tail++[10,13]) (P.tail.headD 0-6)

/-- The zero/positive tail arm forces three correlated predecessor rows.
Every inherited complete word, map, bound and terminal state remains available. -/
theorem phase37_ten_zero_positive_predecessor
    (W V P Z U T S L : List Nat) (a : Nat)
    (hData : EarlierHeadTenSourceElevenData W V P Z U T S L a)
    (hZ : exitCarry Z.tail.reverse 0=0)
    (hU : exitCarry U.tail.reverse 1=1) :
    ZeroPositivePredecessorData W V P Z U T S L a := by
  have hEarly := hData.earlier.earlier
  let b := P.tail.headD 0
  have hb9 : 9≤b := hData.phase35_tail_bounds.1
  have hb14 : b≤14 := hData.phase35_tail_bounds.2
  have hbNotTen : b≠10 := hData.phase35_tail_not_ten
  have hBWord : P.tail=b::P.tail.tail :=
    head_word P.tail b hData.phase35_tail_nonempty rfl
  have hBTail : bounded P.tail.tail := fun y hy =>
    hEarly.tail35_bounded y (List.mem_of_mem_tail hy)
  let beta := exitCarry P.tail.tail.reverse 1
  have hBeta : beta≤1 := exit_bound P.tail.tail.reverse 1 (by decide)
    (fun y hy => hBTail y (List.mem_reverse.mp hy))
  have hBReverse : (b+beta)/10=1 := by
    have hh := hData.phase35_tail_reverse
    rw [hBWord,List.reverse_cons,exit_append] at hh
    exact hh
  let g := (b+1)%10+(b+beta)%10
  let G := aligned P.tail.tail 1 1
  have hForward : (b+1)/10=1 := by omega
  have hImageB : aligned P.tail 1 1=g::G := by
    rw [hBWord,aligned_cons]
    change g::aligned P.tail.tail ((b+1)/10) 1=g::G
    rw [hForward]
  have hGBound : bounded G := fun y hy => hEarly.image36_tail_bounded y
    (by rw [hImageB]; exact List.mem_cons_of_mem g hy)
  let q := exitCarry G.reverse 0
  have hq : q≤1 := exit_bound G.reverse 0 (by decide)
    (fun y hy => hGBound y (List.mem_reverse.mp hy))
  have hImageBReverse :
      exitCarry (aligned P.tail 1 1).reverse 0=(g+q)/10 := by
    rw [hImageB,List.reverse_cons,exit_append]
  have hENe : Z.tail≠[] := by
    intro hNil
    have hh := congrArg List.length hEarly.phase36_tail_map
    simp only [padded_scan_length,aligned_length,hNil,List.length_append,
      List.length_cons,List.length_nil,Nat.reduceAdd] at hh
    have hBEmpty : P.tail=[] := List.length_eq_zero.mp (by omega)
    exact hData.phase35_tail_nonempty hBEmpty
  let x := Z.tail.headD 0
  have hEWord : Z.tail=x::Z.tail.tail := head_word Z.tail x hENe rfl
  have hMap36 := hEarly.phase36_tail_map
  rw [hData.earlier.target33_reverse,hData.phase35_tail_reverse,
    hImageBReverse,hImageB,padded_scan_cons] at hMap36
  have hX : x=g%10+(4+(g+q)/10) := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hMap36
    rw [hEWord] at hh
    exact hh.symm
  have hx4 : 4≤x := phase36_head_lower g q x hX
  have hXCases : x=4 ∨ x=8 ∨ x=9 :=
    phase38_tail_head_cases Z U T S L a hData.later hZ hU hENe hx4
  have hRows :
      (b=9 ∧ beta=1 ∧ g=0 ∧ x=4) ∨
      (b=11 ∧ beta=1 ∧ g=4 ∧ x=8) ∨
      (b=12 ∧ beta=0 ∧ g=5 ∧ x=9) :=
    phase36_three_rows b beta q g x hb9 hb14 hbNotTen hBeta hq
      hBReverse rfl hX hXCases
  have hGSmall : g≤5 := (rows_image b beta g x hRows).1
  have hGExact : g=x-4 := (rows_image b beta g x hRows).2
  have hImage36 : aligned P.tail 1 1=(x-4)::aligned P.tail.tail 1 1 := by
    simpa only [hGExact] using hImageB
  have hDiv : (g+0)/10=0 := by omega
  have hMod : (g+q)%10=g+q := by omega
  have hResidual36 :
      paddedScan G 0 0 (x-4+q) 2=Z.tail.tail++[4] := by
    have hh := congrArg List.tail hMap36
    change paddedScan G ((g+0)/10) 0 ((g+q)%10) 2=
      (Z.tail++[4]).tail at hh
    rw [hEWord,hDiv,hMod] at hh
    simpa only [List.cons_append,List.tail_cons,hGExact] using hh

  let v := V.tail.headD 0
  let delta := exitCarry V.tail.tail.reverse 1
  have hVTail : bounded V.tail.tail := fun y hy =>
    hEarly.tail33_bounded y (List.mem_of_mem_tail hy)
  have hDelta : delta≤1 := exit_bound V.tail.tail.reverse 1 (by decide)
    (fun y hy => hVTail y (List.mem_reverse.mp hy))
  have hVRows := phase34_predecessors v delta b
    hData.phase33_tail_bounds.1 hData.phase33_tail_bounds.2 hDelta
    hData.exact_phase34_head
  have hVNe : V.tail≠[] := by
    intro hNil
    have hBad : (6 : Nat)≤0 := by
      simpa only [hNil,List.headD_nil] using hData.phase33_tail_bounds.1
    exact (by decide : ¬(6 : Nat)≤0) hBad
  have hVWord : V.tail=v::V.tail.tail := head_word V.tail v hVNe rfl
  let w := W.tail.headD 0
  have hw15 : 15≤w := hData.earlier.source31_lower
  have hw16 : w≤16 := hData.earlier.source31_upper
  have hWNe : W.tail≠[] := by
    intro hNil
    have hBad : (15 : Nat)≤0 := by
      simpa only [w,hNil,List.headD_nil] using hw15
    exact (by decide : ¬(15 : Nat)≤0) hBad
  have hWWord : W.tail=w::W.tail.tail := head_word W.tail w hWNe rfl
  have hWTail : bounded W.tail.tail := fun y hy =>
    hEarly.tail31_bounded y (List.mem_of_mem_tail hy)
  let c := exitCarry W.tail.tail.reverse 0
  have hc : c≤1 := exit_bound W.tail.tail.reverse 0 (by decide)
    (fun y hy => hWTail y (List.mem_reverse.mp hy))
  let gw := (w+1)%10+(w+c)%10
  let K := aligned W.tail.tail ((w+1)/10) 0
  have hImageW : aligned W.tail 1 0=gw::K := by
    rw [hWWord,aligned_cons]
  have hK : bounded K := fun y hy => hEarly.image32_tail_bounded y
    (by rw [hImageW]; exact List.mem_cons_of_mem gw hy)
  let vw := exitCarry K.reverse 0
  have hvw : vw≤1 := exit_bound K.reverse 0 (by decide)
    (fun y hy => hK y (List.mem_reverse.mp hy))
  have hImageWReverse :
      exitCarry (aligned W.tail 1 0).reverse 0=(gw+vw)/10 := by
    rw [hImageW,List.reverse_cons,exit_append]
  have hWScalar : gw%10+(3+(gw+vw)/10)=v := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hEarly.phase32_tail_map
    rw [hImageWReverse,hImageW,padded_scan_cons,hVWord] at hh
    exact hh
  have hWRows := phase32_predecessors w c vw gw v
    hw15 hw16 hc hvw rfl hWScalar
  have hCorrelated :
      (w=15 ∧ c=1 ∧ v=6 ∧ delta=0 ∧ b=9 ∧ beta=1 ∧ x=4) ∨
      (w=16 ∧ c=0 ∧ v=7 ∧ delta=0 ∧ b=11 ∧ beta=1 ∧ x=8) ∨
      (w=16 ∧ c=0 ∧ v=7 ∧ delta=1 ∧ b=12 ∧ beta=0 ∧ x=9) := by
    rcases hRows with ⟨hb,hBeta,_,hx⟩ | ⟨hb,hBeta,_,hx⟩ | ⟨hb,hBeta,_,hx⟩
    · obtain ⟨hv,hDelta⟩ := hVRows.1 hb
      obtain ⟨hw,hc⟩ := hWRows.1 hv
      exact Or.inl ⟨hw,hc,hv,hDelta,hb,hBeta,hx⟩
    · obtain ⟨hv,hDelta⟩ := hVRows.2.1 hb
      obtain ⟨hw,hc⟩ := hWRows.2 hv
      exact Or.inr (Or.inl ⟨hw,hc,hv,hDelta,hb,hBeta,hx⟩)
    · obtain ⟨hv,hDelta⟩ := hVRows.2.2 hb
      obtain ⟨hw,hc⟩ := hWRows.2 hv
      exact Or.inr (Or.inr ⟨hw,hc,hv,hDelta,hb,hBeta,hx⟩)
  have hVCases : v=6 ∨ v=7 := by
    rcases hCorrelated with ⟨_,_,hv,_,_,_,_⟩ |
      ⟨_,_,hv,_,_,_,_⟩ | ⟨_,_,hv,_,_,_,_⟩
    · exact Or.inl hv
    · exact Or.inr hv
    · exact Or.inr hv
  have hBCases : b=9 ∨ b=11 ∨ b=12 := by
    rcases hRows with ⟨hb,_,_,_⟩ | ⟨hb,_,_,_⟩ | ⟨hb,_,_,_⟩
    · exact Or.inl hb
    · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr hb)

  have hStateW : Terminal16State (W.tail.tail++[10]) (w-8) := by
    have hh := hEarly.tail31_state
    rw [hWWord,List.cons_append] at hh
    exact terminal16_normal_step (W.tail.tail++[10]) 8 w hh (by omega) (by omega)
  have hStateV : Terminal16State (V.tail.tail++[16,16]) (v-3) := by
    have hh := hEarly.tail33_state
    rw [hVWord,List.cons_append] at hh
    exact terminal16_normal_step (V.tail.tail++[16,16]) 3 v hh
      (by have hv := hData.phase33_tail_bounds.1; omega)
      (by have hv := hData.phase33_tail_bounds.2; omega)
  have hStateP : Terminal16State (P.tail.tail++[10,13]) (b-6) := by
    have hh : Terminal16State (P.tail++[10,13]) 6 := by
      simpa only [hData.earlier.target33_reverse,Nat.add_zero] using hEarly.tail35_state
    rw [hBWord,List.cons_append] at hh
    exact terminal16_normal_step (P.tail.tail++[10,13]) 6 b hh (by omega) (by omega)
  exact ⟨hData,hZ,hU,hVCases,hBCases,hXCases,hCorrelated,hImage36,
    ⟨q,rfl,hq,hResidual36⟩,hStateW,hStateV,hStateP⟩

end B581DHeadTenZeroPositivePredecessor
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581DHeadTenZeroPositivePredecessor.phase37_ten_zero_positive_predecessor
