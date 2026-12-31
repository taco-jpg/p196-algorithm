import P196.UniformCapLeftTailDynamics.RootEightB581DHeadTenSourceElevenEarlierCut

/-! The complete-word double-positive phase37/39 tail arm forces strict SAME
phase31/33/35 predecessor prefixes. Complete earlier/later data are retained.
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
namespace B581DHeadTenDoublePositivePredecessor

private theorem head_word (X : List Nat) (n : Nat)
    (hX : X≠[]) (hn : X.headD 0=n) : X=n::X.tail := by
  cases X with
  | nil => exact False.elim (hX rfl)
  | cons x A => exact congrArg (fun k : Nat => k::A) hn

private theorem phase35_forward (b : Nat) (h9 : 9≤b) (h14 : b≤14) :
    (b+1)/10=1 := by omega

private theorem small_positive_image (x e : Nat)
    (hx : x≤12) (he : e≤1) (hPos : (x+e)/10=1) :
    (x+1)%10+(x+e)%10≤6 := by
  have hx9 : 9≤x := by omega
  by_cases hNine : x=9
  · have heOne : e=1 := by omega
    subst x
    subst e
    decide
  · have hx10 : 10≤x := by omega
    have hFirst : (x+1)%10=x-9 := by omega
    have hSecond : (x+e)%10=x+e-10 := by omega
    rw [hFirst,hSecond]
    omega

private theorem small_image_zero (j v r : Nat)
    (hj : j≤6) (hv : v≤1) (hr : r≤1) :
    (j%10+(2+(j+v)/10)+r)/10=0 := by
  have hMod : j%10=j := by omega
  have hDiv : (j+v)/10=0 := by omega
  rw [hMod,hDiv]
  omega

private theorem phase38_positive_backprop
    (x e v r j m : Nat) (he : e≤1) (hv : v≤1) (hr : r≤1)
    (hX : (x+e)/10=1)
    (hJ : j=(x+1)%10+(x+e)%10)
    (hM : m=j%10+(2+(j+v)/10))
    (hOut : (m+r)/10=1) : 13≤x := by
  by_cases hx : x≤12
  · have hj : j≤6 := by
      rw [hJ]
      exact small_positive_image x e hx he hX
    have hZero := small_image_zero j v r hj hv hr
    have hOne : (j%10+(2+(j+v)/10)+r)/10=1 := by
      simpa only [hM] using hOut
    exact False.elim ((by decide : (0 : Nat)≠1) (hZero.symm.trans hOne))
  · clear hX hJ hM hOut he hv hr
    omega

private theorem large_phase36_image (g q x : Nat)
    (hg1 : 1≤g) (hg10 : g≤10) (hq : q≤1)
    (hX : x=g%10+(4+(g+q)/10)) (hx : 13≤x) : g=9 := by
  by_cases hSmall : g≤8
  · have hMod : g%10=g := by omega
    have hDiv : (g+q)/10=0 := by omega
    rw [hMod,hDiv] at hX
    omega
  · have hCases : g=9 ∨ g=10 := by omega
    rcases hCases with hNine | hTen
    · exact hNine
    · subst g
      have hDiv : (10+q)/10=1 := by omega
      have hFive : x=5 := by
        simpa only [Nat.reduceMod,hDiv,Nat.reduceAdd] using hX
      omega

private theorem phase36_predecessor (b beta q g x : Nat)
    (hb9 : 9≤b) (hb14 : b≤14) (hBeta : beta≤1) (hq : q≤1)
    (hB : (b+beta)/10=1)
    (hG : g=(b+1)%10+(b+beta)%10)
    (hX : x=g%10+(4+(g+q)/10)) (hx : 13≤x) :
    b=14 ∧ beta=0 := by
  by_cases hNine : b=9
  · have hBetaOne : beta=1 := by
      clear hG hX hx
      omega
    have hGZero : g=0 := by
      simpa only [hNine,hBetaOne,Nat.reduceAdd,Nat.reduceMod] using hG
    have hDiv : q/10=0 := by omega
    have hFour : x=4 := by
      simpa only [hGZero,Nat.reduceMod,Nat.zero_add,hDiv,Nat.reduceAdd] using hX
    omega
  · have hb10 : 10≤b := by omega
    have hFirst : (b+1)%10=b-9 := by omega
    have hSecond : (b+beta)%10=b+beta-10 := by omega
    have hGExact : g=2*b+beta-19 := by
      rw [hFirst,hSecond] at hG
      omega
    have hg1 : 1≤g := by omega
    have hg10 : g≤10 := by omega
    have hgNine := large_phase36_image g q x hg1 hg10 hq hX hx
    constructor <;> omega

private theorem phase33_predecessor (x u : Nat)
    (hx6 : 6≤x) (hx8 : x≤8) (hu : u≤1)
    (hHead : 14=2*x+u-3) : x=8 ∧ u=1 := by
  constructor <;> omega

private theorem phase32_predecessor (w c v g : Nat)
    (hw15 : 15≤w) (hw16 : w≤16) (hc : c≤1) (hv : v≤1)
    (hG : g=(w+1)%10+(w+c)%10)
    (hHead : g%10+(3+(g+v)/10)=8) : w=16 ∧ c=1 := by
  have hFirst : (w+1)%10=w-9 := by omega
  have hSecond : (w+c)%10=w+c-10 := by omega
  rw [hFirst,hSecond] at hG
  have hg11 : 11≤g := by omega
  have hg14 : g≤14 := by omega
  have hDiv : (g+v)/10=1 := by omega
  have hMod : g%10=g-10 := by omega
  rw [hDiv,hMod] at hHead
  constructor <;> omega

private theorem nine_pad (q : Nat) (hq : q≤1) :
    9%10+(4+(9+q)/10)=13+q := by omega

private theorem phase38_tail_head_lower
    (Z U T S L : List Nat) (a : Nat)
    (hLate : HeadTenSourceElevenData Z U T S L a)
    (hZ : exitCarry Z.tail.reverse 0=1)
    (hU : exitCarry U.tail.reverse 1=1) :
    13≤Z.tail.headD 0 := by
  obtain ⟨s,r,v,c,k,hsDef,hrDef,hvDef,hcDef,hkDef,hsBound,hrBound,
    hvBound,hcBound,hkBound,hPositive,hCases,hZWord,hUWord,hTWord,hSWord,
    hImageZ,hImageZR,hImageU,hImageUR,hImage42,hMap38,hMap40,hMap42,
    hState41,hTailState41⟩ := hLate.literal_cut
  have hENe : Z.tail≠[] := by
    intro hNil
    have hBad : (0 : Nat)=1 := by
      simpa only [hNil,List.reverse_nil,exitCarry] using hZ
    exact (by decide : (0 : Nat)≠1) hBad
  let x := Z.tail.headD 0
  have hEWord : Z.tail=x::Z.tail.tail := head_word Z.tail x hENe rfl
  have hTailBound : bounded Z.tail.tail := fun y hy =>
    hLate.full_data.bounded37 y
      (List.mem_of_mem_tail (List.mem_of_mem_tail hy))
  let e := exitCarry Z.tail.tail.reverse 0
  have he : e≤1 := exit_bound Z.tail.tail.reverse 0 (by decide)
    (fun y hy => hTailBound y (List.mem_reverse.mp hy))
  have hX : (x+e)/10=1 := by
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
  have hs1 : s=1 := hsDef.trans hZ
  have hvEq : v=(j+v0)/10 := hvDef.trans hImageReverse
  let m := j%10+(2+(j+v0)/10)
  let R := phase38Scan K (j/10) ((j+v0)%10)
  have hFull : m::R=U.tail := by
    have hh := hMap38
    rw [hs1,hvEq,hImageE,phase38_scan_cons] at hh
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
  exact phase38_positive_backprop x e v0 ro j m he hv0 hro hX rfl rfl hOut

structure DoublePositivePredecessorData
    (W V P Z U T S L : List Nat) (a : Nat) : Prop where
  earlier : EarlierHeadTenSourceElevenData W V P Z U T S L a
  tail37_reverse : exitCarry Z.tail.reverse 0=1
  tail39_reverse : exitCarry U.tail.reverse 1=1
  head31 : W.tail.headD 0=16
  following31_reverse : exitCarry W.tail.tail.reverse 0=1
  head33 : V.tail.headD 0=8
  following33_reverse : exitCarry V.tail.tail.reverse 1=1
  head35 : P.tail.headD 0=14
  following35_reverse : exitCarry P.tail.tail.reverse 1=0
  word31 : W=[11,16]++W.tail.tail
  word33 : V=[7,8]++V.tail.tail
  word35 : P=[11,14]++P.tail.tail
  state31 : Terminal16State (W.tail.tail++[10]) 8
  state33 : Terminal16State (V.tail.tail++[16,16]) 5
  state35 : Terminal16State (P.tail.tail++[10,13]) 8
  image36 : aligned P.tail 1 1=9::aligned P.tail.tail 1 1
  phase36_residual : ∃ q,
    q=exitCarry (aligned P.tail.tail 1 1).reverse 0 ∧ q≤1 ∧
    Z.tail=(13+q)::Z.tail.tail ∧
    paddedScan (aligned P.tail.tail 1 1) 0 0 ((9+q)%10) 2=
      Z.tail.tail++[4]

/-- Strict predecessor words for the retained double-positive tail arm. -/
theorem phase37_ten_double_positive_predecessor
    (W V P Z U T S L : List Nat) (a : Nat)
    (hData : EarlierHeadTenSourceElevenData W V P Z U T S L a)
    (hZ : exitCarry Z.tail.reverse 0=1)
    (hU : exitCarry U.tail.reverse 1=1) :
    DoublePositivePredecessorData W V P Z U T S L a := by
  have hEarly := hData.earlier.earlier
  let b := P.tail.headD 0
  have hb9 : 9≤b := hData.phase35_tail_bounds.1
  have hb14 : b≤14 := hData.phase35_tail_bounds.2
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
  have hForward := phase35_forward b hb9 hb14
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
    have hBad : (0 : Nat)=1 := by
      simpa only [hNil,List.reverse_nil,exitCarry] using hZ
    exact (by decide : (0 : Nat)≠1) hBad
  let x := Z.tail.headD 0
  have hEWord : Z.tail=x::Z.tail.tail := head_word Z.tail x hENe rfl

  have hMap36 := hEarly.phase36_tail_map
  rw [hData.earlier.target33_reverse,hData.phase35_tail_reverse,
    hImageBReverse,hImageB,padded_scan_cons] at hMap36
  have hX : x=g%10+(4+(g+q)/10) := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hMap36
    rw [hEWord] at hh
    exact hh.symm
  have hx : 13≤x := phase38_tail_head_lower Z U T S L a hData.later hZ hU
  obtain ⟨hbEq,hBetaEq⟩ :=
    phase36_predecessor b beta q g x hb9 hb14 hBeta hq hBReverse rfl hX hx
  have hPHead : P.tail.headD 0=14 := hbEq
  have hPTailReverse : exitCarry P.tail.tail.reverse 1=0 := hBetaEq
  have hGHead : g=9 := by
    simp only [g,hbEq,hBetaEq,Nat.reduceAdd,Nat.reduceMod]
  have hImage36 : aligned P.tail 1 1=9::aligned P.tail.tail 1 1 := by
    simpa only [hGHead] using hImageB
  have hXExact : x=13+q := by
    exact hX.trans (by rw [hGHead]; exact nine_pad q hq)
  have hZTailWord : Z.tail=(13+q)::Z.tail.tail :=
    head_word Z.tail (13+q) hENe hXExact
  have hResidual36 :
      paddedScan G 0 0 ((9+q)%10) 2=Z.tail.tail++[4] := by
    have hh := congrArg List.tail hMap36
    change paddedScan G ((g+0)/10) 0 ((g+q)%10) 2=
      (Z.tail++[4]).tail at hh
    rw [hZTailWord] at hh
    simpa only [hGHead,List.cons_append,List.tail_cons,
      Nat.add_zero,Nat.reduceDiv] using hh
  let xv := V.tail.headD 0
  let u := exitCarry V.tail.tail.reverse 1
  have hVTail : bounded V.tail.tail := fun y hy =>
    hEarly.tail33_bounded y (List.mem_of_mem_tail hy)
  have hu : u≤1 := exit_bound V.tail.tail.reverse 1 (by decide)
    (fun y hy => hVTail y (List.mem_reverse.mp hy))
  have hVScalar : 14=2*xv+u-3 := hPHead.symm.trans hData.exact_phase34_head
  obtain ⟨hxv,huOne⟩ := phase33_predecessor xv u
    hData.phase33_tail_bounds.1 hData.phase33_tail_bounds.2 hu hVScalar
  have hVHead : V.tail.headD 0=8 := hxv
  have hVFollowing : exitCarry V.tail.tail.reverse 1=1 := huOne
  have hVNe : V.tail≠[] := by
    intro hNil
    have hBad : (0 : Nat)=8 := by
      simpa only [hNil,List.headD_nil] using hVHead
    exact (by decide : (0 : Nat)≠8) hBad
  have hVWord : V.tail=8::V.tail.tail := head_word V.tail 8 hVNe hVHead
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
  have hWScalar : gw%10+(3+(gw+vw)/10)=8 := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hEarly.phase32_tail_map
    rw [hImageWReverse,hImageW,padded_scan_cons,hVWord] at hh
    exact hh
  obtain ⟨hwEq,hcOne⟩ := phase32_predecessor w c vw gw
    hw15 hw16 hc hvw rfl hWScalar
  have hWHead : W.tail.headD 0=16 := hwEq
  have hWFollowing : exitCarry W.tail.tail.reverse 0=1 := hcOne

  have hWTailWord : W.tail=16::W.tail.tail :=
    head_word W.tail 16 hWNe hWHead
  have hPTailWord : P.tail=14::P.tail.tail :=
    head_word P.tail 14 hData.phase35_tail_nonempty hPHead
  have hWholeW : W=[11,16]++W.tail.tail :=
    hEarly.word31.trans (congrArg (fun X : List Nat => 11::X) hWTailWord)
  have hWholeV : V=[7,8]++V.tail.tail :=
    hEarly.word33.trans (congrArg (fun X : List Nat => 7::X) hVWord)
  have hWholeP : P=[11,14]++P.tail.tail :=
    hData.earlier.word35.trans (congrArg (fun X : List Nat => 11::X) hPTailWord)
  have hStateW : Terminal16State (W.tail.tail++[10]) 8 := by
    have hh := hEarly.tail31_state
    rw [hWTailWord,List.cons_append] at hh
    exact terminal16_normal_step (W.tail.tail++[10]) 8 16 hh (by decide) (by decide)
  have hStateV : Terminal16State (V.tail.tail++[16,16]) 5 := by
    have hh := hEarly.tail33_state
    rw [hVWord,List.cons_append] at hh
    exact terminal16_normal_step (V.tail.tail++[16,16]) 3 8 hh (by decide) (by decide)
  have hStateP : Terminal16State (P.tail.tail++[10,13]) 8 := by
    have hh : Terminal16State (P.tail++[10,13]) 6 := by
      simpa only [hData.earlier.target33_reverse,Nat.add_zero] using hEarly.tail35_state
    rw [hPTailWord,List.cons_append] at hh
    exact terminal16_normal_step (P.tail.tail++[10,13]) 6 14 hh (by decide) (by decide)
  exact ⟨hData,hZ,hU,hWHead,hWFollowing,hVHead,hVFollowing,hPHead,hPTailReverse,
    hWholeW,hWholeV,hWholeP,hStateW,hStateV,hStateP,hImage36,
    ⟨q,rfl,hq,hZTailWord,hResidual36⟩⟩

end B581DHeadTenDoublePositivePredecessor
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581DHeadTenDoublePositivePredecessor.phase37_ten_double_positive_predecessor
