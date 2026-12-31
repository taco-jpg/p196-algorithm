import P196.UniformCapLeftTailDynamics.RootEightB581DHeadTenSourceElevenEarlierCut

/-! The remaining head10/source11 positive/zero tail arm.
The SAME complete earlier/later record is retained. The full phase36
and phase38 maps exclude the second-cell13 residual and correlate the
earlier predecessor cells. This raw component makes no original-orbit claim.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThirtyNinePrefixFilters
open PhaseSixteenTwentyPaddedTerminalStates
open B581DHeadTenSourceElevenEarlierCut
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DHeadTenPositiveZeroPredecessor

private theorem head_word (A : List Nat) (hA : A≠[]) :
    A=A.headD 0::A.tail := by
  cases A with
  | nil => exact False.elim (hA rfl)
  | cons x T => rfl

private theorem zero_quotient_head (x e : Nat) (h : (x+e)/10=0) :
    x≤9 := by omega

private theorem positive_phase36_cell (b beta q g x e : Nat)
    (hb9 : 9≤b) (hb14 : b≤14) (hBeta : beta≤1)
    (hq : q≤1) (he : e≤1)
    (hSource : (b+beta)/10=1)
    (hImage : g=(b+1)%10+(b+beta)%10)
    (hHead : x=g%10+(4+(g+q)/10))
    (hPositive : (x+e)/10=1) :
    12≤b ∧ 5≤g ∧ g≤9 ∧ 9≤x ∧ x≤14 ∧
      g+19=2*b+beta ∧ (b=14 → beta=0) := by
  have hForward : (b+1)/10=1 := by omega
  have hLinear : g+19=2*b+beta := by omega
  have hg10 : g≤10 := by omega
  have hx9 : 9≤x := by omega
  have hg5 : 5≤g := by
    by_cases hSmall : g≤4
    · have hm : g%10=g := by omega
      have hd : (g+q)/10=0 := by omega
      rw [hm,hd] at hHead
      omega
    · omega
  have hg9 : g≤9 := by
    by_cases hTen : g=10
    · have hm : g%10=0 := by omega
      have hd : (g+q)/10=1 := by omega
      rw [hm,hd] at hHead
      omega
    · omega
  have hx14 : x≤14 := by
    have hm : g%10=g := by omega
    have hd : (g+q)/10≤1 := by omega
    rw [hm] at hHead
    omega
  refine ⟨by omega,hg5,hg9,hx9,hx14,hLinear,?_⟩
  intro hFourteen
  omega

private theorem phase34_positive_predecessors (v delta b : Nat)
    (hv6 : 6≤v) (hv8 : v≤8) (hDelta : delta≤1)
    (hb12 : 12≤b) (hb14 : b≤14)
    (hHead : b=2*v+delta-3) :
    (v=7 ∧ delta=1 ∧ b=12) ∨
      (v=8 ∧ delta=0 ∧ b=13) ∨
      (v=8 ∧ delta=1 ∧ b=14) := by
  omega

private theorem phase32_positive_predecessor (w c u g y : Nat)
    (hw15 : 15≤w) (hw16 : w≤16) (hc : c≤1) (hu : u≤1)
    (hImage : g=(w+1)%10+(w+c)%10)
    (hHead : y=g%10+(3+(g+u)/10)) (hy7 : 7≤y) :
    w=16 ∧ y=7+c := by
  have hForward : (w+1)/10=1 := by omega
  have hReverse : (w+c)/10=1 := by omega
  have hLinear : g+19=2*w+c := by omega
  have hg11 : 11≤g := by omega
  have hg14 : g≤14 := by omega
  have hOwn : (g+u)/10=1 := by omega
  have hMod : g%10+10=g := by omega
  have hTarget : y+6=g := by omega
  exact ⟨by omega,by omega⟩

private theorem high_phase38_cells (x e u j y eta : Nat)
    (he : e≤1) (hu : u≤1)
    (hImage : j=(x+1)%10+(x+e)%10)
    (hHead : y=j%10+(2+(j+u)/10))
    (hZero : (y+eta)/10=0) :
    (x=13 → e=0 ∧ y=9 ∧ eta=0) ∧
      (x=14 → e=1 ∧ y=3) := by
  constructor
  · intro hThirteen
    subst x
    have hCases : e=0 ∨ e=1 := by omega
    rcases hCases with hE | hE <;> subst e
    · have hJ : j=7 := by
        simpa only [Nat.reduceAdd,Nat.reduceMod] using hImage
      subst j
      have hd : (7+u)/10=0 := by omega
      have hY : y=9 := by
        simpa only [hd,Nat.reduceMod,Nat.reduceAdd] using hHead
      exact ⟨rfl,hY,by omega⟩
    · have hJ : j=8 := by
        simpa only [Nat.reduceAdd,Nat.reduceMod] using hImage
      subst j
      have hd : (8+u)/10=0 := by omega
      have hY : y=10 := by
        simpa only [hd,Nat.reduceMod,Nat.reduceAdd] using hHead
      omega
  · intro hFourteen
    subst x
    have hCases : e=0 ∨ e=1 := by omega
    rcases hCases with hE | hE <;> subst e
    · have hJ : j=9 := by
        simpa only [Nat.reduceAdd,Nat.reduceMod] using hImage
      subst j
      have hY : 11≤y := by
        have hh := hHead
        simp only [Nat.reduceMod] at hh
        omega
      omega
    · have hJ : j=10 := by
        simpa only [Nat.reduceAdd,Nat.reduceMod] using hImage
      subst j
      have hd : (10+u)/10=1 := by omega
      have hY : y=3 := by
        simpa only [hd,Nat.reduceMod,Nat.reduceAdd] using hHead
      exact ⟨rfl,hY⟩

private theorem zero_source_image_positive (c s : Nat)
    (hZero : (c+s)/10=0) :
    1≤(c+1)%10+(c+s)%10 := by
  have hc9 : c≤9 := by omega
  by_cases hNine : c=9
  · have hs0 : s=0 := by omega
    subst c
    subst s
    decide
  · have hc8 : c≤8 := by omega
    have hm : (c+1)%10=c+1 := by omega
    have hn : (c+s)%10=c+s := by omega
    rw [hm,hn]
    omega

private theorem zero_source_pad_nine_impossible (C D : List Nat)
    (hSource : exitCarry C.reverse 1=0)
    (hImage : exitCarry (aligned C 1 1).reverse 0=0)
    (hOutput : exitCarry D.reverse 0=0)
    (hMap : paddedScan (aligned C 1 1) 0 0 9 2=D++[4]) : False := by
  have hCNe : C≠[] := by
    intro hNil
    have hBad : (1 : Nat)=0 := by
      simpa only [hNil,List.reverse_nil,exitCarry] using hSource
    exact (by decide : ¬((1 : Nat)=0)) hBad
  obtain ⟨c,R,hCWord⟩ := List.exists_cons_of_ne_nil hCNe
  let s := exitCarry R.reverse 1
  have hCZero : (c+s)/10=0 := by
    simpa only [hCWord,List.reverse_cons,exit_append,exitCarry,s] using hSource
  let g := (c+1)%10+(c+s)%10
  let G := aligned R ((c+1)/10) 1
  have hWord : aligned C 1 1=g::G := by
    simp only [hCWord,aligned_cons,g,G,s]
  have hgPositive : 1≤g := zero_source_image_positive c s hCZero
  have hGZero : (g+exitCarry G.reverse 0)/10=0 := by
    simpa only [hWord,List.reverse_cons,exit_append,exitCarry] using hImage
  have hg9 : g≤9 := zero_quotient_head g (exitCarry G.reverse 0) hGZero
  have hLiteral : exitCarry (D++[4]).reverse 0=0 := by
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,exit_append,exitCarry,
      Nat.reduceAdd,Nat.reduceDiv] using hOutput
  have hFull := hMap
  rw [hWord,padded_scan_cons] at hFull
  change ((g+0)%10+9)::paddedScan G ((g+0)/10) 0
    ((g+exitCarry G.reverse 0)%10) 2=D++[4] at hFull
  have hBadQuotient :
      ((g+0)%10+9+
        exitCarry (paddedScan G ((g+0)/10) 0
          ((g+exitCarry G.reverse 0)%10) 2).reverse 0)/10=0 := by
    have hh := hLiteral
    rw [←hFull,List.reverse_cons,exit_append] at hh
    exact hh
  have hUpper := zero_quotient_head ((g+0)%10+9)
    (exitCarry (paddedScan G ((g+0)/10) 0
      ((g+exitCarry G.reverse 0)%10) 2).reverse 0) hBadQuotient
  have hm : (g+0)%10=g := by omega
  rw [hm] at hUpper
  omega

private theorem thirteen_cell (g q x : Nat)
    (hg5 : 5≤g) (hg9 : g≤9) (hq : q≤1)
    (hHead : x=g%10+(4+(g+q)/10)) (hThirteen : x=13) :
    g=9 ∧ q=0 := by
  have hm : g%10=g := by omega
  have hd : (g+q)/10≤1 := by omega
  rw [hm] at hHead
  omega

structure PositiveZeroPredecessorData
    (W V P Z U T S L : List Nat) (a : Nat) : Prop where
  earlier : EarlierHeadTenSourceElevenData W V P Z U T S L a
  phase37_tail_reverse : exitCarry Z.tail.reverse 0=1
  phase39_tail_reverse : exitCarry U.tail.reverse 1=0
  phase31_second : W.tail.headD 0=16
  phase33_bounds : 7≤V.tail.headD 0 ∧ V.tail.headD 0≤8
  phase35_bounds : 12≤P.tail.headD 0 ∧ P.tail.headD 0≤14
  correlated_predecessors :
    (W.tail.headD 0=16 ∧ exitCarry W.tail.tail.reverse 0=0 ∧
      V.tail.headD 0=7 ∧ exitCarry V.tail.tail.reverse 1=1 ∧ P.tail.headD 0=12) ∨
    (W.tail.headD 0=16 ∧ exitCarry W.tail.tail.reverse 0=1 ∧
      V.tail.headD 0=8 ∧ exitCarry V.tail.tail.reverse 1=0 ∧ P.tail.headD 0=13) ∨
    (W.tail.headD 0=16 ∧ exitCarry W.tail.tail.reverse 0=1 ∧
      V.tail.headD 0=8 ∧ exitCarry V.tail.tail.reverse 1=1 ∧ P.tail.headD 0=14)
  phase37_tail_nonempty : Z.tail≠[]
  phase37_tail_bounds : 9≤Z.tail.headD 0 ∧ Z.tail.headD 0≤14
  phase37_tail_not_thirteen : Z.tail.headD 0≠13
  phase37_tail_cases :
    Z.tail.headD 0=9 ∨ Z.tail.headD 0=10 ∨ Z.tail.headD 0=11 ∨
      Z.tail.headD 0=12 ∨ Z.tail.headD 0=14
  phase37_nine_following_one :
    Z.tail.headD 0=9 → exitCarry Z.tail.tail.reverse 0=1
  phase39_tail_nonempty : U.tail≠[]
  phase39_tail_head_upper : U.tail.headD 0≤9
  phase35_fourteen_cut :
    P.tail.headD 0=14 →
      exitCarry P.tail.tail.reverse 1=0 ∧
      exitCarry (aligned P.tail.tail 1 1).reverse 0=1 ∧
      Z.tail.headD 0=14 ∧ exitCarry Z.tail.tail.reverse 0=1 ∧
      U.tail.headD 0=3
  phase36_cut : ∃ beta q g,
    beta=exitCarry P.tail.tail.reverse 1 ∧
    q=exitCarry (aligned P.tail.tail 1 1).reverse 0 ∧
    beta≤1 ∧ q≤1 ∧ 5≤g ∧ g≤9 ∧
    g=(P.tail.headD 0+1)%10+(P.tail.headD 0+beta)%10 ∧
    bounded (aligned P.tail.tail 1 1) ∧
    aligned P.tail 1 1=g::aligned P.tail.tail 1 1 ∧
    Z.tail.headD 0=g+4+(g+q)/10 ∧
    paddedScan (aligned P.tail.tail 1 1) 0 0 ((g+q)%10) 2=Z.tail.tail++[4]
  phase38_cut : ∃ e u j,
    e=exitCarry Z.tail.tail.reverse 0 ∧
    u=exitCarry (aligned Z.tail.tail 1 0).reverse 0 ∧
    e≤1 ∧ u≤1 ∧
    j=(Z.tail.headD 0+1)%10+(Z.tail.headD 0+e)%10 ∧
    bounded (aligned Z.tail.tail 1 0) ∧
    aligned Z.tail 1 0=j::aligned Z.tail.tail 1 0 ∧
    U.tail.headD 0=j%10+(2+(j+u)/10) ∧
    phase38Scan (aligned Z.tail.tail 1 0) (j/10) ((j+u)%10)=U.tail.tail

theorem phase37_ten_positive_zero_predecessor
    (W V P Z U T S L : List Nat) (a : Nat)
    (hData : EarlierHeadTenSourceElevenData W V P Z U T S L a)
    (hZ : exitCarry Z.tail.reverse 0=1)
    (hU : exitCarry U.tail.reverse 1=0) :
    PositiveZeroPredecessorData W V P Z U T S L a := by
  let hEarly := hData.earlier.earlier
  let b := P.tail.headD 0
  have hb9 : 9≤b := hData.phase35_tail_bounds.1
  have hb14 : b≤14 := hData.phase35_tail_bounds.2
  have hBWord : P.tail=b::P.tail.tail := head_word P.tail hData.phase35_tail_nonempty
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
    change g::aligned P.tail.tail ((b+1)/10) 1=g::aligned P.tail.tail 1 1
    exact congrArg (fun i : Nat => g::aligned P.tail.tail i 1) hForward
  have hGBound : bounded G := fun y hy => hEarly.image36_tail_bounded y
    (by rw [hImageB]; exact List.mem_cons_of_mem g hy)
  let q := exitCarry G.reverse 0
  have hq : q≤1 := exit_bound G.reverse 0 (by decide)
    (fun y hy => hGBound y (List.mem_reverse.mp hy))
  have hImageBReverse :
      exitCarry (aligned P.tail 1 1).reverse 0=(g+q)/10 := by
    simp only [hImageB,List.reverse_cons,exit_append,exitCarry,q]
  have hENe : Z.tail≠[] := by
    intro hNil
    have hBad : (0 : Nat)=1 := by
      simpa only [hNil,List.reverse_nil,exitCarry] using hZ
    exact (by decide : ¬((0 : Nat)=1)) hBad
  let x := Z.tail.headD 0
  have hEWord : Z.tail=x::Z.tail.tail := head_word Z.tail hENe
  have hETail : bounded Z.tail.tail := fun y hy =>
    hEarly.tail37_bounded y (List.mem_of_mem_tail hy)
  let e := exitCarry Z.tail.tail.reverse 0
  have he : e≤1 := exit_bound Z.tail.tail.reverse 0 (by decide)
    (fun y hy => hETail y (List.mem_reverse.mp hy))
  have hEReverse : (x+e)/10=1 := by
    have hh := hZ
    rw [hEWord,List.reverse_cons,exit_append] at hh
    exact hh
  have hMap36 := hEarly.phase36_tail_map
  rw [hData.earlier.target33_reverse,hData.phase35_tail_reverse,
    hImageBReverse,hImageB,padded_scan_cons] at hMap36
  change ((g+0)%10+(4+(g+q)/10))::
    paddedScan G ((g+0)/10) 0 ((g+q)%10) 2=Z.tail++[4] at hMap36
  have hX : x=g%10+(4+(g+q)/10) := by
    have hh := congrArg (fun A : List Nat => A.headD 0) hMap36
    rw [hEWord,List.cons_append,List.headD_cons] at hh
    exact hh.symm
  obtain ⟨hb12,hg5,hg9,hx9,hx14,hLinear,hFourteenBeta⟩ :=
    positive_phase36_cell b beta q g x e hb9 hb14 hBeta hq he
      hBReverse rfl hX hEReverse
  have hImageForward : (g+0)/10=0 := by omega
  have hResidual36 :
      paddedScan G 0 0 ((g+q)%10) 2=Z.tail.tail++[4] := by
    have hh := congrArg List.tail hMap36
    change paddedScan G ((g+0)/10) 0 ((g+q)%10) 2=(Z.tail++[4]).tail at hh
    rw [hEWord,List.cons_append,List.tail_cons,hImageForward] at hh
    exact hh

  obtain ⟨s,r,v,c,k,hsDef,hrDef,hvDef,hcDef,hkDef,hsBound,hrBound,
    hvBound,hcBound,hkBound,hPositive,hCases,hZWord,hUWord,hTWord,hSWord,
    hImageZ,hImageZR,hImageU,hImageUR,hImage42,hMap38,hMap40,hMap42,
    hState41,hTailState41⟩ := hData.later.literal_cut
  have hsOne : s=1 := hsDef.trans hZ
  have hImageTail : bounded (aligned Z.tail 1 0) := fun y hy =>
    hData.later.full_data.image38_bounded y
      (by rw [hImageZ]; exact List.mem_cons_of_mem (1+s) hy)
  let j := (x+1)%10+(x+e)%10
  let K := aligned Z.tail.tail 1 0
  have hXForward : (x+1)/10=1 := by omega
  have hImageE : aligned Z.tail 1 0=j::K := by
    rw [hEWord,aligned_cons]
    change j::aligned Z.tail.tail ((x+1)/10) 0=j::aligned Z.tail.tail 1 0
    exact congrArg (fun i : Nat => j::aligned Z.tail.tail i 0) hXForward
  have hKBound : bounded K := fun y hy => hImageTail y
    (by rw [hImageE]; exact List.mem_cons_of_mem j hy)
  let u := exitCarry K.reverse 0
  have hu : u≤1 := exit_bound K.reverse 0 (by decide)
    (fun y hy => hKBound y (List.mem_reverse.mp hy))
  have hImageEReverse :
      exitCarry (aligned Z.tail 1 0).reverse 0=(j+u)/10 := by
    simp only [hImageE,List.reverse_cons,exit_append,exitCarry,u]
  have hvEq : v=(j+u)/10 := hvDef.trans hImageEReverse
  have hFull38 :
      (j%10+(2+(j+u)/10))::phase38Scan K (j/10) ((j+u)%10)=U.tail := by
    have hh := hMap38
    rw [hsOne,hvEq,hImageE,phase38_scan_cons] at hh
    exact hh
  have hUNe : U.tail≠[] := by
    intro hNil
    have hBad : (1 : Nat)=0 := by
      simpa only [hNil,List.reverse_nil,exitCarry] using hU
    exact (by decide : ¬((1 : Nat)=0)) hBad
  let y := U.tail.headD 0
  have hYWord : U.tail=y::U.tail.tail := head_word U.tail hUNe
  let eta := exitCarry U.tail.tail.reverse 1
  have hYZero : (y+eta)/10=0 := by
    have hh := hU
    rw [hYWord,List.reverse_cons,exit_append] at hh
    exact hh
  have hy9 : y≤9 := zero_quotient_head y eta hYZero
  have hY : y=j%10+(2+(j+u)/10) := by
    have hh := congrArg (fun A : List Nat => A.headD 0) hFull38
    change j%10+(2+(j+u)/10)=y at hh
    exact hh.symm
  have hResidual38 :
      phase38Scan K (j/10) ((j+u)%10)=U.tail.tail := by
    have hh := congrArg List.tail hFull38
    exact hh
  have hHigh := high_phase38_cells x e u j y eta he hu rfl hY hYZero
  have hFourteen :
      b=14 → beta=0 ∧ q=1 ∧ x=14 ∧ e=1 ∧ y=3 := by
    intro hb
    have hBetaZero : beta=0 := hFourteenBeta hb
    have hg : g=9 := by omega
    have hOwn : (9+q)/10=q := by omega
    have hx : x=13+q := by
      have hh := hX
      rw [hg,hOwn] at hh
      simp only [Nat.reduceMod] at hh
      omega
    have hqOne : q=1 := by
      by_cases hqZero : q=0
      · have hxThirteen : x=13 := by omega
        have heZero : e=0 := (hHigh.1 hxThirteen).1
        have hMapNine : paddedScan G 0 0 9 2=Z.tail.tail++[4] := by
          simpa only [hg,hqZero,Nat.add_zero,Nat.reduceMod] using hResidual36
        exact False.elim (zero_source_pad_nine_impossible P.tail.tail Z.tail.tail
          hBetaZero hqZero heZero hMapNine)
      · omega
    have hxFourteen : x=14 := by omega
    have hOut := hHigh.2 hxFourteen
    exact ⟨hBetaZero,hqOne,hxFourteen,hOut.1,hOut.2⟩
  have hNotThirteen : x≠13 := by
    intro hxThirteen
    have hgq := thirteen_cell g q x hg5 hg9 hq hX hxThirteen
    have hbFourteen : b=14 := by omega
    have hqOne : q=1 := (hFourteen hbFourteen).2.1
    omega
  have hXCases : x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=14 := by
    omega
  have hNineFollowing : x=9 → e=1 := by
    intro hxNine
    omega

  let v33 := V.tail.headD 0
  have hv6 : 6≤v33 := hData.phase33_tail_bounds.1
  have hv8 : v33≤8 := hData.phase33_tail_bounds.2
  have hVNe : V.tail≠[] := by
    intro hNil
    have hBad : 6≤(0 : Nat) := by
      simpa only [v33,hNil,List.headD_nil] using hv6
    omega
  have hVWord : V.tail=v33::V.tail.tail := head_word V.tail hVNe
  have hVTail : bounded V.tail.tail := fun z hz =>
    hEarly.tail33_bounded z (List.mem_of_mem_tail hz)
  let delta := exitCarry V.tail.tail.reverse 1
  have hDelta : delta≤1 := exit_bound V.tail.tail.reverse 1 (by decide)
    (fun z hz => hVTail z (List.mem_reverse.mp hz))
  have hHead34 : b=2*v33+delta-3 := hData.exact_phase34_head
  have hRows34 := phase34_positive_predecessors v33 delta b
    hv6 hv8 hDelta hb12 hb14 hHead34
  have hv7 : 7≤v33 := by
    rcases hRows34 with h | h | h <;> omega
  let w := W.tail.headD 0
  have hw15 : 15≤w := hData.earlier.source31_lower
  have hw16 : w≤16 := hData.earlier.source31_upper
  have hWNe : W.tail≠[] := by
    intro hNil
    have hBad : 15≤(0 : Nat) := by
      simpa only [w,hNil,List.headD_nil] using hw15
    omega
  have hWWord : W.tail=w::W.tail.tail := head_word W.tail hWNe
  have hWTail : bounded W.tail.tail := fun z hz =>
    hEarly.tail31_bounded z (List.mem_of_mem_tail hz)
  let c31 := exitCarry W.tail.tail.reverse 0
  have hc31 : c31≤1 := exit_bound W.tail.tail.reverse 0 (by decide)
    (fun z hz => hWTail z (List.mem_reverse.mp hz))
  let g32 := (w+1)%10+(w+c31)%10
  let A32 := aligned W.tail.tail 1 0
  have hWForward : (w+1)/10=1 := by omega
  have hImageW : aligned W.tail 1 0=g32::A32 := by
    rw [hWWord,aligned_cons]
    change g32::aligned W.tail.tail ((w+1)/10) 0=g32::aligned W.tail.tail 1 0
    exact congrArg (fun i : Nat => g32::aligned W.tail.tail i 0) hWForward
  have hA32Bound : bounded A32 := fun z hz => hEarly.image32_tail_bounded z
    (by rw [hImageW]; exact List.mem_cons_of_mem g32 hz)
  let u32 := exitCarry A32.reverse 0
  have hu32 : u32≤1 := exit_bound A32.reverse 0 (by decide)
    (fun z hz => hA32Bound z (List.mem_reverse.mp hz))
  have hImageWReverse :
      exitCarry (aligned W.tail 1 0).reverse 0=(g32+u32)/10 := by
    simp only [hImageW,List.reverse_cons,exit_append,exitCarry,u32]
  have hFull32 :
      ((g32+0)%10+(3+(g32+u32)/10))::
        paddedScan A32 ((g32+0)/10) 0 ((g32+u32)%10) 8=V.tail++[16] := by
    have hh := hEarly.phase32_tail_map
    rw [hImageWReverse,hImageW,padded_scan_cons] at hh
    exact hh
  have hHead32 : v33=g32%10+(3+(g32+u32)/10) := by
    have hh := congrArg (fun A : List Nat => A.headD 0) hFull32
    rw [hVWord,List.cons_append,List.headD_cons] at hh
    exact hh.symm
  have hWPair := phase32_positive_predecessor w c31 u32 g32 v33
    hw15 hw16 hc31 hu32 rfl hHead32 hv7
  have hCorrelated :
      (w=16 ∧ c31=0 ∧ v33=7 ∧ delta=1 ∧ b=12) ∨
      (w=16 ∧ c31=1 ∧ v33=8 ∧ delta=0 ∧ b=13) ∨
      (w=16 ∧ c31=1 ∧ v33=8 ∧ delta=1 ∧ b=14) := by
    rcases hRows34 with h | h | h
    · exact Or.inl ⟨hWPair.1,by omega,h.1,h.2.1,h.2.2⟩
    · exact Or.inr (Or.inl ⟨hWPair.1,by omega,h.1,h.2.1,h.2.2⟩)
    · exact Or.inr (Or.inr ⟨hWPair.1,by omega,h.1,h.2.1,h.2.2⟩)
  have hHead36 : x=g+4+(g+q)/10 := by
    have hm : g%10=g := by omega
    have hh := hX
    rw [hm] at hh
    simpa only [Nat.add_assoc] using hh
  refine {
    earlier := hData
    phase37_tail_reverse := hZ
    phase39_tail_reverse := hU
    phase31_second := hWPair.1
    phase33_bounds := ⟨hv7,hv8⟩
    phase35_bounds := ⟨hb12,hb14⟩
    correlated_predecessors := hCorrelated
    phase37_tail_nonempty := hENe
    phase37_tail_bounds := ⟨hx9,hx14⟩
    phase37_tail_not_thirteen := hNotThirteen
    phase37_tail_cases := hXCases
    phase37_nine_following_one := hNineFollowing
    phase39_tail_nonempty := hUNe
    phase39_tail_head_upper := hy9
    phase35_fourteen_cut := hFourteen
    phase36_cut := ?_
    phase38_cut := ?_ }
  · exact ⟨beta,q,g,rfl,rfl,hBeta,hq,hg5,hg9,rfl,hGBound,hImageB,hHead36,
      hResidual36⟩
  · exact ⟨e,u,j,rfl,rfl,he,hu,rfl,hKBound,hImageE,hY,hResidual38⟩

end B581DHeadTenPositiveZeroPredecessor
#print axioms B581DHeadTenPositiveZeroPredecessor.phase37_ten_positive_zero_predecessor
end UniformCapLeftTailDynamics
