import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The SAME phase24/26 words at the three positive ports.
The complete scans force the earlier state4 source to begin with14.
The phase22 bound keeps its independent source and image-tail carries.
No original-orbit premise or phase28 carry theorem is imported here.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581U9PhaseTwentyFourTwentySixOneCut

private theorem phase24_state_four_head_scalar
    (x c k g y : Nat) (hx : x≤14) (hc : c≤1) (hk : k≤1)
    (hSource : (x+c)/10=1)
    (hG : g=x%10+(x+c)%10)
    (hY : y=(g+1)%10+(3+(g+k)/10)) :
    y≤12 ∧ (y=12 → x=14 ∧ c=0 ∧ g=8 ∧ (g+k)/10=0) := by
  have hxLower : 9≤x := by omega
  by_cases hxNine : x=9
  · have hcOne : c=1 := by omega
    have hgNine : g=9 := by
      simpa only [hxNine,hcOne,Nat.reduceAdd,Nat.reduceMod] using hG
    have hyFour : y≤4 := by
      rw [hgNine] at hY
      omega
    exact ⟨by omega,by intro hy; omega⟩
  · have hxTen : 10≤x := by omega
    have hModX : x%10=x-10 := by omega
    have hModC : (x+c)%10=x+c-10 := by omega
    have hgUpper : g≤9 := by omega
    by_cases hgNine : g=9
    · have hyFour : y≤4 := by
        rw [hgNine] at hY
        omega
      exact ⟨by omega,by intro hy; omega⟩
    · have hgEight : g≤8 := by omega
      have hForwardMod : (g+1)%10=g+1 := by omega
      have hImageQuotient : (g+k)/10=0 := by omega
      have hLinear : y=g+4 := by omega
      refine ⟨by omega,?_⟩
      intro hyTwelve
      have hg : g=8 := by omega
      have hxFourteen : x=14 := by omega
      have hcZero : c=0 := by omega
      exact ⟨hxFourteen,hcZero,hg,hImageQuotient⟩

private theorem phase26_positive_head_scalar
    (y d k g a e : Nat) (hy : y≤12)
    (hd : d≤1) (hk : k≤1) (he : e≤1)
    (hSource : (y+d)/10=1)
    (hG : g=y%10+(y+d)%10)
    (hA : a=(g+1)%10+(3+(g+k)/10))
    (hTarget : (a+e)/10=1) :
    y=12 ∧ d=1 ∧ g=5 ∧ a=9 ∧ e=1 ∧ (g+k)/10=0 := by
  have hyLower : 9≤y := by omega
  by_cases hyNine : y=9
  · have hdOne : d=1 := by omega
    have hgNine : g=9 := by
      simpa only [hyNine,hdOne,Nat.reduceAdd,Nat.reduceMod] using hG
    have haFour : a≤4 := by
      rw [hgNine] at hA
      omega
    omega
  · have hyTen : 10≤y := by omega
    have hModY : y%10=y-10 := by omega
    have hModD : (y+d)%10=y+d-10 := by omega
    have hgFive : g≤5 := by omega
    have hForwardMod : (g+1)%10=g+1 := by omega
    have hImageQuotient : (g+k)/10=0 := by omega
    have hLinear : a=g+4 := by omega
    have haNine : a=9 := by omega
    have heOne : e=1 := by omega
    have hg : g=5 := by omega
    have hyTwelve : y=12 := by omega
    have hdOne : d=1 := by omega
    exact ⟨hyTwelve,hdOne,hg,haNine,heOne,hImageQuotient⟩

private theorem phase22_twelve_thirteen_scalar
    (y c k g : Nat) (hy : y=12 ∨ y=13) (hc : c≤1) (hk : k≤1)
    (hG : g=(y+1)%10+(y+c)%10) :
    (y+1)/10=1 ∧ 5≤g ∧ g≤8 ∧
    (g+k)/10=0 ∧ g/10=0 ∧ g%10=g ∧ (g+k)%10=g+k := by
  rcases hy with hy|hy <;> subst y
  all_goals
    have hSmall : 5≤g ∧ g≤8 := by omega
    refine ⟨?_,hSmall.1,hSmall.2,?_,?_,?_,?_⟩ <;> omega

private theorem bounded_tail_pad_mod
    (a k : Nat) (ha : a≤8) (hk : k≤1) :
    (a+k)%10=a+k := by
  omega

structure PhaseTwentyFourTwentySixOneData (U R A : List Nat) : Prop where
  source_bounded : bounded U
  middle_bounded : bounded R
  target_bounded : bounded A
  image24_bounded : bounded (aligned U 0 1)
  image26_bounded : bounded (aligned R 0 0)
  state23 : Terminal16State (U++[13]) 4
  state25 : Terminal16State (R++[4,10]) 4
  state27 : Terminal16State (A++[16,16]) 4
  source_reverse : exitCarry U.reverse 1=1
  middle_reverse : exitCarry R.reverse 0=1
  target_reverse : exitCarry A.reverse 1=1
  map24 : paddedScan (aligned U 0 1) 1 0
    (3+exitCarry (aligned U 0 1).reverse 0) 2=R++[4]
  map26 : paddedScan (aligned R 0 0) 1 0
    (3+exitCarry (aligned R 0 0).reverse 0) 8=A++[16]
  source_nonempty : U≠[]
  middle_nonempty : R≠[]
  target_nonempty : A≠[]
  source_word : U=14::U.tail
  middle_word : R=12::R.tail
  target_word : A=9::A.tail
  source_tail_bounded : bounded U.tail
  middle_tail_bounded : bounded R.tail
  target_tail_bounded : bounded A.tail
  source_tail_reverse : exitCarry U.tail.reverse 1=0
  middle_tail_reverse : exitCarry R.tail.reverse 0=1
  target_tail_reverse : exitCarry A.tail.reverse 1=1
  image24_word : aligned U 0 1=8::aligned U.tail 1 1
  image26_word : aligned R 0 0=5::aligned R.tail 1 0
  image24_reverse : exitCarry (aligned U 0 1).reverse 0=0
  image26_reverse : exitCarry (aligned R 0 0).reverse 0=0
  source_tail_image_bounded : bounded (aligned U.tail 1 1)
  middle_tail_image_bounded : bounded (aligned R.tail 1 0)
  source_tail_image_bit : exitCarry (aligned U.tail 1 1).reverse 0≤1
  middle_tail_image_bit : exitCarry (aligned R.tail 1 0).reverse 0≤1
  map24_tail : paddedScan (aligned U.tail 1 1) 0 0
    (8+exitCarry (aligned U.tail 1 1).reverse 0) 2=R.tail++[4]
  map26_tail : paddedScan (aligned R.tail 1 0) 0 0
    (5+exitCarry (aligned R.tail 1 0).reverse 0) 8=A.tail++[16]
  middle_tail_state : Terminal16State (R.tail++[4,10]) 8
  target_tail_state : Terminal16State (A.tail++[16,16]) 5
  length25 : R.length=U.length
  length27 : A.length=R.length

theorem phase24_phase26_state_four_complete_cut
    (U R A : List Nat)
    (hU : bounded U) (hR : bounded R) (hA : bounded A)
    (hImage24 : bounded (aligned U 0 1))
    (hImage26 : bounded (aligned R 0 0))
    (hUState : Terminal16State (U++[13]) 4)
    (hRState : Terminal16State (R++[4,10]) 4)
    (hAState : Terminal16State (A++[16,16]) 4)
    (hUReverse : exitCarry U.reverse 1=1)
    (hRReverse : exitCarry R.reverse 0=1)
    (hAReverse : exitCarry A.reverse 1=1)
    (h24 : paddedScan (aligned U 0 1) 1 0
      (3+exitCarry (aligned U 0 1).reverse 0) 2=R++[4])
    (h26 : paddedScan (aligned R 0 0) 1 0
      (3+exitCarry (aligned R 0 0).reverse 0) 8=A++[16]) :
    PhaseTwentyFourTwentySixOneData U R A := by
  have hLength24 : R.length=U.length := by
    have hh := congrArg List.length h24
    simp only [padded_scan_length,aligned_length,List.length_append,
      List.length_cons,List.length_nil,Nat.reduceAdd] at hh
    exact (Nat.add_right_cancel hh).symm
  have hLength26 : A.length=R.length := by
    have hh := congrArg List.length h26
    simp only [padded_scan_length,aligned_length,List.length_append,
      List.length_cons,List.length_nil,Nat.reduceAdd] at hh
    exact (Nat.add_right_cancel hh).symm
  have hRNe : R≠[] := by
    intro hNil
    have hBad : (0 : Nat)=1 := by
      simpa only [hNil,List.reverse_nil,exitCarry] using hRReverse
    exact (by decide : (0 : Nat)≠1) hBad
  have hUNe : U≠[] := by
    intro hNil
    have hZero : R.length=0 := by
      simpa only [hNil,List.length_nil] using hLength24
    exact hRNe (List.length_eq_zero.mp hZero)
  have hANe : A≠[] := by
    intro hNil
    have hZero : R.length=0 := by
      simpa only [hNil,List.length_nil] using hLength26.symm
    exact hRNe (List.length_eq_zero.mp hZero)
  obtain ⟨x,C,hUWord⟩ := List.exists_cons_of_ne_nil hUNe
  obtain ⟨y,D,hRWord⟩ := List.exists_cons_of_ne_nil hRNe
  obtain ⟨a,E,hAWord⟩ := List.exists_cons_of_ne_nil hANe
  have hC : bounded C := fun n hn => hU n
    (by rw [hUWord]; exact List.mem_cons_of_mem x hn)
  have hD : bounded D := fun n hn => hR n
    (by rw [hRWord]; exact List.mem_cons_of_mem y hn)
  have hE : bounded E := fun n hn => hA n
    (by rw [hAWord]; exact List.mem_cons_of_mem a hn)
  let c := exitCarry C.reverse 1
  let d := exitCarry D.reverse 0
  let e := exitCarry E.reverse 1
  have hc : c≤1 := exit_bound C.reverse 1 (by decide)
    (fun n hn => hC n (List.mem_reverse.mp hn))
  have hd : d≤1 := exit_bound D.reverse 0 (by decide)
    (fun n hn => hD n (List.mem_reverse.mp hn))
  have he : e≤1 := exit_bound E.reverse 1 (by decide)
    (fun n hn => hE n (List.mem_reverse.mp hn))
  have hx : x≤14 := by
    have hh := (terminal16_head_bounds (U++[13]) 4 hUState).2
    simpa only [hUWord,List.cons_append,List.headD_cons] using hh
  have hUSource : (x+c)/10=1 := by
    simpa only [hUWord,List.reverse_cons,exit_append,exitCarry,c] using hUReverse
  have hRSource : (y+d)/10=1 := by
    simpa only [hRWord,List.reverse_cons,exit_append,exitCarry,d] using hRReverse
  have hATarget : (a+e)/10=1 := by
    simpa only [hAWord,List.reverse_cons,exit_append,exitCarry,e] using hAReverse
  let g := x%10+(x+c)%10
  let G := aligned C (x/10) 1
  let j := y%10+(y+d)%10
  let J := aligned D (y/10) 0
  have hUImageWord : aligned U 0 1=g::G := by
    simp only [hUWord,aligned_cons,Nat.add_zero,g,G,c]
  have hRImageWord : aligned R 0 0=j::J := by
    simp only [hRWord,aligned_cons,Nat.add_zero,j,J,d]
  have hG : bounded G := fun n hn => hImage24 n
    (by rw [hUImageWord]; exact List.mem_cons_of_mem g hn)
  have hJ : bounded J := fun n hn => hImage26 n
    (by rw [hRImageWord]; exact List.mem_cons_of_mem j hn)
  let k24 := exitCarry G.reverse 0
  let k26 := exitCarry J.reverse 0
  have hk24 : k24≤1 := exit_bound G.reverse 0 (by decide)
    (fun n hn => hG n (List.mem_reverse.mp hn))
  have hk26 : k26≤1 := exit_bound J.reverse 0 (by decide)
    (fun n hn => hJ n (List.mem_reverse.mp hn))
  have hUImageReverse : exitCarry (aligned U 0 1).reverse 0=(g+k24)/10 := by
    simp only [hUImageWord,List.reverse_cons,exit_append,exitCarry,k24]
  have hRImageReverse : exitCarry (aligned R 0 0).reverse 0=(j+k26)/10 := by
    simp only [hRImageWord,List.reverse_cons,exit_append,exitCarry,k26]
  have hY : y=(g+1)%10+(3+(g+k24)/10) := by
    have hh := congrArg (fun L : List Nat => L.headD 0) h24
    rw [hUImageReverse,hUImageWord,padded_scan_cons] at hh
    simpa only [hRWord,List.cons_append,List.headD_cons] using hh.symm
  have hAHead : a=(j+1)%10+(3+(j+k26)/10) := by
    have hh := congrArg (fun L : List Nat => L.headD 0) h26
    rw [hRImageReverse,hRImageWord,padded_scan_cons] at hh
    simpa only [hAWord,List.cons_append,List.headD_cons] using hh.symm
  have hFirst := phase24_state_four_head_scalar x c k24 g y
    hx hc hk24 hUSource rfl hY
  obtain ⟨hyTwelve,hdOne,hjFive,haNine,heOne,hOwn26Zero⟩ :=
    phase26_positive_head_scalar y d k26 j a e
      hFirst.1 hd hk26 he hRSource rfl hAHead hATarget
  obtain ⟨hxFourteen,hcZero,hgEight,hOwn24Zero⟩ := hFirst.2 hyTwelve
  have hUTail : U.tail=C := congrArg List.tail hUWord
  have hRTail : R.tail=D := congrArg List.tail hRWord
  have hATail : A.tail=E := congrArg List.tail hAWord
  have hUCanonical : U=14::U.tail := by
    simpa only [hUTail,hxFourteen] using hUWord
  have hRCanonical : R=12::R.tail := by
    simpa only [hRTail,hyTwelve] using hRWord
  have hACanonical : A=9::A.tail := by
    simpa only [hATail,haNine] using hAWord
  have hGCanonical : G=aligned U.tail 1 1 := by
    simp only [G,hUTail,hxFourteen,Nat.reduceDiv]
  have hJCanonical : J=aligned R.tail 1 0 := by
    simp only [J,hRTail,hyTwelve,Nat.reduceDiv]
  have hUImageEight : aligned U 0 1=8::aligned U.tail 1 1 := by
    simpa only [hgEight,hGCanonical] using hUImageWord
  have hRImageFive : aligned R 0 0=5::aligned R.tail 1 0 := by
    simpa only [hjFive,hJCanonical] using hRImageWord
  have hUImageZero : exitCarry (aligned U 0 1).reverse 0=0 :=
    hUImageReverse.trans hOwn24Zero
  have hRImageZero : exitCarry (aligned R 0 0).reverse 0=0 :=
    hRImageReverse.trans hOwn26Zero
  have hGTail : bounded (aligned U.tail 1 1) :=
    Eq.mp (congrArg (fun L : List Nat => bounded L) hGCanonical) hG
  have hJTail : bounded (aligned R.tail 1 0) :=
    Eq.mp (congrArg (fun L : List Nat => bounded L) hJCanonical) hJ
  have hGCarry : exitCarry (aligned U.tail 1 1).reverse 0≤1 := by
    simpa only [k24,hGCanonical] using hk24
  have hJCarry : exitCarry (aligned R.tail 1 0).reverse 0≤1 := by
    simpa only [k26,hJCanonical] using hk26
  have hMod24 : (8+exitCarry (aligned U.tail 1 1).reverse 0)%10=
      8+exitCarry (aligned U.tail 1 1).reverse 0 :=
    bounded_tail_pad_mod 8 _ (by decide) hGCarry
  have hMod26 : (5+exitCarry (aligned R.tail 1 0).reverse 0)%10=
      5+exitCarry (aligned R.tail 1 0).reverse 0 :=
    bounded_tail_pad_mod 5 _ (by decide) hJCarry
  have hFull24 : 12::paddedScan (aligned U.tail 1 1) 0 0
      (8+exitCarry (aligned U.tail 1 1).reverse 0) 2=R++[4] := by
    have hh := h24
    rw [hUImageZero,hUImageEight,padded_scan_cons] at hh
    simpa only [hMod24,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hh
  have hFull26 : 9::paddedScan (aligned R.tail 1 0) 0 0
      (5+exitCarry (aligned R.tail 1 0).reverse 0) 8=A++[16] := by
    have hh := h26
    rw [hRImageZero,hRImageFive,padded_scan_cons] at hh
    simpa only [hMod26,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hh
  have hMap24Tail : paddedScan (aligned U.tail 1 1) 0 0
      (8+exitCarry (aligned U.tail 1 1).reverse 0) 2=R.tail++[4] := by
    have hh := congrArg List.tail hFull24
    simpa only [hRWord,List.cons_append,List.tail_cons] using hh
  have hMap26Tail : paddedScan (aligned R.tail 1 0) 0 0
      (5+exitCarry (aligned R.tail 1 0).reverse 0) 8=A.tail++[16] := by
    have hh := congrArg List.tail hFull26
    simpa only [hAWord,List.cons_append,List.tail_cons] using hh
  have hRStateTwelve : Terminal16State (12::(D++[4,10])) 4 := by
    simpa only [hRWord,hyTwelve,List.cons_append] using hRState
  have hDState : Terminal16State (D++[4,10]) 8 :=
    terminal16_normal_step (D++[4,10]) 4 12 hRStateTwelve (by decide) (by decide)
  have hAStateNine : Terminal16State (9::(E++[16,16])) 4 := by
    simpa only [hAWord,haNine,List.cons_append] using hAState
  have hEState : Terminal16State (E++[16,16]) 5 :=
    terminal16_normal_step (E++[16,16]) 4 9 hAStateNine (by decide) (by decide)
  exact
    { source_bounded := hU
      middle_bounded := hR
      target_bounded := hA
      image24_bounded := hImage24
      image26_bounded := hImage26
      state23 := hUState
      state25 := hRState
      state27 := hAState
      source_reverse := hUReverse
      middle_reverse := hRReverse
      target_reverse := hAReverse
      map24 := h24
      map26 := h26
      source_nonempty := hUNe
      middle_nonempty := hRNe
      target_nonempty := hANe
      source_word := hUCanonical
      middle_word := hRCanonical
      target_word := hACanonical
      source_tail_bounded := by simpa only [hUTail] using hC
      middle_tail_bounded := by simpa only [hRTail] using hD
      target_tail_bounded := by simpa only [hATail] using hE
      source_tail_reverse := by simpa only [hUTail] using hcZero
      middle_tail_reverse := by simpa only [hRTail] using hdOne
      target_tail_reverse := by simpa only [hATail] using heOne
      image24_word := hUImageEight
      image26_word := hRImageFive
      image24_reverse := hUImageZero
      image26_reverse := hRImageZero
      source_tail_image_bounded := hGTail
      middle_tail_image_bounded := hJTail
      source_tail_image_bit := hGCarry
      middle_tail_image_bit := hJCarry
      map24_tail := hMap24Tail
      map26_tail := hMap26Tail
      middle_tail_state := by simpa only [hRTail] using hDState
      target_tail_state := by simpa only [hATail] using hEState
      length25 := hLength24
      length27 := hLength26 }

theorem phase22_twelve_thirteen_head_upper
    (C U : List Nat) (y : Nat) (hy : y=12 ∨ y=13)
    (hC : bounded C) (hImage : bounded (aligned (y::C) 1 1))
    (hMap : paddedScan (aligned (y::C) 1 1) 0 1
      (4+exitCarry (aligned (y::C) 1 1).reverse 1) 4=U) :
    U≠[] ∧ 9≤U.headD 0 ∧ U.headD 0≤12 := by
  let c := exitCarry C.reverse 1
  have hc : c≤1 := exit_bound C.reverse 1 (by decide)
    (fun n hn => hC n (List.mem_reverse.mp hn))
  have hForward : (y+1)/10=1 := by
    rcases hy with hy|hy <;> subst y <;> decide
  let g := (y+1)%10+(y+c)%10
  let G := aligned C 1 1
  have hImageWord : aligned (y::C) 1 1=g::G := by
    simp only [aligned_cons,hForward,g,G,c]
  have hG : bounded G := fun n hn => hImage n
    (by rw [hImageWord]; exact List.mem_cons_of_mem g hn)
  let k := exitCarry G.reverse 1
  have hk : k≤1 := exit_bound G.reverse 1 (by decide)
    (fun n hn => hG n (List.mem_reverse.mp hn))
  obtain ⟨_,hgLower,hgUpper,hOwnZero,hGDiv,hGMod,hPadMod⟩ :=
    phase22_twelve_thirteen_scalar y c k g hy hc hk rfl
  have hImageZero : exitCarry (aligned (y::C) 1 1).reverse 1=0 := by
    simpa only [hImageWord,List.reverse_cons,exit_append,exitCarry,k]
      using hOwnZero
  have hFull : (g+4)::paddedScan G 0 1 (g+k) 4=U := by
    have hh := hMap
    rw [hImageZero,hImageWord,padded_scan_cons] at hh
    change ((g+0)%10+(4+0))::
      paddedScan G ((g+0)/10) 1 ((g+k)%10) 4=U at hh
    simpa only [Nat.add_zero,hGDiv,hGMod,hPadMod] using hh
  have hUNe : U≠[] := by
    intro hNil
    have hBad := hFull.trans hNil
    cases hBad
  have hHead : U.headD 0=g+4 := by
    simpa only [List.headD_cons] using
      (congrArg (fun L : List Nat => L.headD 0) hFull).symm
  have hLower : 9≤g+4 := Nat.add_le_add_right hgLower 4
  have hUpper : g+4≤12 := Nat.add_le_add_right hgUpper 4
  exact ⟨hUNe,by simpa only [hHead] using hLower,
    by simpa only [hHead] using hUpper⟩

theorem phase22_twelve_thirteen_state_four_cut_impossible
    (C U R A : List Nat) (y : Nat) (hy : y=12 ∨ y=13)
    (hC : bounded C) (hImage : bounded (aligned (y::C) 1 1))
    (h22 : paddedScan (aligned (y::C) 1 1) 0 1
      (4+exitCarry (aligned (y::C) 1 1).reverse 1) 4=U)
    (hCut : PhaseTwentyFourTwentySixOneData U R A) : False := by
  have hUpper := (phase22_twelve_thirteen_head_upper C U y hy hC hImage h22).2.2
  have hHead : U.headD 0=14 := by
    simpa only [List.headD_cons] using
      congrArg (fun L : List Nat => L.headD 0) hCut.source_word
  have hBad : (14 : Nat)≤12 := by
    simpa only [hHead] using hUpper
  exact (by decide : ¬((14 : Nat)≤12)) hBad

#print axioms phase24_phase26_state_four_complete_cut
#print axioms phase22_twelve_thirteen_head_upper
#print axioms phase22_twelve_thirteen_state_four_cut_impossible
end B581U9PhaseTwentyFourTwentySixOneCut
end UniformCapLeftTailDynamics
