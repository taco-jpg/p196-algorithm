import P196.UniformCapLeftTailDynamics.RootEightB537CFourNinePhaseNineteen

/-! The common original C=4,9,D family is incompatible with the
two positive ports of the SAME phase19 tail. Every scan is complete;
the terminal source retains its literal [4,10] suffix.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates B537CFourNinePhaseNineteen
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537CFourNinePositivePorts

private theorem double_positive_small_head_scalar
    (x s v : Nat) (hx : x≤14) (hs : s≤1) (hv : v≤1)
    (hSource : (x+s)/10=1)
    (hImage : (x%10+(x+s)%10+v)/10=1) :
    (x=9 ∨ x=14) ∧ s=1 ∧ v=1 := by
  by_cases hNine : x=9
  · exact ⟨Or.inl hNine,by omega,by omega⟩
  · have hFourteen : x=14 := by omega
    exact ⟨Or.inr hFourteen,by omega,by omega⟩

private theorem phase18_two_positive_scalar
    (f s j a r v : Nat)
    (hfLo : 1≤f) (hfHi : f≤4)
    (hs : s≤1) (hj : j≤1) (hr : r≤1) (hv : v≤1)
    (hHead : a=(2*f+s+1)%10+2+(2*f+s+j)/10)
    (hSource : (a+r)/10=1)
    (hImage : (a%10+(a+r)%10+v)/10=1) :
    f=3 ∧ s=0 ∧ a=9 := by
  have hCases : f=1 ∨ f=2 ∨ f=3 ∨ f=4 := by omega
  rcases hCases with rfl|rfl|rfl|rfl <;> omega

/-- The literal terminal suffix makes the excess14 arm impossible. -/
theorem terminal_four_double_positive_nine
    (D : List Nat)
    (hD : bounded D)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned D 0 0))
    (hReverse : exitCarry D.reverse 0=1)
    (hImageReverse :
      exitCarry (N152CarrySeparation.NeutralRunInverse.aligned D 0 0).reverse 0=1)
    (hState : Terminal16State (D++[4,10]) 4) :
    ∃ T : List Nat, D=9::T ∧ bounded T ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned T 0 0) ∧
      exitCarry T.reverse 0=1 ∧
      exitCarry (N152CarrySeparation.NeutralRunInverse.aligned T 0 0).reverse 0=1 := by
  have hDNe : D≠[] := by
    intro hn
    simp only [hn,List.reverse_nil,exitCarry] at hReverse
    omega
  obtain ⟨d,T,hWord⟩ : ∃ d T, D=d::T := by
    cases D with
    | nil => exact False.elim (hDNe rfl)
    | cons d T => exact ⟨d,T,rfl⟩
  have hT : bounded T := fun x hx => hD x
    (by rw [hWord]; exact List.mem_cons_of_mem d hx)
  have hd : d≤14 := by
    have hh := (terminal16_head_bounds (D++[4,10]) 4 hState).2
    simpa only [hWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
  let s := exitCarry T.reverse 0
  have hs : s≤1 := exit_bound T.reverse 0 (by decide)
    (fun x hx => hT x (List.mem_reverse.mp hx))
  let g := d%10+(d+s)%10
  let I := N152CarrySeparation.NeutralRunInverse.aligned T (d/10) 0
  have hAlign :
      N152CarrySeparation.NeutralRunInverse.aligned D 0 0=g::I := by
    simp only [hWord,aligned_cons,Nat.add_zero,g,I,s]
  have hI : bounded I := fun x hx => hImage x
    (by rw [hAlign]; exact List.mem_cons_of_mem g hx)
  let v := exitCarry I.reverse 0
  have hv : v≤1 := exit_bound I.reverse 0 (by decide)
    (fun x hx => hI x (List.mem_reverse.mp hx))
  have hSource : (d+s)/10=1 := by
    simpa only [hWord,List.reverse_cons,exit_append,exitCarry,s] using hReverse
  have hAligned : (d%10+(d+s)%10+v)/10=1 := by
    simpa only [hAlign,List.reverse_cons,exit_append,exitCarry,g,v] using hImageReverse
  obtain ⟨hChoice,hsOne,hvOne⟩ :=
    double_positive_small_head_scalar d s v hd hs hv hSource hAligned
  rcases hChoice with hNine|hFourteen
  · refine ⟨T,by simpa only [hNine] using hWord,hT,?_,?_,?_⟩
    · simpa only [I,hNine,Nat.reduceDiv] using hI
    · simpa only [s] using hsOne
    · simpa only [v,I,hNine,Nat.reduceDiv] using hvOne
  · have hPadBound : bounded (T++[4,10]) := by
      intro x hx
      rcases List.mem_append.mp hx with hx|hx
      · exact hT x hx
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl <;> decide
    have hPadReverse : exitCarry (T++[4,10]).reverse 1=1 := by
      simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.cons_append,exit_append,exitCarry,
        Nat.reduceAdd,Nat.reduceDiv,s] using hsOne
    have hExcess : Terminal16State ((4+10)::(T++[4,10])) 4 := by
      simpa only [hWord,hFourteen,List.cons_append,Nat.reduceAdd] using hState
    exact False.elim
      (terminal16_excess_reverse_impossible (T++[4,10]) 4
        hExcess hPadBound hPadReverse)

/-- Both positive phase19 ports identify the second phase17 cell and
the following phase19 source/image ports, with the SAME full map. -/
theorem phase18_six_small_second_positive_cut
    (W A : List Nat) (f : Nat)
    (hfLo : 1≤f) (hfHi : f≤4)
    (hW : bounded W) (hA : bounded A)
    (hImage18 : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (6::f::W) 0 1))
    (hAImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned A 0 0))
    (hAReverse : exitCarry A.reverse 0=1)
    (hAImageReverse :
      exitCarry (N152CarrySeparation.NeutralRunInverse.aligned A 0 0).reverse 0=1)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (6::f::W) 0 1)
      1 0
      (exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (6::f::W) 0 1).reverse 0)
      2=(4::A)++[4]) :
    f=3 ∧ exitCarry W.reverse 1=0 ∧
      ∃ L : List Nat, A=9::L ∧ bounded L ∧
        bounded (N152CarrySeparation.NeutralRunInverse.aligned L 0 0) ∧
        exitCarry L.reverse 0=1 ∧
        exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned L 0 0).reverse 0=1 := by
  let s := exitCarry W.reverse 1
  have hs : s≤1 := exit_bound W.reverse 1 (by decide)
    (fun x hx => hW x (List.mem_reverse.mp hx))
  have hFReverse : exitCarry (f::W).reverse 1=0 := by
    have hh : (f+s)/10=0 := by omega
    simpa only [List.reverse_cons,exit_append,exitCarry,s] using hh
  let I := N152CarrySeparation.NeutralRunInverse.aligned W 0 1
  let k := 2*f+s
  have hkLo : 2≤k := by dsimp only [k]; omega
  have hkHi : k≤9 := by dsimp only [k]; omega
  have hfMod : f%10=f := by omega
  have hfDiv : f/10=0 := by omega
  have hfsMod : (f+s)%10=f+s := by omega
  have hInner :
      N152CarrySeparation.NeutralRunInverse.aligned (f::W) 0 1=k::I := by
    rw [aligned_cons]
    change (f%10+(f+s)%10)::
      N152CarrySeparation.NeutralRunInverse.aligned W (f/10) 1=k::I
    rw [hfMod,hfsMod,hfDiv]
    exact congrArg (fun n : Nat => n::I) (by dsimp only [k]; omega)
  have hOuter :
      N152CarrySeparation.NeutralRunInverse.aligned (6::f::W) 0 1=
        12::N152CarrySeparation.NeutralRunInverse.aligned (f::W) 0 1 := by
    simpa only [hFReverse,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
      using aligned_cons 6 (f::W) 0 1
  have hAlign :
      N152CarrySeparation.NeutralRunInverse.aligned (6::f::W) 0 1=12::k::I :=
    hOuter.trans (congrArg (List.cons 12) hInner)
  have hI : bounded I := fun x hx => hImage18 x
    (by rw [hAlign]; exact List.mem_cons_of_mem 12 (List.mem_cons_of_mem k hx))
  let j := exitCarry I.reverse 0
  have hj : j≤1 := exit_bound I.reverse 0 (by decide)
    (fun x hx => hI x (List.mem_reverse.mp hx))
  have hWholeReverse : exitCarry (12::k::I).reverse 0=1 := by
    simp only [List.reverse_cons,exit_append,exitCarry]
    change (12+(k+j)/10)/10=1
    omega
  have hPad : (12+(k+j)/10)%10=2+(k+j)/10 := by omega
  have hANe : A≠[] := by
    intro hn
    simp only [hn,List.reverse_nil,exitCarry] at hAReverse
    omega
  obtain ⟨a,L,hAWord⟩ : ∃ a L, A=a::L := by
    cases A with
    | nil => exact False.elim (hANe rfl)
    | cons a L => exact ⟨a,L,rfl⟩
  have hExpanded :
      4::((k+1)%10+(2+(k+j)/10))::
        paddedScan I ((k+1)/10) 0 ((k+j)%10) 2=4::a::(L++[4]) := by
    have hh := hMap
    rw [hAlign,hWholeReverse] at hh
    simpa only [padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
      j,hPad,hAWord,List.cons_append,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
      using hh
  have hHead : a=(2*f+s+1)%10+2+(2*f+s+j)/10 := by
    have hh := (List.cons.inj (List.cons.inj hExpanded).2).1
    change (k+1)%10+(2+(k+j)/10)=a at hh
    dsimp only [k] at hh
    omega
  have hL : bounded L := fun x hx => hA x
    (by rw [hAWord]; exact List.mem_cons_of_mem a hx)
  let r := exitCarry L.reverse 0
  have hr : r≤1 := exit_bound L.reverse 0 (by decide)
    (fun x hx => hL x (List.mem_reverse.mp hx))
  let c := a%10+(a+r)%10
  let J := N152CarrySeparation.NeutralRunInverse.aligned L (a/10) 0
  have hAAlign :
      N152CarrySeparation.NeutralRunInverse.aligned A 0 0=c::J := by
    simp only [hAWord,aligned_cons,Nat.add_zero,c,J,r]
  have hJ : bounded J := fun x hx => hAImage x
    (by rw [hAAlign]; exact List.mem_cons_of_mem c hx)
  let v := exitCarry J.reverse 0
  have hv : v≤1 := exit_bound J.reverse 0 (by decide)
    (fun x hx => hJ x (List.mem_reverse.mp hx))
  have hSource : (a+r)/10=1 := by
    simpa only [hAWord,List.reverse_cons,exit_append,exitCarry,r] using hAReverse
  have hImage : (a%10+(a+r)%10+v)/10=1 := by
    simpa only [hAAlign,List.reverse_cons,exit_append,exitCarry,c,v]
      using hAImageReverse
  obtain ⟨hfThree,hsZero,haNine⟩ :=
    phase18_two_positive_scalar f s j a r v
      hfLo hfHi hs hj hr hv hHead hSource hImage
  have hrOne : r=1 := by omega
  have hvOne : v=1 := by omega
  refine ⟨hfThree,by simpa only [s] using hsZero,L,
    by simpa only [haNine] using hAWord,hL,?_,?_,?_⟩
  · simpa only [J,haNine,Nat.reduceDiv] using hJ
  · simpa only [r] using hrOne
  · simpa only [v,J,haNine,Nat.reduceDiv] using hvOne

/-- Arbitrary tails are excluded by the SAME three early maps and
the two later positive ports. No finite language or word-length bound is used. -/
theorem b537_c_four_nine_positive_phase19_tail_impossible
    (D B E A : List Nat)
    (hD : bounded D) (hB : bounded B) (hE : bounded E) (hA : bounded A)
    (hImage14 : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (4::9::D) 1 0))
    (hImage16 : bounded (N152CarrySeparation.NeutralRunInverse.aligned B 1 1))
    (hImage18 : bounded (N152CarrySeparation.NeutralRunInverse.aligned E 0 1))
    (hAImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned A 0 0))
    (hDReverse : exitCarry D.reverse 0=1)
    (hDState : Terminal16State (D++[4,10]) 4)
    (hAReverse : exitCarry A.reverse 0=1)
    (hAImageReverse :
      exitCarry (N152CarrySeparation.NeutralRunInverse.aligned A 0 0).reverse 0=1)
    (h14 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (4::9::D) 1 0)
      0 0 0 8=B++[16])
    (h16 : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned B 1 1)
      0 1
      (5+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned B 1 1).reverse 1)
      4=E)
    (h18 : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned E 0 1)
      1 0
      (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned E 0 1).reverse 0)
      2=(4::A)++[4]) : False := by
  obtain ⟨V,W,u,v,hBWord,hEWord,huDef,hu,hvDef,hv,hV,hVImage,hW,h14Tail,h16Tail⟩ :=
    b537_c_four_nine_phase14_16_complete_cut D B E hD hB hE
      hImage14 hImage16 hDReverse h14 h16
  have hfLo : 1≤2*u+v+1 := by omega
  have hfHi : 2*u+v+1≤4 := by omega
  have hImage18Word : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (6::(2*u+v+1)::W) 0 1) := by
    simpa only [hEWord] using hImage18
  have h18Word : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (6::(2*u+v+1)::W) 0 1)
      1 0
      (exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (6::(2*u+v+1)::W) 0 1).reverse 0)
      2=(4::A)++[4] := by
    simpa only [hEWord] using h18
  obtain ⟨hfThree,hWReverse,L,hAWord,hL,hLImage,hLReverse,hLImageReverse⟩ :=
    phase18_six_small_second_positive_cut W A (2*u+v+1)
      hfLo hfHi hW hA hImage18Word hAImage hAReverse hAImageReverse h18Word
  have huOne : u=1 := by omega
  have hvZero : v=0 := by omega
  have hEThree : E=6::3::W := by simpa only [hfThree] using hEWord
  have hAlign14 :
      N152CarrySeparation.NeutralRunInverse.aligned (4::9::D) 1 0=
        10::9::N152CarrySeparation.NeutralRunInverse.aligned D 0 0 := by
    simp only [aligned_cons,List.reverse_cons,exit_append,exitCarry,hDReverse,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hDImage : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned D 0 0) := fun x hx => hImage14 x
    (by rw [hAlign14]; exact List.mem_cons_of_mem 10 (List.mem_cons_of_mem 9 hx))
  have hDImageReverse :
      exitCarry (N152CarrySeparation.NeutralRunInverse.aligned D 0 0).reverse 0=1 := by
    simpa only [huOne] using huDef.symm
  obtain ⟨D1,hDNine,hD1,hD1Image,hD1Reverse,hD1ImageReverse⟩ :=
    terminal_four_double_positive_nine D hD hDImage hDReverse hDImageReverse hDState
  have hDAlignNine :
      N152CarrySeparation.NeutralRunInverse.aligned D 0 0=
        9::N152CarrySeparation.NeutralRunInverse.aligned D1 0 0 := by
    simp only [hDNine,aligned_cons,hD1Reverse,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hVFirst : (V++[16]).headD 0=0 := by
    have hh := congrArg (fun Z : List Nat => Z.headD 0) h14Tail
    rw [hDAlignNine,padded_scan_cons] at hh
    simpa only [huOne,List.headD_cons,Nat.reduceAdd,Nat.reduceMod] using hh.symm
  have hVNe : V≠[] := by
    intro hn
    simp only [hn,List.nil_append,List.headD_cons] at hVFirst
    omega
  obtain ⟨V1,hVWord⟩ : ∃ V1 : List Nat, V=0::V1 := by
    cases V with
    | nil => exact False.elim (hVNe rfl)
    | cons b V1 =>
        have hb : b=0 := by
          simpa only [List.cons_append,List.headD_cons] using hVFirst
        exact ⟨V1,by rw [hb]⟩
  have hV1 : bounded V1 := fun x hx => hV x
    (by rw [hVWord]; exact List.mem_cons_of_mem 0 hx)
  let w := exitCarry V1.reverse 1
  have hw : w≤1 := exit_bound V1.reverse 1 (by decide)
    (fun x hx => hV1 x (List.mem_reverse.mp hx))
  let J := N152CarrySeparation.NeutralRunInverse.aligned V1 0 1
  have hwMod : w%10=w := by omega
  have hwDiv : w/10=0 := by omega
  have hVAlign :
      N152CarrySeparation.NeutralRunInverse.aligned V 0 1=w::J := by
    simp only [hVWord,aligned_cons,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
      Nat.zero_add,hwMod,J,w]
  have hJ : bounded J := fun x hx => hVImage x
    (by rw [hVAlign]; exact List.mem_cons_of_mem w hx)
  let j := exitCarry J.reverse 1
  have hj : j≤1 := exit_bound J.reverse 1 (by decide)
    (fun x hx => hJ x (List.mem_reverse.mp hx))
  have hVImageReverse :
      exitCarry (N152CarrySeparation.NeutralRunInverse.aligned V 0 1).reverse 1=0 := by
    rw [hVAlign]
    simp only [List.reverse_cons,exit_append,exitCarry]
    change (w+j)/10=0
    omega
  have hBase : 2*u+v=2 := by omega
  have hwjMod : (w+j)%10=w+j := by omega
  let W1 := paddedScan J 0 1 (w+j) 4
  have hWWord : W=(w+2)::W1 := by
    have hh := h16Tail
    rw [hBase,hVImageReverse,Nat.add_zero,hVAlign] at hh
    have hExpanded : (w+2)::paddedScan J 0 1 (w+j) 4=W := by
      simpa only [padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
        j,hwMod,hwDiv,hwjMod,Nat.add_zero] using hh
    exact hExpanded.symm
  have hW1 : bounded W1 := fun x hx => hW x
    (by rw [hWWord]; exact List.mem_cons_of_mem (w+2) hx)
  let e := exitCarry W1.reverse 1
  have he : e≤1 := exit_bound W1.reverse 1 (by decide)
    (fun x hx => hW1 x (List.mem_reverse.mp hx))
  have hThirdReverse : exitCarry ((w+2)::W1).reverse 1=0 := by
    have hh : (w+2+e)/10=0 := by omega
    simpa only [List.reverse_cons,exit_append,exitCarry,e] using hh
  have hMiddleReverse : exitCarry (3::(w+2)::W1).reverse 1=0 := by
    have hh : (3+(w+2+e)/10)/10=0 := by omega
    simpa only [List.reverse_cons,exit_append,exitCarry,e] using hh
  let K := N152CarrySeparation.NeutralRunInverse.aligned W1 0 1
  let g := 2*(w+2)+e
  have hgLo : 4≤g := by dsimp only [g]; omega
  have hgHi : g≤7 := by dsimp only [g]; omega
  have hSmallMod : (w+2)%10=w+2 := by omega
  have hSmalleMod : (w+2+e)%10=w+2+e := by omega
  have hSmallDiv : (w+2)/10=0 := by omega
  have hThirdAlign :
      N152CarrySeparation.NeutralRunInverse.aligned ((w+2)::W1) 0 1=g::K := by
    rw [aligned_cons]
    change ((w+2)%10+(w+2+e)%10)::
      N152CarrySeparation.NeutralRunInverse.aligned W1 ((w+2)/10) 1=g::K
    rw [hSmallMod,hSmalleMod,hSmallDiv]
    exact congrArg (fun n : Nat => n::K) (by dsimp only [g]; omega)
  have hMiddleAlign :
      N152CarrySeparation.NeutralRunInverse.aligned (3::(w+2)::W1) 0 1=6::g::K := by
    simpa only [hThirdReverse,hThirdAlign,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
      using aligned_cons 3 ((w+2)::W1) 0 1
  have hEDeep : E=6::3::(w+2)::W1 := by
    simpa only [hWWord] using hEThree
  have hEAlign :
      N152CarrySeparation.NeutralRunInverse.aligned E 0 1=12::6::g::K := by
    rw [hEDeep,aligned_cons]
    simp only [hMiddleReverse,hMiddleAlign,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hK : bounded K := fun x hx => hImage18 x
    (by rw [hEAlign]; exact List.mem_cons_of_mem 12
      (List.mem_cons_of_mem 6 (List.mem_cons_of_mem g hx)))
  let q := exitCarry K.reverse 0
  have hq : q≤1 := exit_bound K.reverse 0 (by decide)
    (fun x hx => hK x (List.mem_reverse.mp hx))
  have hgqDiv : (g+q)/10=0 := by omega
  have hgqMod : (g+q)%10=g+q := by omega
  have hgDiv : g/10=0 := by omega
  have hgMod : g%10=g := by omega
  have hEImageReverse : exitCarry (12::6::g::K).reverse 0=1 := by
    simp only [List.reverse_cons,exit_append,exitCarry]
    change (12+(6+(g+q)/10)/10)/10=1
    omega
  have hExpanded18 :
      4::9::(g+6)::paddedScan K 0 0 (g+q) 2=4::9::(L++[4]) := by
    have hh := h18
    rw [hEAlign,hEImageReverse] at hh
    simpa only [padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
      q,hgqDiv,hgqMod,hgMod,hgDiv,hAWord,List.cons_append,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,Nat.add_zero] using hh
  have hLMap : (g+6)::paddedScan K 0 0 (g+q) 2=L++[4] :=
    (List.cons.inj (List.cons.inj hExpanded18).2).2
  have hLNe : L≠[] := by
    intro hn
    simp only [hn,List.reverse_nil,exitCarry] at hLReverse
    omega
  obtain ⟨a,Z,hLWord⟩ : ∃ a Z, L=a::Z := by
    cases L with
    | nil => exact False.elim (hLNe rfl)
    | cons a Z => exact ⟨a,Z,rfl⟩
  have hHead : g+6=a := by
    have hh := congrArg (fun T : List Nat => T.headD 0) hLMap
    simpa only [hLWord,List.cons_append,List.headD_cons] using hh
  have haLo : 10≤a := by omega
  have haHi : a≤13 := by omega
  have hZ : bounded Z := fun x hx => hL x
    (by rw [hLWord]; exact List.mem_cons_of_mem a hx)
  let r := exitCarry Z.reverse 0
  have hr : r≤1 := exit_bound Z.reverse 0 (by decide)
    (fun x hx => hZ x (List.mem_reverse.mp hx))
  let c := a%10+(a+r)%10
  let H := N152CarrySeparation.NeutralRunInverse.aligned Z (a/10) 0
  have hLAlign :
      N152CarrySeparation.NeutralRunInverse.aligned L 0 0=c::H := by
    simp only [hLWord,aligned_cons,Nat.add_zero,c,H,r]
  have hH : bounded H := fun x hx => hLImage x
    (by rw [hLAlign]; exact List.mem_cons_of_mem c hx)
  let z := exitCarry H.reverse 0
  have hz : z≤1 := exit_bound H.reverse 0 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have hSource : (a+r)/10=1 := by
    simpa only [hLWord,List.reverse_cons,exit_append,exitCarry,r] using hLReverse
  have hImage : (a%10+(a+r)%10+z)/10=1 := by
    simpa only [hLAlign,List.reverse_cons,exit_append,exitCarry,c,z]
      using hLImageReverse
  have hChoice :=
    (double_positive_small_head_scalar a r z (by omega) hr hz hSource hImage).1
  rcases hChoice with hNine|hFourteen <;> omega

#print axioms double_positive_small_head_scalar
#print axioms phase18_two_positive_scalar
#print axioms terminal_four_double_positive_nine
#print axioms phase18_six_small_second_positive_cut
#print axioms b537_c_four_nine_positive_phase19_tail_impossible
end B537CFourNinePositivePorts
end UniformCapLeftTailDynamics
