import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenHeadSeventeenCollar

/-! Strict middle-tail restrictions on the same head17/state7 trace.
The complete54/56/58 maps and the existing F59 head interval exclude
D55 heads9 and14. Their C53 predecessors therefore have correlated
following outlets. No new original guard or independent tail is used.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open PhaseFiftyThreeSeventeenFollowingPositive PhaseFiftyThreeSeventeenLateRecurrence
open PhaseFiftyThreeSeventeenHeadSeventeenCollar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFiftyThreeSeventeenMiddlePortObstruction

private theorem positive_head_word (X : List Nat) (n : Nat)
    (hn : 0<n) (hh : X.headD 0=n) : X=n::X.tail := by
  cases X with
  | nil =>
    simp only [List.headD_nil] at hh
    omega
  | cons x T =>
    have hx : x=n := by simpa only [List.headD_cons] using hh
    simpa only [List.tail_cons] using congrArg (fun y : Nat => y::T) hx

private theorem phase58_nine_impossible
    (Q : Nat → List Nat) (C D E F K R A B : List Nat)
    (h : SeventeenHeadSeventeenData Q C D E F K R A B)
    (hNine : E.headD 0=9) : False := by
  have hWord := positive_head_word E 9 (by decide) hNine
  have hT : bounded E.tail := fun x hx => h.earlier.second_bounded x
    (by rw [hWord]; exact List.mem_cons_of_mem 9 hx)
  let u := exitCarry E.tail.reverse 1
  have hu : u≤1 := exit_bound E.tail.reverse 1 (by decide)
    (fun x hx => hT x (List.mem_reverse.mp hx))
  have hExit : (9+u)/10=1 := by
    have hh := congrArg (fun W : List Nat => exitCarry W.reverse 1) hWord
    have he : exitCarry E.reverse 1=1 := h.earlier.second_port.symm
    change exitCarry E.reverse 1=exitCarry (9::E.tail).reverse 1 at hh
    rw [he] at hh
    simpa only [List.reverse_cons,exit_append,exitCarry,u] using hh.symm
  have huOne : u=1 := by omega
  let I := aligned E.tail 1 1
  have hImage : aligned E 1 1=0::I := by
    calc
      aligned E 1 1=aligned (9::E.tail) 1 1 :=
        congrArg (fun W : List Nat => aligned W 1 1) hWord
      _=0::I := by
        simpa only [u,show exitCarry E.tail.reverse 1=1 from huOne,
          Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,I] using aligned_cons 9 E.tail 1 1
  have hI : bounded I := fun x hx => h.earlier.image58_bounded x
    (by rw [hImage]; exact List.mem_cons_of_mem 0 hx)
  let v := exitCarry I.reverse 1
  have hv : v≤1 := exit_bound I.reverse 1 (by decide)
    (fun x hx => hI x (List.mem_reverse.mp hx))
  have hImageExit : exitCarry (aligned E 1 1).reverse 1=0 := by
    rw [hImage,List.reverse_cons,exit_append]
    change (0+v)/10=0
    exact Nat.div_eq_of_lt (by omega)
  have hMap : paddedScan (aligned E 1 1) 0 1
      (5+exitCarry (aligned E 1 1).reverse 1) 4=F++[10] := by
    simpa only [Nat.reduceMul,Nat.reduceAdd] using h.earlier.residual58
  have hh := congrArg (fun W : List Nat => W.headD 0) hMap
  rw [hImageExit,hImage,padded_scan_cons] at hh
  have hF : (F++[10]).headD 0=5 := by
    simpa only [List.headD_cons,Nat.add_zero,Nat.reduceMod,Nat.reduceAdd] using hh.symm
  have hFne : F≠[] := by
    intro hz
    have hf := h.source59_head_lower
    simp only [hz,List.headD_nil] at hf
    omega
  obtain ⟨f,V,hFW⟩ := List.exists_cons_of_ne_nil hFne
  have hf5 : F.headD 0=5 := by
    simpa only [hFW,List.cons_append,List.headD_cons] using hF
  have hfLower := h.source59_head_lower
  omega

private theorem phase58_seventeen_impossible
    (Q : Nat → List Nat) (C D E F K R A B : List Nat)
    (h : SeventeenHeadSeventeenData Q C D E F K R A B)
    (hSeventeen : E.headD 0=17) : False := by
  have hWord := positive_head_word E 17 (by decide) hSeventeen
  have hT : bounded E.tail := fun x hx => h.earlier.second_bounded x
    (by rw [hWord]; exact List.mem_cons_of_mem 17 hx)
  let u := exitCarry E.tail.reverse 1
  have hu : u≤1 := exit_bound E.tail.reverse 1 (by decide)
    (fun x hx => hT x (List.mem_reverse.mp hx))
  let I := aligned E.tail 1 1
  have hMod : (17+u)%10=7+u := by
    rw [Nat.mod_eq_sub_mod (show 10≤17+u by omega),
      Nat.mod_eq_of_lt (show 17+u-10<10 by omega)]
    omega
  have hCoeff : (17+1)%10+(17+u)%10=15+u := by
    rw [hMod]
    simp only [Nat.reduceAdd,Nat.reduceMod]
    omega
  have hImage : aligned E 1 1=(15+u)::I := by
    calc
      aligned E 1 1=aligned (17::E.tail) 1 1 :=
        congrArg (fun W : List Nat => aligned W 1 1) hWord
      _=(15+u)::I := by
        rw [aligned_cons]
        change ((17+1)%10+(17+u)%10)::I=(15+u)::I
        exact congrArg (fun z : Nat => z::I) hCoeff
  have hI : bounded I := fun x hx => h.earlier.image58_bounded x
    (by rw [hImage]; exact List.mem_cons_of_mem (15+u) hx)
  let v := exitCarry I.reverse 1
  have hv : v≤1 := exit_bound I.reverse 1 (by decide)
    (fun x hx => hI x (List.mem_reverse.mp hx))
  have hImageExit : exitCarry (aligned E 1 1).reverse 1=1 := by
    rw [hImage,List.reverse_cons,exit_append]
    change (15+u+v)/10=1
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  have hGMod : (15+u)%10=5+u := by
    rw [Nat.mod_eq_sub_mod (show 10≤15+u by omega),
      Nat.mod_eq_of_lt (show 15+u-10<10 by omega)]
    omega
  have hMap : paddedScan (aligned E 1 1) 0 1
      (5+exitCarry (aligned E 1 1).reverse 1) 4=F++[10] := by
    simpa only [Nat.reduceMul,Nat.reduceAdd] using h.earlier.residual58
  have hh := congrArg (fun W : List Nat => W.headD 0) hMap
  rw [hImageExit,hImage,padded_scan_cons] at hh
  have hF : (F++[10]).headD 0=11+u := by
    simp only [List.headD_cons,Nat.add_zero,hGMod,Nat.reduceAdd] at hh
    omega
  have hFne : F≠[] := by
    intro hz
    have hf := h.source59_head_lower
    simp only [hz,List.headD_nil] at hf
    omega
  obtain ⟨f,V,hFW⟩ := List.exists_cons_of_ne_nil hFne
  have hf : F.headD 0=11+u := by
    simpa only [hFW,List.cons_append,List.headD_cons] using hF
  have hfUpper := h.source59_head_upper
  omega

private theorem phase56_nine_image_impossible
    (Q : Nat → List Nat) (C D E F K R A B I : List Nat)
    (h : SeventeenHeadSeventeenData Q C D E F K R A B)
    (hImage : aligned D 0 0=9::I) : False := by
  have hI : bounded I := fun x hx => h.earlier.image56_bounded x
    (by rw [hImage]; exact List.mem_cons_of_mem 9 hx)
  let v := exitCarry I.reverse 0
  have hv : v≤1 := exit_bound I.reverse 0 (by decide)
    (fun x hx => hI x (List.mem_reverse.mp hx))
  let q := (9+v)/10
  have hq : q≤1 := by omega
  have hImageExit : exitCarry (aligned D 0 0).reverse 0=q := by
    simp only [hImage,List.reverse_cons,exit_append,exitCarry,q,v]
  have hMap : paddedScan (aligned D 0 0) 1 0
      (8+exitCarry (aligned D 0 0).reverse 0) 8=E++[16] := by
    simpa only [Nat.reduceAdd] using h.earlier.residual56
  have hh := congrArg (fun W : List Nat => W.headD 0) hMap
  rw [hImageExit,hImage,padded_scan_cons] at hh
  have hHead : (E++[16]).headD 0=8+q := by
    simpa only [List.headD_cons,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using hh.symm
  have hEne : E≠[] := by
    intro hz
    have hb : (16:Nat)=8+q := by
      simpa only [hz,List.nil_append,List.headD_cons] using hHead
    omega
  obtain ⟨e,T,hEWord⟩ := List.exists_cons_of_ne_nil hEne
  have he : e=8+q := by
    simpa only [hEWord,List.cons_append,List.headD_cons] using hHead
  have hT : bounded T := fun x hx => h.earlier.second_bounded x
    (by rw [hEWord]; exact List.mem_cons_of_mem e hx)
  let t := exitCarry T.reverse 1
  have ht : t≤1 := exit_bound T.reverse 1 (by decide)
    (fun x hx => hT x (List.mem_reverse.mp hx))
  have hEExit : (e+t)/10=1 := by
    simpa only [hEWord,List.reverse_cons,exit_append,exitCarry,t] using h.earlier.second_port.symm
  have hqOne : q=1 := by omega
  have hNine : E.headD 0=9 := by
    simp only [hEWord,List.headD_cons]
    omega
  exact phase58_nine_impossible Q C D E F K R A B h hNine

structure SeventeenMiddlePortData
    (Q : Nat → List Nat) (C D E F K R A B : List Nat) : Prop where
  earlier : SeventeenHeadSeventeenData Q C D E F K R A B
  head55_tail_not_nine : D.headD 0≠9
  head55_tail_not_fourteen : D.headD 0≠14
  source53_eleven_tail_one : C.headD 0=11 → exitCarry C.tail.reverse 1=1
  source53_thirteen_tail_zero : C.headD 0=13 → exitCarry C.tail.reverse 1=0

theorem phase53_head17_middle_extreme_rows_excluded
    (Q : Nat → List Nat) (C D E F K R A B : List Nat)
    (h : SeventeenHeadSeventeenData Q C D E F K R A B) :
    SeventeenMiddlePortData Q C D E F K R A B := by
  have hDNine : D.headD 0≠9 := by
    intro hd
    have hWord := positive_head_word D 9 (by decide) hd
    have hT : bounded D.tail := fun x hx => h.earlier.first_bounded x
      (by rw [hWord]; exact List.mem_cons_of_mem 9 hx)
    let u := exitCarry D.tail.reverse 0
    have hu : u≤1 := exit_bound D.tail.reverse 0 (by decide)
      (fun x hx => hT x (List.mem_reverse.mp hx))
    have hExit : (9+u)/10=1 := by
      have hh := congrArg (fun W : List Nat => exitCarry W.reverse 0) hWord
      have hdOne : exitCarry D.reverse 0=1 := h.earlier.first_port.symm
      change exitCarry D.reverse 0=exitCarry (9::D.tail).reverse 0 at hh
      rw [hdOne] at hh
      simpa only [List.reverse_cons,exit_append,exitCarry,u] using hh.symm
    have huOne : u=1 := by omega
    have hImage : aligned D 0 0=9::aligned D.tail 0 0 := by
      calc
        aligned D 0 0=aligned (9::D.tail) 0 0 :=
          congrArg (fun W : List Nat => aligned W 0 0) hWord
        _=9::aligned D.tail 0 0 := by
          simpa only [show exitCarry D.tail.reverse 0=1 from huOne,
            Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using aligned_cons 9 D.tail 0 0
    exact phase56_nine_image_impossible Q C D E F K R A B (aligned D.tail 0 0) h hImage
  have hDFourteen : D.headD 0≠14 := by
    intro hd
    have hWord := positive_head_word D 14 (by decide) hd
    have hT : bounded D.tail := fun x hx => h.earlier.first_bounded x
      (by rw [hWord]; exact List.mem_cons_of_mem 14 hx)
    let u := exitCarry D.tail.reverse 0
    have hu : u≤1 := exit_bound D.tail.reverse 0 (by decide)
      (fun x hx => hT x (List.mem_reverse.mp hx))
    let I := aligned D.tail 1 0
    have hMod : (14+u)%10=4+u := by
      rw [Nat.mod_eq_sub_mod (show 10≤14+u by omega),
        Nat.mod_eq_of_lt (show 14+u-10<10 by omega)]
      omega
    have hCoeff : (14+0)%10+(14+u)%10=8+u := by
      rw [hMod]
      simp only [Nat.reduceAdd,Nat.reduceMod]
      omega
    have hImage : aligned D 0 0=(8+u)::I := by
      calc
        aligned D 0 0=aligned (14::D.tail) 0 0 :=
          congrArg (fun W : List Nat => aligned W 0 0) hWord
        _=(8+u)::I := by
          rw [aligned_cons]
          change ((14+0)%10+(14+u)%10)::I=(8+u)::I
          exact congrArg (fun z : Nat => z::I) hCoeff
    by_cases huZero : u=0
    · have hImageEight : aligned D 0 0=8::I := by
        simpa only [huZero,Nat.add_zero] using hImage
      have hI : bounded I := fun x hx => h.earlier.image56_bounded x
        (by rw [hImageEight]; exact List.mem_cons_of_mem 8 hx)
      let v := exitCarry I.reverse 0
      have hv : v≤1 := exit_bound I.reverse 0 (by decide)
        (fun x hx => hI x (List.mem_reverse.mp hx))
      have hImageExit : exitCarry (aligned D 0 0).reverse 0=0 := by
        rw [hImageEight,List.reverse_cons,exit_append]
        change (8+v)/10=0
        exact Nat.div_eq_of_lt (by omega)
      have hMap : paddedScan (aligned D 0 0) 1 0
          (8+exitCarry (aligned D 0 0).reverse 0) 8=E++[16] := by
        simpa only [Nat.reduceAdd] using h.earlier.residual56
      have hh := congrArg (fun W : List Nat => W.headD 0) hMap
      rw [hImageExit,hImageEight,padded_scan_cons] at hh
      have hHead : (E++[16]).headD 0=17 := by
        simpa only [List.headD_cons,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using hh.symm
      have hEne : E≠[] := by
        intro hz
        have hb : (16:Nat)=17 := by
          simpa only [hz,List.nil_append,List.headD_cons] using hHead
        omega
      obtain ⟨e,V,hEW⟩ := List.exists_cons_of_ne_nil hEne
      have hSeventeen : E.headD 0=17 := by
        simpa only [hEW,List.cons_append,List.headD_cons] using hHead
      exact phase58_seventeen_impossible Q C D E F K R A B h hSeventeen
    · have huOne : u=1 := by omega
      have hImageNine : aligned D 0 0=9::I := by
        simpa only [huOne,Nat.reduceAdd] using hImage
      exact phase56_nine_image_impossible Q C D E F K R A B I h hImageNine
  have hCEleven : C.headD 0=11 → exitCarry C.tail.reverse 1=1 := by
    intro hc
    have hWord := positive_head_word C 11 (by decide) hc
    have hT : bounded C.tail := fun x hx => h.earlier.earlier.bounded_tail x
      (by rw [hWord]; exact List.mem_cons_of_mem 11 hx)
    let u := exitCarry C.tail.reverse 1
    have hu : u≤1 := exit_bound C.tail.reverse 1 (by decide)
      (fun x hx => hT x (List.mem_reverse.mp hx))
    by_cases huZero : u=0
    · let I := aligned C.tail 1 1
      have hImage : aligned C 1 1=3::I := by
        calc
          aligned C 1 1=aligned (11::C.tail) 1 1 :=
            congrArg (fun W : List Nat => aligned W 1 1) hWord
          _=3::I := by
            simpa only [show exitCarry C.tail.reverse 1=0 from huZero,
              Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,I] using aligned_cons 11 C.tail 1 1
      have hI : bounded I := fun x hx => h.earlier.image54_bounded x
        (by rw [hImage]; exact List.mem_cons_of_mem 3 hx)
      let v := exitCarry I.reverse 0
      have hv : v≤1 := exit_bound I.reverse 0 (by decide)
        (fun x hx => hI x (List.mem_reverse.mp hx))
      have hImageExit : exitCarry (aligned C 1 1).reverse 0=0 := by
        rw [hImage,List.reverse_cons,exit_append]
        change (3+v)/10=0
        exact Nat.div_eq_of_lt (by omega)
      have hh := congrArg (fun W : List Nat => W.headD 0) h.earlier.residual54
      rw [hImageExit,hImage,padded_scan_cons] at hh
      have hD : D.headD 0=9 := by
        simpa only [List.headD_cons,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using hh.symm
      exact False.elim (hDNine hD)
    · change u=1
      omega
  have hCThirteen : C.headD 0=13 → exitCarry C.tail.reverse 1=0 := by
    intro hc
    have hWord := positive_head_word C 13 (by decide) hc
    have hT : bounded C.tail := fun x hx => h.earlier.earlier.bounded_tail x
      (by rw [hWord]; exact List.mem_cons_of_mem 13 hx)
    let u := exitCarry C.tail.reverse 1
    have hu : u≤1 := exit_bound C.tail.reverse 1 (by decide)
      (fun x hx => hT x (List.mem_reverse.mp hx))
    by_cases huZero : u=0
    · exact huZero
    · have huOne : u=1 := by omega
      let I := aligned C.tail 1 1
      have hImage : aligned C 1 1=8::I := by
        calc
          aligned C 1 1=aligned (13::C.tail) 1 1 :=
            congrArg (fun W : List Nat => aligned W 1 1) hWord
          _=8::I := by
            simpa only [show exitCarry C.tail.reverse 1=1 from huOne,
              Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,I] using aligned_cons 13 C.tail 1 1
      have hI : bounded I := fun x hx => h.earlier.image54_bounded x
        (by rw [hImage]; exact List.mem_cons_of_mem 8 hx)
      let v := exitCarry I.reverse 0
      have hv : v≤1 := exit_bound I.reverse 0 (by decide)
        (fun x hx => hI x (List.mem_reverse.mp hx))
      have hImageExit : exitCarry (aligned C 1 1).reverse 0=0 := by
        rw [hImage,List.reverse_cons,exit_append]
        change (8+v)/10=0
        exact Nat.div_eq_of_lt (by omega)
      have hh := congrArg (fun W : List Nat => W.headD 0) h.earlier.residual54
      rw [hImageExit,hImage,padded_scan_cons] at hh
      have hD : D.headD 0=14 := by
        simpa only [List.headD_cons,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using hh.symm
      exact False.elim (hDFourteen hD)
  exact
    { earlier := h
      head55_tail_not_nine := hDNine
      head55_tail_not_fourteen := hDFourteen
      source53_eleven_tail_one := hCEleven
      source53_thirteen_tail_zero := hCThirteen }

#print axioms phase53_head17_middle_extreme_rows_excluded
end PhaseFiftyThreeSeventeenMiddlePortObstruction
end UniformCapLeftTailDynamics
