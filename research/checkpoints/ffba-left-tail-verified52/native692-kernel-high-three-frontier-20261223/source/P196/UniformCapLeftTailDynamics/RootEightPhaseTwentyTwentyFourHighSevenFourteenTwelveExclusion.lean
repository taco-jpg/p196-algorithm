import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourHighSevenResidualTwoRows

/-! The same complete phase22 and phase24 residuals exclude the actual
phase21 prefix 7,10,10,14,12. The terminal16 state stays on the same
source, and the phase25 next head comes from the retained physical rows.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseTwentyFourTwentyEightHighThreeRows
open PhaseTwentyTwoTwentyEightHighThreeRows
open PhaseTwentyTwentyFourHighSevenActual
open PhaseTwentyTwentyFourHighSevenResidual
open PhaseTwentyTwentyFourHighSevenThreeOneExclusion
open PhaseTwentyTwentyFourHighSevenResidualTwoRows
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentyTwentyFourHighSevenFourteenTwelveExclusion

private theorem phase24_low_reverse_head_upper
    (e r g u d : Nat) (hr : r≤1) (hg : g≤18) (hu : u≤1)
    (hrev : (e+r)/10=0) (hcell : g=e%10+(e+r)%10)
    (hd : d≤7) (hhead : (g+1)%10+2+(g+u)/10=d) :
    e≤6 := by
  have her : e+r<10 := by omega
  have hem : e%10=e := Nat.mod_eq_of_lt (by omega)
  have herm : (e+r)%10=e+r := Nat.mod_eq_of_lt her
  rw [hem,herm] at hcell
  by_cases hsmall : g<10
  · omega
  · have hq : (g+u)/10=1 := by omega
    have hm : (g+1)%10=g+1-10 := by omega
    omega

theorem phase24_three_six_complete_cut
    (E V : List Nat) (d : Nat) (hE : bounded E)
    (hJ : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (3::6::E) 0 1))
    (hEr : exitCarry E.reverse 1=0)
    (hmap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (3::6::E) 0 1) 0 0
      (6+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (3::6::E) 0 1).reverse 0) 2=
      (12::9::d::V)++[4]) :
    bounded (N152CarrySeparation.NeutralRunInverse.aligned E 0 1) ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned E 0 1) 1 0
        (2+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned E 0 1).reverse 0) 2=
        (d::V)++[4] := by
  let J := N152CarrySeparation.NeutralRunInverse.aligned E 0 1
  have hSix : exitCarry (6::E).reverse 1=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hEr,
      Nat.reduceAdd,Nat.reduceDiv]
  have hImage :
      N152CarrySeparation.NeutralRunInverse.aligned (3::6::E) 0 1=6::12::J := by
    simp only [aligned_cons,hSix,hEr,J,Nat.reduceAdd,Nat.reduceMod,
      Nat.reduceDiv,Nat.add_zero]
  have hJE : bounded J := by
    intro x hx
    apply hJ x
    rw [hImage]
    exact List.mem_cons_of_mem 6 (List.mem_cons_of_mem 12 hx)
  let u := exitCarry J.reverse 0
  have hu : u≤1 := exit_bound J.reverse 0 (by decide)
    (fun x hx => hJE x (List.mem_reverse.mp hx))
  have hTail : exitCarry (12::J).reverse 0=1 := by
    rw [List.reverse_cons,exit_append]
    change (12+u)/10=1
    omega
  have hWhole : exitCarry (6::12::J).reverse 0=0 := by
    rw [List.reverse_cons,exit_append]
    change (6+exitCarry (12::J).reverse 0)/10=0
    rw [hTail]
  have hPad : (12+u)%10=2+u := by omega
  have hScan :
      paddedScan (6::12::J) 0 0
        (6+exitCarry (6::12::J).reverse 0) 2=
      12::9::paddedScan J 1 0 (2+u) 2 := by
    simp only [padded_scan_cons,hWhole,hTail,hPad,u,Nat.reduceAdd,
      Nat.reduceMod,Nat.reduceDiv,Nat.add_zero]
  have hm := hmap
  rw [hImage,hScan] at hm
  simp only [List.cons_append] at hm
  exact ⟨hJE,by simpa only [J,u] using (List.cons.inj (List.cons.inj hm).2).2⟩

theorem phase24_low_reverse_source_head_upper
    (E V : List Nat) (d : Nat) (hE : bounded E)
    (hJ : bounded (N152CarrySeparation.NeutralRunInverse.aligned E 0 1))
    (hEr : exitCarry E.reverse 1=0) (hd : d≤7)
    (hmap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned E 0 1) 1 0
      (2+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned E 0 1).reverse 0) 2=
      (d::V)++[4]) :
    E.headD 0≤6 := by
  have hEne : E≠[] := by
    intro hz
    have hbad : (1 : Nat)=0 := by
      simpa only [hz,List.reverse_nil,exitCarry] using hEr
    omega
  let J := N152CarrySeparation.NeutralRunInverse.aligned E 0 1
  obtain ⟨e,F,g,N,r,hEshape,_,hF,hrDef,hr,hcell,hJshape,hg,hN,_⟩ :=
    aligned_first_cell E J 0 hE hJ rfl hEne
  have hrev : (e+r)/10=0 := by
    simpa only [hEshape,List.reverse_cons,exit_append,exitCarry,←hrDef] using hEr
  let u := exitCarry N.reverse 0
  have hu : u≤1 := exit_bound N.reverse 0 (by decide)
    (fun x hx => hN x (List.mem_reverse.mp hx))
  have hJrev : exitCarry J.reverse 0=(g+u)/10 := by
    rw [hJshape,List.reverse_cons,exit_append]
    rfl
  have hh := congrArg (fun X : List Nat => X.headD 0) hmap
  change (paddedScan J 1 0 (2+exitCarry J.reverse 0) 2).headD 0=
    ((d::V)++[4]).headD 0 at hh
  rw [hJrev,hJshape,padded_scan_cons] at hh
  simp only [List.cons_append,List.headD_cons] at hh
  have he := phase24_low_reverse_head_upper e r g u d hr hg hu hrev
    (by simpa only [Nat.add_zero] using hcell) hd (by omega)
  simpa only [hEshape,List.headD_cons] using he

theorem phase22_fourteen_twelve_six_complete_cut
    (A E : List Nat) (hA : bounded A)
    (hH : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (14::12::A) 1 1))
    (hmap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (14::12::A) 1 1) 0 1
      (2+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (14::12::A) 1 1).reverse 1) 4=
      3::6::E) :
    exitCarry A.reverse 1=0 ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) 0 1
        (5+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned A 1 1).reverse 1) 4=E := by
  let r := exitCarry A.reverse 1
  have hr : r≤1 := exit_bound A.reverse 1 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  let G := N152CarrySeparation.NeutralRunInverse.aligned A 1 1
  have hTwelve : exitCarry (12::A).reverse 1=1 := by
    rw [List.reverse_cons,exit_append]
    change (12+r)/10=1
    omega
  have hMod12 : (12+r)%10=2+r := by omega
  have hAdd : 3+(2+r)=5+r := by omega
  have hImage :
      N152CarrySeparation.NeutralRunInverse.aligned (14::12::A) 1 1=
        10::(5+r)::G := by
    simp only [aligned_cons,hTwelve,hMod12,hAdd,G,r,Nat.reduceAdd,
      Nat.reduceMod,Nat.reduceDiv]
  have hG : bounded G := by
    intro x hx
    apply hH x
    rw [hImage]
    exact List.mem_cons_of_mem 10 (List.mem_cons_of_mem (5+r) hx)
  let u := exitCarry G.reverse 1
  have hu : u≤1 := exit_bound G.reverse 1 (by decide)
    (fun x hx => hG x (List.mem_reverse.mp hx))
  have hTail : exitCarry ((5+r)::G).reverse 1=0 := by
    rw [List.reverse_cons,exit_append]
    change (5+r+u)/10=0
    omega
  have hWhole : exitCarry (10::(5+r)::G).reverse 1=1 := by
    rw [List.reverse_cons,exit_append]
    change (10+exitCarry ((5+r)::G).reverse 1)/10=1
    rw [hTail]
  have hMod : (5+r+1)%10=6+r := by omega
  have hDiv : (5+r+1)/10=0 := by omega
  have hPad : (5+r+u)%10=5+r+u := by omega
  have hScan :
      paddedScan (10::(5+r)::G) 0 1
        (2+exitCarry (10::(5+r)::G).reverse 1) 4=
      3::(6+r)::paddedScan G 0 1 (5+r+u) 4 := by
    simp only [padded_scan_cons,hWhole,hTail,hMod,hDiv,hPad,u,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,Nat.add_zero]
  have hm := hmap
  rw [hImage,hScan] at hm
  have hc := (List.cons.inj hm).2
  have hh := (List.cons.inj hc).1
  have ht := (List.cons.inj hc).2
  have hr0 : r=0 := by omega
  exact ⟨hr0,hG,by simpa only [hr0,Nat.add_zero,G,u] using ht⟩

theorem terminal5_low_reverse_scan_forces_six
    (A E : List Nat) (hA : bounded A) (hE : bounded E)
    (hG : bounded (N152CarrySeparation.NeutralRunInverse.aligned A 1 1))
    (hAr : exitCarry A.reverse 1=0) (hState : Terminal16State A 5)
    (hUpper : E.headD 0≤6)
    (hmap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) 0 1
      (5+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned A 1 1).reverse 1) 4=E) :
    ∃ D, E=6::D ∧ bounded D ∧ D≠[] ∧ D.headD 0≤10 := by
  have hAne : A≠[] := by
    intro hz
    have hbad : (1 : Nat)=0 := by
      simpa only [hz,List.reverse_nil,exitCarry] using hAr
    omega
  let G := N152CarrySeparation.NeutralRunInverse.aligned A 1 1
  obtain ⟨a,F,g,N,r,hAshape,_,hF,hrDef,hr,hcell,hGshape,hg,hN,_⟩ :=
    aligned_first_cell A G 1 hA hG rfl hAne
  have hrev : (a+r)/10=0 := by
    simpa only [hAshape,List.reverse_cons,exit_append,exitCarry,←hrDef] using hAr
  have hLower := (terminal16_head_bounds A 5 hState).1
  simp only [hAshape,List.cons_append,List.headD_cons] at hLower
  have ha4 : 4≤a := by omega
  have har : a+r<10 := by omega
  have harm : (a+r)%10=a+r := Nat.mod_eq_of_lt har
  have hgl : 9≤g := by
    by_cases ha9 : a=9
    · have hr0 : r=0 := by omega
      have hg9 : g=9 := by
        simpa only [ha9,hr0,Nat.reduceAdd,Nat.reduceMod] using hcell
      omega
    · have ham : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
      rw [ham,harm] at hcell
      omega
  let u := exitCarry N.reverse 1
  have hu : u≤1 := exit_bound N.reverse 1 (by decide)
    (fun x hx => hN x (List.mem_reverse.mp hx))
  have hGrev : exitCarry G.reverse 1=(g+u)/10 := by
    rw [hGshape,List.reverse_cons,exit_append]
    rfl
  have hh := congrArg (fun X : List Nat => X.headD 0) hmap
  change (paddedScan G 0 1 (5+exitCarry G.reverse 1) 4).headD 0=E.headD 0 at hh
  rw [hGrev,hGshape,padded_scan_cons] at hh
  simp only [List.headD_cons,Nat.add_zero] at hh
  have hg10 : g=10 := by
    by_cases hg9 : g=9
    · have hgm : g%10=9 := by simp only [hg9,Nat.reduceMod]
      omega
    · have hge : 10≤g := by omega
      have hq : (g+u)/10=1 := by omega
      have hgm : g%10=g-10 := by omega
      omega
  have hGword : G=10::N := by simpa only [hg10] using hGshape
  have hGcarry : exitCarry G.reverse 1=1 := by
    rw [hGrev,hg10]
    omega
  have hPad : (10+u)%10=u := by omega
  let D := paddedScan N 1 1 u 4
  have hScan : paddedScan G 0 1 (5+exitCarry G.reverse 1) 4=6::D := by
    rw [hGcarry,hGword,padded_scan_cons]
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,hPad,D,u]
  have hEword : E=6::D := hmap.symm.trans hScan
  have hD : bounded D := by
    intro x hx
    apply hE x
    rw [hEword]
    exact List.mem_cons_of_mem 6 hx
  have hDne : D≠[] := by
    intro hz
    have hl : D.length=N.length+1 := padded_scan_length N 1 1 u 4
    rw [hz,List.length_nil] at hl
    omega
  have hDupper : D.headD 0≤10 := by
    have hb := (scan4_head_bounds N 1 1 u (by decide)).2
    change D.headD 0≤u+9 at hb
    omega
  exact ⟨D,hEword,hD,hDne,hDupper⟩

theorem phase24_six_forces_seven_complete_cut
    (D V : List Nat) (d : Nat) (hD : bounded D)
    (hJ : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (6::D) 0 1))
    (hd : d=5 ∨ d=7)
    (hmap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (6::D) 0 1) 1 0
      (2+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (6::D) 0 1).reverse 0) 2=
      (d::V)++[4]) :
    d=7 ∧ exitCarry D.reverse 1=1 ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned D 0 1) ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned D 0 1) 1 0
        (3+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned D 0 1).reverse 0) 2=
        V++[4] := by
  let r := exitCarry D.reverse 1
  have hr : r≤1 := exit_bound D.reverse 1 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  let K := N152CarrySeparation.NeutralRunInverse.aligned D 0 1
  have hMod6 : (6+r)%10=6+r := by omega
  have hAdd : 6+(6+r)=12+r := by omega
  have hImage :
      N152CarrySeparation.NeutralRunInverse.aligned (6::D) 0 1=(12+r)::K := by
    simp only [aligned_cons,hMod6,hAdd,K,r,Nat.reduceAdd,Nat.reduceMod,
      Nat.reduceDiv,Nat.add_zero]
  have hK : bounded K := by
    intro x hx
    apply hJ x
    rw [hImage]
    exact List.mem_cons_of_mem (12+r) hx
  let u := exitCarry K.reverse 0
  have hu : u≤1 := exit_bound K.reverse 0 (by decide)
    (fun x hx => hK x (List.mem_reverse.mp hx))
  have hWhole : exitCarry ((12+r)::K).reverse 0=1 := by
    rw [List.reverse_cons,exit_append]
    change (12+r+u)/10=1
    omega
  have hMod : (12+r+1)%10=3+r := by omega
  have hDiv : (12+r+1)/10=1 := by omega
  have hPad : (12+r+u)%10=2+r+u := by omega
  have hAddHead : (3+r)+3=6+r := by omega
  have hScan :
      paddedScan ((12+r)::K) 1 0
        (2+exitCarry ((12+r)::K).reverse 0) 2=
      (6+r)::paddedScan K 1 0 (2+r+u) 2 := by
    simp only [padded_scan_cons,hWhole,hMod,hDiv,hPad,hAddHead,u,Nat.reduceAdd]
  have hm := hmap
  rw [hImage,hScan] at hm
  simp only [List.cons_append] at hm
  have hh := (List.cons.inj hm).1
  have ht := (List.cons.inj hm).2
  have hr1 : r=1 := by rcases hd with hd|hd <;> omega
  have hd7 : d=7 := by omega
  exact ⟨hd7,hr1,hK,by simpa only [hr1,Nat.reduceAdd,K,u] using ht⟩

theorem phase24_reverse_one_head_ten_not_seven
    (D V : List Nat) (hD : bounded D) (hDne : D≠[])
    (hK : bounded (N152CarrySeparation.NeutralRunInverse.aligned D 0 1))
    (hDr : exitCarry D.reverse 1=1)
    (hUpper : D.headD 0≤10) (hVhead : V.headD 0=7)
    (hmap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned D 0 1) 1 0
      (3+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned D 0 1).reverse 0) 2=
      V++[4]) :
    False := by
  let K := N152CarrySeparation.NeutralRunInverse.aligned D 0 1
  obtain ⟨b,F,g,N,r,hDshape,_,hF,hrDef,hr,hcell,hKshape,hg,hN,_⟩ :=
    aligned_first_cell D K 0 hD hK rfl hDne
  have hrev : (b+r)/10=1 := by
    simpa only [hDshape,List.reverse_cons,exit_append,exitCarry,←hrDef] using hDr
  have hb10 : b≤10 := by simpa only [hDshape,List.headD_cons] using hUpper
  have hb9 : 9≤b := by omega
  let u := exitCarry N.reverse 0
  have hu : u≤1 := exit_bound N.reverse 0 (by decide)
    (fun x hx => hN x (List.mem_reverse.mp hx))
  have hKrev : exitCarry K.reverse 0=(g+u)/10 := by
    rw [hKshape,List.reverse_cons,exit_append]
    rfl
  have hOut : (V++[4]).headD 0=7 := by
    cases V with
    | nil =>
      have hbad : (0 : Nat)=7 := hVhead
      omega
    | cons v L =>
      simpa only [List.cons_append,List.headD_cons] using hVhead
  have hh := congrArg (fun X : List Nat => X.headD 0) hmap
  change (paddedScan K 1 0 (3+exitCarry K.reverse 0) 2).headD 0=
    (V++[4]).headD 0 at hh
  rw [hOut,hKrev,hKshape,padded_scan_cons] at hh
  simp only [List.headD_cons] at hh
  by_cases hbEq : b=9
  · have hr1 : r=1 := by omega
    have hg9 : g=9 := by
      simpa only [hbEq,hr1,Nat.reduceAdd,Nat.reduceMod] using hcell
    have hMod : (g+1)%10=0 := by
      simp only [hg9,Nat.reduceAdd,Nat.reduceMod]
    have hq : (g+u)/10≤1 := by omega
    omega
  · have hbEq10 : b=10 := by omega
    have hMod : (10+r)%10=r := by omega
    have hgr : g=r := by
      simpa only [hbEq10,Nat.add_zero,Nat.reduceMod,hMod,Nat.zero_add] using hcell
    have hq0 : (g+u)/10=0 := by omega
    have hgm : (g+1)%10=g+1 := Nat.mod_eq_of_lt (by omega)
    omega

theorem high_seven_fourteen_twelve_impossible
    (A E V : List Nat) (d : Nat) (hA : bounded A) (hE : bounded E)
    (hH : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (14::12::A) 1 1))
    (hJ : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (3::6::E) 0 1))
    (hEr : exitCarry E.reverse 1=0)
    (hState : Terminal16State (14::12::A) 7)
    (hd : d=5 ∨ d=7) (hVnext : d=7 → V.headD 0=7)
    (h22 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (14::12::A) 1 1) 0 1
      (2+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (14::12::A) 1 1).reverse 1) 4=
      3::6::E)
    (h24 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (3::6::E) 0 1) 0 0
      (6+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (3::6::E) 0 1).reverse 0) 2=
      (12::9::d::V)++[4]) :
    False := by
  obtain ⟨hAr,hG,hEcut⟩ := phase22_fourteen_twelve_six_complete_cut A E hA hH h22
  obtain ⟨hJE,hVcut⟩ := phase24_three_six_complete_cut E V d hE hJ hEr h24
  have hdUpper : d≤7 := by rcases hd with hd|hd <;> omega
  have hEupper := phase24_low_reverse_source_head_upper E V d hE hJE hEr
    hdUpper hVcut
  have hState12 : Terminal16State (12::A) 7 := by
    simpa only [Nat.reduceSub] using
      terminal16_normal_step (12::A) 7 14 hState (by decide) (by decide)
  have hStateA : Terminal16State A 5 := by
    simpa only [Nat.reduceSub] using
      terminal16_normal_step A 7 12 hState12 (by decide) (by decide)
  obtain ⟨D,hEshape,hD,hDne,hDupper⟩ :=
    terminal5_low_reverse_scan_forces_six A E hA hE hG hAr hStateA hEupper hEcut
  obtain ⟨hd7,hDr,hK,hDcut⟩ := phase24_six_forces_seven_complete_cut D V d hD
    (by simpa only [hEshape] using hJE) hd (by simpa only [hEshape] using hVcut)
  exact phase24_reverse_one_head_ten_not_seven D V hD hDne hK hDr hDupper
    (hVnext hd7) hDcut

theorem high_seven_phase25_seven_next
    (Q : Nat → List Nat) (R0 V : List Nat) (d : Nat)
    (hParent : HighSevenWholeParent Q R0)
    (h25 : Q 25=[7,12,12,9,d]++V) (hd : d=7) :
    V.headD 0=7 := by
  have h25seven : Q 25=[7,12,12,9,7]++V := by
    simpa only [hd] using h25
  have hPhysical := hParent.2.1
  have head_take (W : List Nat) : (W.take 8).headD 0=W.headD 0 := by
    cases W <;> rfl
  have h25head : (Q 25).headD 0=7 := by rw [h25seven]; rfl
  have finish (e f g k : Nat)
      (hY : (Q 25).take 8=[7,12,12,9,e,f,g,k]) (he : e=5 ∨ f=7) :
      V.headD 0=7 := by
    have hRebuild := (List.take_append_drop 8 (Q 25)).symm
    rw [hY] at hRebuild
    have hWord : Q 25=7::12::12::9::e::f::g::k::(Q 25).drop 8 := by
      simpa only [List.cons_append,List.nil_append] using hRebuild
    have hc0 :
        7::12::12::9::7::V=7::12::12::9::e::f::g::k::(Q 25).drop 8 := by
      simpa only [List.cons_append,List.nil_append] using h25seven.symm.trans hWord
    have hc := (List.cons.inj
      (List.cons.inj (List.cons.inj (List.cons.inj hc0).2).2).2).2
    have heq := (List.cons.inj hc).1
    have hV := (List.cons.inj hc).2
    rcases he with he|hf
    · omega
    · simpa only [hV,List.headD_cons] using hf
  rcases hPhysical.2.2 with ⟨_,hLow⟩|⟨_,hHigh⟩
  · simp only [highThreePhase22LowPairs,List.mem_cons,List.not_mem_nil,
      or_false,Prod.mk.injEq] at hLow
    rcases hLow with ⟨_,hY⟩|⟨_,hY⟩
    all_goals
      have hh := congrArg (fun W : List Nat => W.headD 0) hY
      have h5 : (Q 25).headD 0=5 := by
        simpa only [head_take,List.headD_cons] using hh
      omega
  · simp only [highThreePhase24HighPairs,List.mem_cons,List.not_mem_nil,
      or_false,Prod.mk.injEq] at hHigh
    rcases hHigh with ⟨_,hY⟩|⟨_,hY⟩|⟨_,hY⟩|⟨_,hY⟩|⟨_,hY⟩|
      ⟨_,hY⟩|⟨_,hY⟩|⟨_,hY⟩|⟨_,hY⟩|⟨_,hY⟩
    · exact finish 5 2 1 3 hY (Or.inl rfl)
    · exact finish 5 2 1 8 hY (Or.inl rfl)
    · exact finish 5 2 5 13 hY (Or.inl rfl)
    · exact finish 5 6 11 7 hY (Or.inl rfl)
    · exact finish 7 7 3 1 hY (Or.inr rfl)
    · exact finish 7 7 3 6 hY (Or.inr rfl)
    · exact finish 7 7 7 11 hY (Or.inr rfl)
    · exact finish 7 7 3 1 hY (Or.inr rfl)
    · exact finish 7 7 3 5 hY (Or.inr rfl)
    · exact finish 7 7 7 11 hY (Or.inr rfl)

abbrev HighSevenTwoRowsWholeResult (Q : Nat → List Nat) (R0 : List Nat) : Prop :=
  HighSevenResidualWholeResult Q R0 ∧
    ∃ E, bounded E ∧
      ((Q 23=7::3::3::6::E ∧ exitCarry E.reverse 1=0) ∨
       (Q 23=7::3::7::11::E ∧ exitCarry E.reverse 1=1))

theorem returning_high_three_head_seven_no_710101412
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R0 : List Nat) (h29 : Q 29=highThreeTargetPrefix++R0)
    (h7 : (Q 23).headD 0=7) :
    HighSevenTwoRowsWholeResult Q R0 ∧ (Q 21).take 5≠[7,10,10,14,12] := by
  have hParent : HighSevenTwoRowsWholeResult Q R0 :=
    returning_high_three_head_seven_symbolic_two_rows Q h R0 h29 h7
  refine ⟨hParent,?_⟩
  intro hTake
  let A := (Q 21).drop 5
  have hAword : Q 21=7::10::10::14::12::A := by
    have hb := (List.take_append_drop 5 (Q 21)).symm
    rw [hTake] at hb
    simpa only [List.cons_append,List.nil_append,A] using hb
  have hWhole : HighSevenWholeParent Q R0 := hParent.1.1.1
  have hData := hParent.1
  rcases hData with
    ⟨_,d,V,T,R,hd,h25,hTword,hRword,hT,hR,_,_,_,_,hH,hJ,
      hState,_,h22,h24,b,C,a,D,hTrow,hRrow,_,_,hRows⟩
  have hTT : 7::10::10::T=7::10::10::14::12::A := hTword.symm.trans hAword
  have hTshape : T=14::12::A :=
    (List.cons.inj (List.cons.inj (List.cons.inj hTT).2).2).2
  have hb14 : b=14 := (List.cons.inj (hTshape.symm.trans hTrow)).1.symm
  have ha3 : a=3 := by
    rcases hRows with ⟨hb,_,_,_⟩|⟨_,_,ha,_⟩|⟨hb,_,_,_⟩|⟨hb,_,_,_⟩
    · omega
    · exact ha
    · omega
    · omega
  have hRhead : R.headD 0=3 := by
    simp only [hRrow,List.headD_cons,ha3]
  have hA : bounded A := by
    intro x hx
    apply hT x
    rw [hTshape]
    exact List.mem_cons_of_mem 14 (List.mem_cons_of_mem 12 hx)
  obtain ⟨E,hE,hProws⟩ := hParent.2
  rcases hProws with ⟨hP36,hEr⟩|⟨hP711,_⟩
  · have hh : 7::3::R=7::3::3::6::E := hRword.symm.trans hP36
    have hRshape : R=3::6::E := (List.cons.inj (List.cons.inj hh).2).2
    exact high_seven_fourteen_twelve_impossible A E V d hA hE
      (by simpa only [hTshape] using hH)
      (by simpa only [hRshape] using hJ) hEr
      (by simpa only [hTshape] using hState) hd
      (fun hd7 => high_seven_phase25_seven_next Q R0 V d hWhole h25 hd7)
      (by simpa only [hTshape,hRshape] using h22)
      (by simpa only [hRshape] using h24)
  · have hh : 7::3::R=7::3::7::11::E := hRword.symm.trans hP711
    have hRshape : R=7::11::E := (List.cons.inj (List.cons.inj hh).2).2
    have hRhead7 : R.headD 0=7 := by simp only [hRshape,List.headD_cons]
    omega

#print axioms phase24_low_reverse_head_upper
#print axioms phase24_three_six_complete_cut
#print axioms phase24_low_reverse_source_head_upper
#print axioms phase22_fourteen_twelve_six_complete_cut
#print axioms terminal5_low_reverse_scan_forces_six
#print axioms phase24_six_forces_seven_complete_cut
#print axioms phase24_reverse_one_head_ten_not_seven
#print axioms high_seven_fourteen_twelve_impossible
#print axioms high_seven_phase25_seven_next
#print axioms returning_high_three_head_seven_no_710101412
end PhaseTwentyTwentyFourHighSevenFourteenTwelveExclusion
end UniformCapLeftTailDynamics
