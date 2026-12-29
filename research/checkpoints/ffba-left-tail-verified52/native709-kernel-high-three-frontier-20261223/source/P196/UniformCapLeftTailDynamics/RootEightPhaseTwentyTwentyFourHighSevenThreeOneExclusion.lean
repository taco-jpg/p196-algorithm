import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourHighSevenResidual

/-! Symbolic exclusion of the actual residual row 3,1.
The same terminal16 state and both complete residual scans are retained.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseTwentyTwentyFourHighSevenActual
open PhaseTwentyTwentyFourHighSevenResidual
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentyTwentyFourHighSevenThreeOneExclusion

private theorem bounded_reverse_one_head_lower
    (D : List Nat) (hD : bounded D) (hne : D≠[])
    (hr : exitCarry D.reverse 1=1) : 9≤D.headD 0 := by
  cases D with
  | nil => exact False.elim (hne rfl)
  | cons d E =>
    have hE : bounded E := fun x hx => hD x (List.mem_cons_of_mem d hx)
    have hq : exitCarry E.reverse 1≤1 := exit_bound E.reverse 1 (by decide)
      (fun x hx => hE x (List.mem_reverse.mp hx))
    have hh : (d+exitCarry E.reverse 1)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hr
    simp only [List.headD_cons]
    omega

theorem phase24_three_one_complete_cut
    (D V : List Nat) (d : Nat) (hD : bounded D)
    (hJ : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (3::1::D) 0 1))
    (hmap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (3::1::D) 0 1) 0 0
      (6+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (3::1::D) 0 1).reverse 0) 2=
      (12::9::d::V)++[4]) :
    exitCarry D.reverse 1=1 ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned D 0 1) ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned D 0 1) 0 0
        (3+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned D 0 1).reverse 0) 2=
        (d::V)++[4] := by
  let r := exitCarry D.reverse 1
  have hr : r≤1 := exit_bound D.reverse 1 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  let N := N152CarrySeparation.NeutralRunInverse.aligned D 0 1
  have hOne : exitCarry (1::D).reverse 1=0 := by
    rw [List.reverse_cons,exit_append]
    change (1+r)/10=0
    omega
  have hMod1 : (1+r)%10=1+r := by omega
  have hAdd : 1+(1+r)=2+r := by omega
  have hImage :
      N152CarrySeparation.NeutralRunInverse.aligned (3::1::D) 0 1=
        6::(2+r)::N := by
    simp only [aligned_cons,hOne,hMod1,hAdd,N,r,Nat.reduceAdd,
      Nat.reduceMod,Nat.reduceDiv,Nat.add_zero]
  have hN : bounded N := by
    intro x hx
    apply hJ x
    rw [hImage]
    exact List.mem_cons_of_mem 6 (List.mem_cons_of_mem (2+r) hx)
  let u := exitCarry N.reverse 0
  have hu : u≤1 := exit_bound N.reverse 0 (by decide)
    (fun x hx => hN x (List.mem_reverse.mp hx))
  have hSmall : exitCarry ((2+r)::N).reverse 0=0 := by
    rw [List.reverse_cons,exit_append]
    change (2+r+u)/10=0
    omega
  have hWhole : exitCarry (6::(2+r)::N).reverse 0=0 := by
    rw [List.reverse_cons,exit_append]
    change (6+exitCarry ((2+r)::N).reverse 0)/10=0
    rw [hSmall]
  have hMod : (2+r)%10=2+r := by omega
  have hDiv : (2+r)/10=0 := by omega
  have hPad : (2+r+u)%10=2+r+u := by omega
  have hScan :
      paddedScan (6::(2+r)::N) 0 0
        (6+exitCarry (6::(2+r)::N).reverse 0) 2=
      12::((2+r)+6)::paddedScan N 0 0 (2+r+u) 2 := by
    simp only [padded_scan_cons,hWhole,hSmall,Nat.reduceAdd,Nat.reduceMod,
      Nat.reduceDiv,Nat.add_zero,hMod,hDiv,hPad,u]
  have hm := hmap
  rw [hImage,hScan] at hm
  simp only [List.cons_append] at hm
  have hc := (List.cons.inj hm).2
  have hh := (List.cons.inj hc).1
  have ht := (List.cons.inj hc).2
  have hr1 : r=1 := by omega
  exact ⟨hr1,hN,by simpa only [hr1,Nat.reduceAdd,N,u] using ht⟩

theorem low_reverse_shift_one_not_one
    (C D : List Nat) (hC : bounded C)
    (hH : bounded (N152CarrySeparation.NeutralRunInverse.aligned C 1 1))
    (hCr : exitCarry C.reverse 1=0)
    (hmap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned C 1 1) 0 1
      (1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned C 1 1).reverse 1) 4=1::D) :
    False := by
  let H := N152CarrySeparation.NeutralRunInverse.aligned C 1 1
  have hLower := (scan4_head_bounds H 0 1 (1+exitCarry H.reverse 1) (by decide)).1
  have hm : paddedScan H 0 1 (1+exitCarry H.reverse 1) 4=1::D := hmap
  rw [hm,List.headD_cons] at hLower
  have hHr : exitCarry H.reverse 1=0 := by omega
  have hCne : C≠[] := by
    intro hz
    have hbad : (1 : Nat)=0 := by
      simpa only [hz,List.reverse_nil,exitCarry] using hCr
    omega
  obtain ⟨c,E,g,N,r,hCshape,hc,hE,hrDef,hr,hcell,hHshape,hg,hN,_⟩ :=
    aligned_first_cell C H 1 hC hH rfl hCne
  have hCrev : (c+r)/10=0 := by
    simpa only [hCshape,List.reverse_cons,exit_append,exitCarry,←hrDef] using hCr
  have hHrev : (g+exitCarry N.reverse 1)/10=0 := by
    simpa only [hHshape,List.reverse_cons,exit_append,exitCarry] using hHr
  have hg10 : g<10 := by omega
  have hgm : g%10=g := Nat.mod_eq_of_lt hg10
  have hHead := congrArg (fun X : List Nat => X.headD 0) hm
  rw [hHr,hHshape,padded_scan_cons] at hHead
  simp only [List.headD_cons,Nat.add_zero,hgm] at hHead
  have hg0 : g=0 := by omega
  have hcr10 : c+r<10 := by omega
  have hcrm : (c+r)%10=c+r := Nat.mod_eq_of_lt hcr10
  by_cases hc9 : c=9
  · have hr0 : r=0 := by omega
    have hg9 : g=9 := by
      simpa only [hc9,hr0,Nat.reduceAdd,Nat.reduceMod] using hcell
    omega
  · have hc1 : c+1<10 := by omega
    have hcm : (c+1)%10=c+1 := Nat.mod_eq_of_lt hc1
    rw [hcm,hcrm] at hcell
    omega

private theorem high_source_one_scalar
    (c r g u : Nat) (hc : c≤18) (hr : r≤1) (hg : g≤18) (hu : u≤1)
    (hrev : (c+r)/10=1)
    (hcell : g=(c+1)%10+(c+r)%10)
    (hhead : (g+1)%10+(g+u)/10=1) :
    (c=9 ∧ r=1 ∧ g=0) ∨ (c=14 ∧ r=0 ∧ g=9 ∧ u=1) := by
  have hq : (g+u)/10≤1 := by omega
  have hRows : g=0 ∨ (g=9 ∧ u=1) := by
    by_cases hq0 : (g+u)/10=0
    · have hsmall : g<10 := by omega
      by_cases hg9 : g=9
      · have hz : (g+1)%10=0 := by
          simp only [hg9,Nat.reduceAdd,Nat.reduceMod]
        omega
      · have hgm : (g+1)%10=g+1 := Nat.mod_eq_of_lt (by omega)
        exact Or.inl (by omega)
    · have hq1 : (g+u)/10=1 := by omega
      have hgl : 9≤g := by omega
      have hgm : (g+1)%10=g+1-10 := by omega
      exact Or.inr ⟨by omega,by omega⟩
  have hc9 : 9≤c := by omega
  rcases hRows with hg0|⟨hg9,hu1⟩
  · by_cases heq : c=9
    · exact Or.inl ⟨heq,by omega,hg0⟩
    · have hcl : 10≤c := by omega
      have hcm : (c+1)%10=c+1-10 := by omega
      have hcrm : (c+r)%10=c+r-10 := by omega
      rw [hcm,hcrm] at hcell
      omega
  · by_cases heq : c=9
    · have hr1 : r=1 := by omega
      have hg0 : g=0 := by
        simpa only [heq,hr1,Nat.reduceAdd,Nat.reduceMod] using hcell
      omega
    · have hcl : 10≤c := by omega
      have hcm : (c+1)%10=c+1-10 := by omega
      have hcrm : (c+r)%10=c+r-10 := by omega
      rw [hcm,hcrm] at hcell
      exact Or.inr ⟨by omega,by omega,hg9,hu1⟩

theorem high_reverse_one_source_rows
    (C D : List Nat) (hC : bounded C)
    (hH : bounded (N152CarrySeparation.NeutralRunInverse.aligned C 1 1))
    (hCr : exitCarry C.reverse 1=1)
    (hmap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned C 1 1) 1 1
      (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned C 1 1).reverse 1) 4=
      1::D) :
    ∃ E, bounded E ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned E 1 1) ∧
      ((C=9::E ∧ exitCarry E.reverse 1=1 ∧
        paddedScan (N152CarrySeparation.NeutralRunInverse.aligned E 1 1) 0 1
          (exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned E 1 1).reverse 1) 4=D) ∨
       (C=14::E ∧ exitCarry E.reverse 1=0 ∧
        exitCarry (N152CarrySeparation.NeutralRunInverse.aligned E 1 1).reverse 1=1 ∧
        paddedScan (N152CarrySeparation.NeutralRunInverse.aligned E 1 1) 1 1 0 4=D)) := by
  let H := N152CarrySeparation.NeutralRunInverse.aligned C 1 1
  have hm : paddedScan H 1 1 (exitCarry H.reverse 1) 4=1::D := hmap
  have hCne : C≠[] := by
    intro hz
    have hh := congrArg (fun X : List Nat => X.headD 0) hmap
    have hbad : (6 : Nat)=1 := by
      simpa only [hz,N152CarrySeparation.NeutralRunInverse.aligned,paddedScan,
        digits,exitCarry,List.reverse_nil,List.nil_append,List.zipWith_nil_left,
        List.zipWith_cons_cons,List.headD_cons,Nat.reduceAdd] using hh
    omega
  obtain ⟨c,E,g,N,r,hCshape,hc,hE,hrDef,hr,hcell,hHshape,hg,hN,hNshape⟩ :=
    aligned_first_cell C H 1 hC hH rfl hCne
  have hrev : (c+r)/10=1 := by
    simpa only [hCshape,List.reverse_cons,exit_append,exitCarry,←hrDef] using hCr
  let u := exitCarry N.reverse 1
  have hu : u≤1 := exit_bound N.reverse 1 (by decide)
    (fun x hx => hN x (List.mem_reverse.mp hx))
  have hHrev : exitCarry H.reverse 1=(g+u)/10 := by
    rw [hHshape,List.reverse_cons,exit_append]
    rfl
  have hh := congrArg (fun X : List Nat => X.headD 0) hm
  rw [hHrev,hHshape,padded_scan_cons] at hh
  simp only [List.headD_cons] at hh
  have hRows := high_source_one_scalar c r g u hc hr hg hu hrev hcell hh
  rcases hRows with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,hu1⟩
  · have hNword : N=N152CarrySeparation.NeutralRunInverse.aligned E 1 1 := by
      simpa only [Nat.reduceAdd,Nat.reduceDiv] using hNshape
    have hUdiv : exitCarry N.reverse 1/10=0 := by change u/10=0; omega
    have hUmod : exitCarry N.reverse 1%10=exitCarry N.reverse 1 := by
      change u%10=u
      omega
    have hTail : paddedScan N 0 1 (exitCarry N.reverse 1) 4=D := by
      have ht := hm
      rw [hHrev,hHshape] at ht
      simp only [padded_scan_cons,Nat.zero_add,Nat.add_zero,Nat.reduceAdd,
        Nat.reduceMod,Nat.reduceDiv,u,hUdiv,hUmod] at ht
      exact (List.cons.inj ht).2
    exact ⟨E,hE,by simpa only [hNword] using hN,
      Or.inl ⟨hCshape,hrDef.symm,by simpa only [hNword] using hTail⟩⟩
  · have hNword : N=N152CarrySeparation.NeutralRunInverse.aligned E 1 1 := by
      simpa only [Nat.reduceAdd,Nat.reduceDiv] using hNshape
    have hNu1 : exitCarry N.reverse 1=1 := hu1
    have hTail : paddedScan N 1 1 0 4=D := by
      have ht := hm
      rw [hHrev,hHshape] at ht
      simp only [padded_scan_cons,u,hNu1,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at ht
      exact (List.cons.inj ht).2
    exact ⟨E,hE,by simpa only [hNword] using hN,
      Or.inr ⟨hCshape,hrDef.symm,by simpa only [hNword] using hNu1,
        by simpa only [hNword] using hTail⟩⟩

theorem terminal2_high_reverse_scan_impossible
    (E D : List Nat) (hE : bounded E) (hD : bounded D)
    (hG : bounded (N152CarrySeparation.NeutralRunInverse.aligned E 1 1))
    (hState : Terminal16State E 2)
    (hEr : exitCarry E.reverse 1=1) (hDr : exitCarry D.reverse 1=1)
    (hmap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned E 1 1) 0 1
      (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned E 1 1).reverse 1) 4=D) :
    False := by
  have hDne : D≠[] := by
    intro hz
    have hl := congrArg List.length hmap
    simp only [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length,hz,List.length_nil] at hl
    omega
  have hDlo := bounded_reverse_one_head_lower D hD hDne hDr
  by_cases hEnil : E=[]
  · have hh := congrArg (fun X : List Nat => X.headD 0) hmap
    have hD5 : D.headD 0=5 := by
      symm
      simpa only [hEnil,N152CarrySeparation.NeutralRunInverse.aligned,paddedScan,
        digits,exitCarry,List.reverse_nil,List.nil_append,List.zipWith_nil_left,
        List.zipWith_cons_cons,List.headD_cons,Nat.reduceAdd] using hh
    omega
  · let G := N152CarrySeparation.NeutralRunInverse.aligned E 1 1
    obtain ⟨e,F,g,N,r,hEshape,he,hF,hrDef,hr,hcell,hGshape,hg,hN,_⟩ :=
      aligned_first_cell E G 1 hE hG rfl hEnil
    have hUpper := (terminal16_head_bounds E 2 hState).2
    have he12 : e≤12 := by
      simpa only [hEshape,List.cons_append,List.headD_cons,Nat.reduceAdd] using hUpper
    have hrev : (e+r)/10=1 := by
      simpa only [hEshape,List.reverse_cons,exit_append,exitCarry,←hrDef] using hEr
    have he9 : 9≤e := by omega
    have hg6 : g≤6 := by
      by_cases heq : e=9
      · have hr1 : r=1 := by omega
        have hg0 : g=0 := by
          simpa only [heq,hr1,Nat.reduceAdd,Nat.reduceMod] using hcell
        omega
      · have hel : 10≤e := by omega
        have hem : (e+1)%10=e+1-10 := by omega
        have herm : (e+r)%10=e+r-10 := by omega
        rw [hem,herm] at hcell
        omega
    have hNu : exitCarry N.reverse 1≤1 := exit_bound N.reverse 1 (by decide)
      (fun x hx => hN x (List.mem_reverse.mp hx))
    have hGr : exitCarry G.reverse 1=0 := by
      rw [hGshape,List.reverse_cons,exit_append]
      change (g+exitCarry N.reverse 1)/10=0
      omega
    have hgm : g%10=g := Nat.mod_eq_of_lt (by omega)
    have hh := congrArg (fun X : List Nat => X.headD 0) hmap
    change (paddedScan G 0 1 (exitCarry G.reverse 1) 4).headD 0=D.headD 0 at hh
    rw [hGr,hGshape,padded_scan_cons] at hh
    simp only [List.headD_cons,Nat.add_zero,hgm] at hh
    omega

theorem phase24_head_nine_not_five_or_seven
    (D V : List Nat) (d : Nat) (hD : bounded D)
    (hDr : exitCarry D.reverse 1=1) (hDhead : D.headD 0=9)
    (hd : d=5 ∨ d=7)
    (hmap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned D 0 1) 0 0
      (3+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned D 0 1).reverse 0) 2=
      (d::V)++[4]) :
    False := by
  obtain ⟨F,hDshape⟩ : ∃ F, D=9::F := by
    cases D with
    | nil =>
      have hbad : (0 : Nat)=9 := by simpa only [List.headD_nil] using hDhead
      omega
    | cons a F =>
      have ha : a=9 := by simpa only [List.headD_cons] using hDhead
      exact ⟨F,by rw [ha]⟩
  have hF : bounded F := by
    intro x hx
    apply hD x
    rw [hDshape]
    exact List.mem_cons_of_mem 9 hx
  have hFrb : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
    (fun x hx => hF x (List.mem_reverse.mp hx))
  have hrev : (9+exitCarry F.reverse 1)/10=1 := by
    simpa only [hDshape,List.reverse_cons,exit_append,exitCarry] using hDr
  have hFr : exitCarry F.reverse 1=1 := by omega
  let N := N152CarrySeparation.NeutralRunInverse.aligned F 0 1
  have hImage : N152CarrySeparation.NeutralRunInverse.aligned D 0 1=9::N := by
    simp only [hDshape,aligned_cons,hFr,N,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hh := congrArg (fun X : List Nat => X.headD 0) hmap
  rw [hImage,padded_scan_cons] at hh
  simp only [List.headD_cons,List.cons_append,Nat.reduceAdd,Nat.reduceMod] at hh
  omega

theorem high_seven_three_one_impossible
    (T D V : List Nat) (d : Nat) (hT : bounded T) (hD : bounded D)
    (hH : bounded (N152CarrySeparation.NeutralRunInverse.aligned T 1 1))
    (hJ : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (3::1::D) 0 1))
    (hTr : exitCarry T.reverse 1=1) (hState : Terminal16State T 7)
    (hd : d=5 ∨ d=7)
    (h22 : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) 0 1
      (2+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1) 4=
      3::1::D)
    (h24 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (3::1::D) 0 1) 0 0
      (6+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (3::1::D) 0 1).reverse 0) 2=
      (12::9::d::V)++[4]) :
    False := by
  obtain ⟨hDr,hJD,h24tail⟩ := phase24_three_one_complete_cut D V d hD hJ h24
  have hR : bounded (3::1::D) := by
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl|rfl|hx
    · decide
    · decide
    · exact hD x hx
  have hRr : exitCarry (3::1::D).reverse 1=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hDr,Nat.reduceAdd,Nat.reduceDiv]
  obtain ⟨_,b,C,a,L,hTshape,hRshape,hC,_,hRows⟩ :=
    high_seven_residual_head_rows T (3::1::D) V d hT hR hH hJ hTr hRr h22 h24
  have ha3 : a=3 := (List.cons.inj hRshape).1.symm
  have hChoice :
      (b=10 ∧ exitCarry C.reverse 1=0) ∨
        (b=14 ∧ exitCarry C.reverse 1=1) := by
    rcases hRows with ⟨hb,hr,_,_⟩|⟨hb,hr,_,_⟩|⟨_,_,ha,_⟩|⟨_,_,ha,_⟩
    · exact Or.inl ⟨hb,hr⟩
    · exact Or.inr ⟨hb,hr⟩
    · omega
    · omega
  let G := N152CarrySeparation.NeutralRunInverse.aligned C 1 1
  rcases hChoice with ⟨hb,hCr⟩|⟨hb,hCr⟩
  · have hImage : N152CarrySeparation.NeutralRunInverse.aligned T 1 1=1::G := by
      simp only [hTshape,hb,aligned_cons,hCr,G,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
    have hG : bounded G := by
      intro x hx
      apply hH x
      rw [hImage]
      exact List.mem_cons_of_mem 1 hx
    let u := exitCarry G.reverse 1
    have hu : u≤1 := exit_bound G.reverse 1 (by decide)
      (fun x hx => hG x (List.mem_reverse.mp hx))
    have hHr : exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1=0 := by
      rw [hImage,List.reverse_cons,exit_append]
      change (1+u)/10=0
      omega
    have hMod : (1+exitCarry G.reverse 1)%10=1+exitCarry G.reverse 1 := by
      change (1+u)%10=1+u
      omega
    have hcut : paddedScan G 0 1 (1+exitCarry G.reverse 1) 4=1::D := by
      have ht := h22
      rw [hHr,hImage,padded_scan_cons] at ht
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,Nat.add_zero,hMod] at ht
      exact (List.cons.inj ht).2
    exact low_reverse_shift_one_not_one C D hC hG hCr hcut
  · have hImage : N152CarrySeparation.NeutralRunInverse.aligned T 1 1=10::G := by
      simp only [hTshape,hb,aligned_cons,hCr,G,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
    have hG : bounded G := by
      intro x hx
      apply hH x
      rw [hImage]
      exact List.mem_cons_of_mem 10 hx
    let u := exitCarry G.reverse 1
    have hu : u≤1 := exit_bound G.reverse 1 (by decide)
      (fun x hx => hG x (List.mem_reverse.mp hx))
    have hHr : exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1=1 := by
      rw [hImage,List.reverse_cons,exit_append]
      change (10+u)/10=1
      omega
    have hMod : (10+exitCarry G.reverse 1)%10=exitCarry G.reverse 1 := by
      change (10+u)%10=u
      omega
    have hcut : paddedScan G 1 1 (exitCarry G.reverse 1) 4=1::D := by
      have ht := h22
      rw [hHr,hImage,padded_scan_cons] at ht
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,Nat.add_zero,hMod] at ht
      exact (List.cons.inj ht).2
    have hTstate : Terminal16State (14::C) 7 := by
      simpa only [hTshape,hb] using hState
    have hCstate : Terminal16State C 7 :=
      terminal16_normal_step C 7 14 hTstate (by decide) (by decide)
    obtain ⟨E,hE,hGE,hNext⟩ := high_reverse_one_source_rows C D hC hG hCr hcut
    rcases hNext with ⟨hC9,hEr,hDmap⟩|⟨_,_,_,hDmap⟩
    · have hCstate9 : Terminal16State (9::E) 7 := by
        simpa only [hC9] using hCstate
      have hEstate : Terminal16State E 2 :=
        terminal16_normal_step E 7 9 hCstate9 (by decide) (by decide)
      exact terminal2_high_reverse_scan_impossible E D hE hD hGE hEstate hEr hDr hDmap
    · have hDne : D≠[] := by
        intro hz
        have hl := congrArg List.length hDmap
        simp only [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length,hz,List.length_nil] at hl
        omega
      have hDlo := bounded_reverse_one_head_lower D hD hDne hDr
      have hDhi : D.headD 0≤9 := by
        have hupp := (scan4_head_bounds
          (N152CarrySeparation.NeutralRunInverse.aligned E 1 1) 1 1 0 (by decide)).2
        simpa only [hDmap,Nat.zero_add] using hupp
      have hD9 : D.headD 0=9 := by omega
      exact phase24_head_nine_not_five_or_seven D V d hD hDr hD9 hd h24tail

abbrev HighSevenResidualWholeResult (Q : Nat → List Nat) (R0 : List Nat) : Prop :=
    HighSevenResidualParent Q R0 ∧
      ∃ d V T R, (d=5 ∨ d=7) ∧ Q 25=[7,12,12,9,d]++V ∧
        Q 21=7::10::10::T ∧ Q 23=7::3::R ∧
        bounded T ∧ bounded R ∧
        exitCarry T.reverse 1=1 ∧ exitCarry T 1=1 ∧
        exitCarry R.reverse 1=0 ∧ exitCarry R 0=1 ∧
        bounded (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) ∧
        bounded (N152CarrySeparation.NeutralRunInverse.aligned R 0 1) ∧
        Terminal16State T 7 ∧ 2≤T.length ∧
        (paddedScan (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) 0 1
          (2+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1) 4=R) ∧
        (paddedScan (N152CarrySeparation.NeutralRunInverse.aligned R 0 1) 0 0
          (6+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned R 0 1).reverse 0) 2=
          (12::9::d::V)++[4]) ∧
        ∃ b C a D, T=b::C ∧ R=a::D ∧ bounded C ∧ bounded D ∧
          ((b=10 ∧ exitCarry C.reverse 1=0 ∧ a=3 ∧ exitCarry D.reverse 1=0) ∨
           (b=14 ∧ exitCarry C.reverse 1=1 ∧ a=3 ∧ exitCarry D.reverse 1=0) ∨
           (b=12 ∧ exitCarry C.reverse 1=0 ∧ a=7 ∧ exitCarry D.reverse 1=1) ∨
           (b=16 ∧ exitCarry C.reverse 1=1 ∧ a=7 ∧ exitCarry D.reverse 1=1))

theorem returning_high_three_head_seven_no_7331
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R0 : List Nat) (h29 : Q 29=highThreeTargetPrefix++R0)
    (h7 : (Q 23).headD 0=7) :
    HighSevenResidualWholeResult Q R0 ∧ (Q 23).take 4≠[7,3,3,1] := by
  have hParent : HighSevenResidualWholeResult Q R0 :=
    returning_high_three_head_seven_residual Q h R0 h29 h7
  refine ⟨hParent,?_⟩
  intro hTake
  let D := (Q 23).drop 4
  have hWord : Q 23=7::3::3::1::D := by
    have hb := (List.take_append_drop 4 (Q 23)).symm
    rw [hTake] at hb
    simpa only [List.cons_append,List.nil_append,D] using hb
  have hData := hParent
  rcases hData with
    ⟨_,d,V,T,R,hd,_,_,hPshape,hT,hR,hTr,_,_,_,hH,hJ,hState,_,h22,h24,_⟩
  have hh : 7::3::R=7::3::3::1::D := hPshape.symm.trans hWord
  have hRword : R=3::1::D := (List.cons.inj (List.cons.inj hh).2).2
  have hD : bounded D := by
    intro x hx
    apply hR x
    rw [hRword]
    exact List.mem_cons_of_mem 3 (List.mem_cons_of_mem 1 hx)
  have hJraw : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (3::1::D) 0 1) := by
    simpa only [hRword] using hJ
  have h22raw : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) 0 1
      (2+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1) 4=
      3::1::D := by
    simpa only [hRword] using h22
  have h24raw : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (3::1::D) 0 1) 0 0
      (6+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (3::1::D) 0 1).reverse 0) 2=
      (12::9::d::V)++[4] := by
    simpa only [hRword] using h24
  exact high_seven_three_one_impossible T D V d hT hD hH hJraw hTr hState hd
    h22raw h24raw

#print axioms bounded_reverse_one_head_lower
#print axioms phase24_three_one_complete_cut
#print axioms low_reverse_shift_one_not_one
#print axioms high_source_one_scalar
#print axioms high_reverse_one_source_rows
#print axioms terminal2_high_reverse_scan_impossible
#print axioms phase24_head_nine_not_five_or_seven
#print axioms high_seven_three_one_impossible
#print axioms returning_high_three_head_seven_no_7331
end PhaseTwentyTwentyFourHighSevenThreeOneExclusion
end UniformCapLeftTailDynamics
