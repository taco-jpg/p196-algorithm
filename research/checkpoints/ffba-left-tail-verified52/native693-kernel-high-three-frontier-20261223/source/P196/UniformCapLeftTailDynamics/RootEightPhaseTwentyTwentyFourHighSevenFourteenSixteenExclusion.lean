import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourHighSevenFourteenSixteenTenExclusion

/-! Coupling both complete residual maps excludes the phase21 prefix
7,10,10,14,16 whenever the SAME actual phase25 fifth cell is7.
The prior whole physical result and both established exclusions remain first.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseTwentyTwentyFourHighSevenActual
open PhaseTwentyTwentyFourHighSevenResidual
open PhaseTwentyTwentyFourHighSevenThreeOneExclusion
open PhaseTwentyTwentyFourHighSevenResidualTwoRows
open PhaseTwentyTwentyFourHighSevenFourteenTwelveExclusion
open PhaseTwentyTwentyFourHighSevenFourteenSixteenTenExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentyTwentyFourHighSevenFourteenSixteenExclusion

theorem phase22_fourteen_sixteen_complete_cut
    (C E : List Nat) (hC : bounded C)
    (hH : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (14::16::C) 1 1))
    (hmap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (14::16::C) 1 1) 0 1
      (2+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (14::16::C) 1 1).reverse 1) 4=
      3::6::E) :
    exitCarry C.reverse 1=1 ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned C 1 1) ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned C 1 1) 1 1
        (4+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned C 1 1).reverse 1) 4=E ∧
      4≤E.headD 0 := by
  let q := exitCarry C.reverse 1
  have hq : q≤1 := exit_bound C.reverse 1 (by decide)
    (fun x hx => hC x (List.mem_reverse.mp hx))
  let N := N152CarrySeparation.NeutralRunInverse.aligned C 1 1
  have hSixteen : exitCarry (16::C).reverse 1=1 := by
    rw [List.reverse_cons,exit_append]
    change (16+q)/10=1
    omega
  have hMod16 : (16+q)%10=6+q := by omega
  have hAdd : 7+(6+q)=13+q := by omega
  have hImage :
      N152CarrySeparation.NeutralRunInverse.aligned (14::16::C) 1 1=
        10::(13+q)::N := by
    simp only [aligned_cons,hSixteen,hMod16,hAdd,N,q,Nat.reduceAdd,
      Nat.reduceMod,Nat.reduceDiv]
  have hN : bounded N := by
    intro x hx
    apply hH x
    rw [hImage]
    exact List.mem_cons_of_mem 10 (List.mem_cons_of_mem (13+q) hx)
  let u := exitCarry N.reverse 1
  have hu : u≤1 := exit_bound N.reverse 1 (by decide)
    (fun x hx => hN x (List.mem_reverse.mp hx))
  have hTail : exitCarry ((13+q)::N).reverse 1=1 := by
    rw [List.reverse_cons,exit_append]
    change (13+q+u)/10=1
    omega
  have hWhole : exitCarry (10::(13+q)::N).reverse 1=1 := by
    rw [List.reverse_cons,exit_append]
    change (10+exitCarry ((13+q)::N).reverse 1)/10=1
    rw [hTail]
  have hMod : (13+q+1)%10=4+q := by omega
  have hDiv : (13+q+1)/10=1 := by omega
  have hPad : (13+q+u)%10=3+q+u := by omega
  have hHead : (4+q)+1=5+q := by omega
  have hScan :
      paddedScan (10::(13+q)::N) 0 1
        (2+exitCarry (10::(13+q)::N).reverse 1) 4=
      3::(5+q)::paddedScan N 1 1 (3+q+u) 4 := by
    simp only [padded_scan_cons,hWhole,hTail,hMod,hDiv,hPad,hHead,u,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,Nat.add_zero]
  have hm := hmap
  rw [hImage,hScan] at hm
  have hh := (List.cons.inj (List.cons.inj hm).2).1
  have ht := (List.cons.inj (List.cons.inj hm).2).2
  have hq1 : q=1 := by omega
  have hCut : paddedScan N 1 1 (4+u) 4=E := by
    simpa only [hq1,Nat.reduceAdd] using ht
  have hLower : 4≤E.headD 0 := by
    have hb := (scan4_head_bounds N 1 1 (4+u) (by decide)).1
    rw [hCut] at hb
    omega
  exact ⟨hq1,hN,hCut,hLower⟩

theorem phase24_low_reverse_large_seven_complete_cut
    (E V : List Nat) (hE : bounded E)
    (hJ : bounded (N152CarrySeparation.NeutralRunInverse.aligned E 0 1))
    (hEr : exitCarry E.reverse 1=0) (hLower : 4≤E.headD 0)
    (hmap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned E 0 1) 1 0
      (2+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned E 0 1).reverse 0) 2=
      (7::V)++[4]) :
    ∃ D, E=6::D ∧ bounded D ∧ exitCarry D.reverse 1=1 ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned D 0 1) ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned D 0 1) 1 0
        (3+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned D 0 1).reverse 0) 2=
        V++[4] := by
  have hUpper := phase24_low_reverse_source_head_upper E V 7 hE hJ hEr
    (by decide) hmap
  have hEne : E≠[] := by
    intro hz
    have hbad : (1 : Nat)=0 := by
      simpa only [hz,List.reverse_nil,exitCarry] using hEr
    omega
  let J := N152CarrySeparation.NeutralRunInverse.aligned E 0 1
  obtain ⟨e,D,g,M,r,hEshape,_,hD,hrDef,hr,hcell,hJshape,hg,hM,_⟩ :=
    aligned_first_cell E J 0 hE hJ rfl hEne
  have heLow : 4≤e := by simpa only [hEshape,List.headD_cons] using hLower
  have heUpper : e≤6 := by simpa only [hEshape,List.headD_cons] using hUpper
  have hem : e%10=e := Nat.mod_eq_of_lt (by omega)
  have herm : (e+r)%10=e+r := Nat.mod_eq_of_lt (by omega)
  have hc : g=e+(e+r) := by
    simpa only [Nat.add_zero,hem,herm] using hcell
  let u := exitCarry M.reverse 0
  have hu : u≤1 := exit_bound M.reverse 0 (by decide)
    (fun x hx => hM x (List.mem_reverse.mp hx))
  have hJrev : exitCarry J.reverse 0=(g+u)/10 := by
    simp only [hJshape,List.reverse_cons,exit_append,exitCarry,u]
  have hh := congrArg (fun X : List Nat => X.headD 0) hmap
  change (paddedScan J 1 0 (2+exitCarry J.reverse 0) 2).headD 0=
    ((7::V)++[4]).headD 0 at hh
  rw [hJrev,hJshape,padded_scan_cons] at hh
  simp only [List.cons_append,List.headD_cons] at hh
  have hg13 : g=13 := by
    by_cases hsmall : g<10
    · by_cases hg9 : g=9
      · have hm : (g+1)%10=0 := by simp only [hg9,Nat.reduceAdd,Nat.reduceMod]
        have hq : (g+u)/10≤1 := by omega
        omega
      · have hm : (g+1)%10=g+1 := Nat.mod_eq_of_lt (by omega)
        have hq : (g+u)/10=0 := by omega
        omega
    · have hq : (g+u)/10=1 := by omega
      have hm : (g+1)%10=g+1-10 := by omega
      omega
  have he6 : e=6 := by omega
  have hEword : E=6::D := by simpa only [he6] using hEshape
  obtain ⟨_,hDr,hK,hCut⟩ := phase24_six_forces_seven_complete_cut D V 7 hD
    (by simpa only [hEword] using hJ) (Or.inr rfl)
    (by simpa only [hEword] using hmap)
  exact ⟨D,hEword,hD,hDr,hK,hCut⟩

theorem reflected_six_to_seven_complete_maps_impossible
    (N D V : List Nat) (hN : bounded N) (hD : bounded D)
    (hK : bounded (N152CarrySeparation.NeutralRunInverse.aligned D 0 1))
    (hDr : exitCarry D.reverse 1=1) (hVhead : V.headD 0=7)
    (hFirst : paddedScan N 1 1 (4+exitCarry N.reverse 1) 4=6::D)
    (hSecond : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned D 0 1) 1 0
      (3+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned D 0 1).reverse 0) 2=
      V++[4]) :
    False := by
  cases N with
  | nil =>
    have hh := congrArg (fun X : List Nat => X.headD 0) hFirst
    have hbad : (10 : Nat)=6 := by
      simpa only [paddedScan,digits,exitCarry,List.reverse_nil,List.nil_append,
        List.zipWith_cons_cons,List.zipWith_nil_left,List.headD_cons,
        Nat.reduceAdd] using hh
    omega
  | cons n M =>
    have hn : n≤18 := hN n List.mem_cons_self
    have hM : bounded M := fun x hx => hN x (List.mem_cons_of_mem n hx)
    let r := exitCarry M.reverse 1
    have hr : r≤1 := exit_bound M.reverse 1 (by decide)
      (fun x hx => hM x (List.mem_reverse.mp hx))
    have hRev : exitCarry (n::M).reverse 1=(n+r)/10 := by
      simp only [List.reverse_cons,exit_append,exitCarry,r]
    have hm := hFirst
    rw [hRev,padded_scan_cons] at hm
    change ((n+1)%10+(4+(n+r)/10))::
      paddedScan M ((n+1)/10) 1 ((n+r)%10) 4=6::D at hm
    have hh := (List.cons.inj hm).1
    have ht := (List.cons.inj hm).2
    have hnRows : n=1 ∨ n=10 := by
      by_cases hsmall : n<10
      · by_cases hn9 : n=9
        · have hmod : (n+1)%10=0 := by
            simp only [hn9,Nat.reduceAdd,Nat.reduceMod]
          have hq : (n+r)/10≤1 := by omega
          omega
        · have hmod : (n+1)%10=n+1 := Nat.mod_eq_of_lt (by omega)
          have hq : (n+r)/10=0 := by omega
          exact Or.inl (by omega)
      · have hq : (n+r)/10=1 := by omega
        have hmod : (n+1)%10=n+1-10 := by omega
        exact Or.inr (by omega)
    have hDne : D≠[] := by
      intro hz
      have hl := congrArg List.length hFirst
      simp only [padded_scan_length,hz,List.length_cons,List.length_nil] at hl
      omega
    rcases hnRows with rfl|rfl
    · have hPad : (1+r)%10=1+r := by omega
      have hDmap : D=paddedScan M 0 1 (1+exitCarry M.reverse 1) 4 := by
        simpa only [Nat.reduceAdd,Nat.reduceDiv,hPad,r] using ht.symm
      have hDupper : D.headD 0≤11 := by
        have hb := (scan4_head_bounds M 0 1 (1+exitCarry M.reverse 1) (by decide)).2
        rw [←hDmap] at hb
        change D.headD 0≤1+r+9 at hb
        omega
      have hNotTen : ¬D.headD 0≤10 := fun hTen =>
        phase24_reverse_one_head_ten_not_seven D V hD hDne hK hDr hTen hVhead hSecond
      have hDhead : D.headD 0=11 := by omega
      cases D with
      | nil => exact hDne rfl
      | cons b F =>
        have hb11 : b=11 := by simpa only [List.headD_cons] using hDhead
        subst b
        have hF : bounded F := fun x hx => hD x (List.mem_cons_of_mem 11 hx)
        have hFr := phase24_eleven_forces_tail_reverse_one F V hF hK hVhead hSecond
        exact reflected_eleven_head_tail_impossible M F hM hF hFr hDmap.symm
    · have hPad : (10+r)%10=r := by omega
      have hDmap : D=paddedScan M 1 1 r 4 := by
        simpa only [Nat.reduceAdd,Nat.reduceDiv,hPad] using ht.symm
      have hDupper : D.headD 0≤10 := by
        have hb := (scan4_head_bounds M 1 1 r (by decide)).2
        rw [←hDmap] at hb
        omega
      exact phase24_reverse_one_head_ten_not_seven D V hD hDne hK hDr
        hDupper hVhead hSecond

theorem high_seven_fourteen_sixteen_seven_impossible
    (C E V : List Nat) (hC : bounded C) (hE : bounded E)
    (hH : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (14::16::C) 1 1))
    (hJ : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (3::6::E) 0 1))
    (hEr : exitCarry E.reverse 1=0) (hVhead : V.headD 0=7)
    (h22 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (14::16::C) 1 1) 0 1
      (2+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (14::16::C) 1 1).reverse 1) 4=
      3::6::E)
    (h24 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (3::6::E) 0 1) 0 0
      (6+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (3::6::E) 0 1).reverse 0) 2=
      (12::9::7::V)++[4]) :
    False := by
  obtain ⟨_,hN,hEcut,hLower⟩ := phase22_fourteen_sixteen_complete_cut C E hC hH h22
  obtain ⟨hJE,hVcut⟩ := phase24_three_six_complete_cut E V 7 hE hJ hEr h24
  obtain ⟨D,hEshape,hD,hDr,hK,hCut⟩ :=
    phase24_low_reverse_large_seven_complete_cut E V hE hJE hEr hLower hVcut
  exact reflected_six_to_seven_complete_maps_impossible
    (N152CarrySeparation.NeutralRunInverse.aligned C 1 1) D V hN hD hK hDr hVhead
    (by simpa only [hEshape] using hEcut) hCut

abbrev HighSevenFourteenSixteenTenWholeResult
    (Q : Nat → List Nat) (R0 : List Nat) : Prop :=
  HighSevenFourteenTwelveWholeResult Q R0 ∧
    (Q 21).take 6≠[7,10,10,14,16,10]

theorem returning_high_three_head_seven_no_710101416_when_fifth_seven
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R0 : List Nat) (h29 : Q 29=highThreeTargetPrefix++R0)
    (h7 : (Q 23).headD 0=7) :
    HighSevenFourteenSixteenTenWholeResult Q R0 ∧
      ((Q 25).take 5=[7,12,12,9,7] →
        (Q 21).take 5≠[7,10,10,14,16]) := by
  have hPrior : HighSevenFourteenSixteenTenWholeResult Q R0 :=
    returning_high_three_head_seven_no_71010141610 Q h R0 h29 h7
  refine ⟨hPrior,?_⟩
  intro h25take h21take
  have hParent := hPrior.1.1
  let W := (Q 21).drop 5
  have hWword : Q 21=7::10::10::14::16::W := by
    have hb := (List.take_append_drop 5 (Q 21)).symm
    rw [h21take] at hb
    simpa only [List.cons_append,List.nil_append,W] using hb
  have hWhole : HighSevenWholeParent Q R0 := hParent.1.1.1
  have hData := hParent.1
  rcases hData with
    ⟨_,d,V,T,R,hd,h25,hTword,hRword,hT,hR,_,_,_,_,hH,hJ,
      _,_,h22,h24,b,C,a,D,hTrow,hRrow,_,_,hRows⟩
  have hTaken := h25take
  rw [h25] at hTaken
  change [7,12,12,9,d]=[7,12,12,9,7] at hTaken
  have hd7 : d=7 :=
    (List.cons.inj (List.cons.inj (List.cons.inj
      (List.cons.inj (List.cons.inj hTaken).2).2).2).2).1
  have hTT : 7::10::10::T=7::10::10::14::16::W := hTword.symm.trans hWword
  have hTshape : T=14::16::W :=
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
  have hW : bounded W := by
    intro x hx
    apply hT x
    rw [hTshape]
    exact List.mem_cons_of_mem 14 (List.mem_cons_of_mem 16 hx)
  obtain ⟨E,hE,hProws⟩ := hParent.2
  rcases hProws with ⟨hP36,hEr⟩|⟨hP711,_⟩
  · have hh : 7::3::R=7::3::3::6::E := hRword.symm.trans hP36
    have hRshape : R=3::6::E := (List.cons.inj (List.cons.inj hh).2).2
    exact high_seven_fourteen_sixteen_seven_impossible W E V hW hE
      (by simpa only [hTshape] using hH)
      (by simpa only [hRshape] using hJ) hEr
      (high_seven_phase25_seven_next Q R0 V d hWhole h25 hd7)
      (by simpa only [hTshape,hRshape] using h22)
      (by simpa only [hRshape,hd7] using h24)
  · have hh : 7::3::R=7::3::7::11::E := hRword.symm.trans hP711
    have hRshape : R=7::11::E := (List.cons.inj (List.cons.inj hh).2).2
    have hRhead7 : R.headD 0=7 := by simp only [hRshape,List.headD_cons]
    omega

#print axioms phase22_fourteen_sixteen_complete_cut
#print axioms phase24_low_reverse_large_seven_complete_cut
#print axioms reflected_six_to_seven_complete_maps_impossible
#print axioms high_seven_fourteen_sixteen_seven_impossible
#print axioms returning_high_three_head_seven_no_710101416_when_fifth_seven
end PhaseTwentyTwentyFourHighSevenFourteenSixteenExclusion
end UniformCapLeftTailDynamics
