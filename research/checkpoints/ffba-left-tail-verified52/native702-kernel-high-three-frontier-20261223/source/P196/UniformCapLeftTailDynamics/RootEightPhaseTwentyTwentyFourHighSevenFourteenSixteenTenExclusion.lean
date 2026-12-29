import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourHighSevenFourteenTwelveExclusion
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwoReflectedOneZeroScanObstruction

/-! The same phase22/24 residual maps exclude the actual phase21 prefix
7,10,10,14,16,10. The terminal4 zero-pad obstruction is reused on the
same shorter source and output, with both boundedness premises explicit.
The previous whole physical result and its 14,12 exclusion are retained.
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
open PhaseTwentyTwoReflectedOneZeroScanObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentyTwentyFourHighSevenFourteenSixteenTenExclusion

theorem phase22_fourteen_sixteen_ten_complete_cut
    (C E : List Nat) (hC : bounded C) (hE : bounded E)
    (hH : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (14::16::10::C) 1 1))
    (hUpper : E.headD 0≤6)
    (hmap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (14::16::10::C) 1 1) 0 1
      (2+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (14::16::10::C) 1 1).reverse 1) 4=
      3::6::E) :
    exitCarry C.reverse 1=0 ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned C 1 1) ∧
      ∃ D, E=6::D ∧ bounded D ∧ D≠[] ∧ D.headD 0≤11 ∧
        D=paddedScan (N152CarrySeparation.NeutralRunInverse.aligned C 1 1) 0 1
          (1+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned C 1 1).reverse 1) 4 := by
  let q := exitCarry C.reverse 1
  have hq : q≤1 := exit_bound C.reverse 1 (by decide)
    (fun x hx => hC x (List.mem_reverse.mp hx))
  let N := N152CarrySeparation.NeutralRunInverse.aligned C 1 1
  have hTen : exitCarry (10::C).reverse 1=1 := by
    rw [List.reverse_cons,exit_append]
    change (10+q)/10=1
    omega
  have hSixteen : exitCarry (16::10::C).reverse 1=1 := by
    rw [List.reverse_cons,exit_append]
    change (16+exitCarry (10::C).reverse 1)/10=1
    rw [hTen]
  have hMod10 : (10+q)%10=q := by omega
  have hImage :
      N152CarrySeparation.NeutralRunInverse.aligned (14::16::10::C) 1 1=
        10::14::(1+q)::N := by
    simp only [aligned_cons,hSixteen,hTen,hMod10,N,q,Nat.reduceAdd,
      Nat.reduceMod,Nat.reduceDiv]
  have hN : bounded N := by
    intro x hx
    apply hH x
    rw [hImage]
    exact List.mem_cons_of_mem 10
      (List.mem_cons_of_mem 14 (List.mem_cons_of_mem (1+q) hx))
  let u := exitCarry N.reverse 1
  have hu : u≤1 := exit_bound N.reverse 1 (by decide)
    (fun x hx => hN x (List.mem_reverse.mp hx))
  have hSmall : exitCarry ((1+q)::N).reverse 1=0 := by
    rw [List.reverse_cons,exit_append]
    change (1+q+u)/10=0
    omega
  have hFourteen : exitCarry (14::(1+q)::N).reverse 1=1 := by
    rw [List.reverse_cons,exit_append]
    change (14+exitCarry ((1+q)::N).reverse 1)/10=1
    rw [hSmall]
  have hWhole : exitCarry (10::14::(1+q)::N).reverse 1=1 := by
    rw [List.reverse_cons,exit_append]
    change (10+exitCarry (14::(1+q)::N).reverse 1)/10=1
    rw [hFourteen]
  have hMod : (1+q+1)%10=2+q := by omega
  have hDiv : (1+q+1)/10=0 := by omega
  have hPad : (1+q+u)%10=1+q+u := by omega
  have hAdd : (2+q)+4=6+q := by omega
  have hScan :
      paddedScan (10::14::(1+q)::N) 0 1
        (2+exitCarry (10::14::(1+q)::N).reverse 1) 4=
      3::6::(6+q)::paddedScan N 0 1 (1+q+u) 4 := by
    simp only [padded_scan_cons,hWhole,hFourteen,hSmall,hMod,hDiv,hPad,hAdd,u,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,Nat.add_zero]
  have hm := hmap
  rw [hImage,hScan] at hm
  have hEcut := (List.cons.inj (List.cons.inj hm).2).2
  have hHead : E.headD 0=6+q := by
    simpa only [List.headD_cons] using
      congrArg (fun X : List Nat => X.headD 0) hEcut.symm
  have hq0 : q=0 := by omega
  let D := paddedScan N 0 1 (1+u) 4
  have hEshape : E=6::D := by
    simpa only [hq0,Nat.add_zero,D] using hEcut.symm
  have hD : bounded D := by
    intro x hx
    apply hE x
    rw [hEshape]
    exact List.mem_cons_of_mem 6 hx
  have hDne : D≠[] := by
    intro hz
    have hl : D.length=N.length+1 := padded_scan_length N 0 1 (1+u) 4
    rw [hz,List.length_nil] at hl
    omega
  have hDupper : D.headD 0≤11 := by
    have hb := (scan4_head_bounds N 0 1 (1+u) (by decide)).2
    change D.headD 0≤1+u+9 at hb
    omega
  exact ⟨hq0,hN,D,hEshape,hD,hDne,hDupper,by rfl⟩

theorem phase24_eleven_forces_tail_reverse_one
    (F V : List Nat) (hF : bounded F)
    (hK : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (11::F) 0 1))
    (hVhead : V.headD 0=7)
    (hmap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (11::F) 0 1) 1 0
      (3+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (11::F) 0 1).reverse 0) 2=
      V++[4]) :
    exitCarry F.reverse 1=1 := by
  let r := exitCarry F.reverse 1
  have hr : r≤1 := exit_bound F.reverse 1 (by decide)
    (fun x hx => hF x (List.mem_reverse.mp hx))
  let K := N152CarrySeparation.NeutralRunInverse.aligned F 1 1
  have hMod11 : (11+r)%10=1+r := by omega
  have hAdd : 1+(1+r)=2+r := by omega
  have hImage :
      N152CarrySeparation.NeutralRunInverse.aligned (11::F) 0 1=(2+r)::K := by
    simp only [aligned_cons,hMod11,hAdd,K,r,Nat.reduceAdd,Nat.reduceMod,
      Nat.reduceDiv,Nat.add_zero]
  have hTail : bounded K := by
    intro x hx
    apply hK x
    rw [hImage]
    exact List.mem_cons_of_mem (2+r) hx
  let u := exitCarry K.reverse 0
  have hu : u≤1 := exit_bound K.reverse 0 (by decide)
    (fun x hx => hTail x (List.mem_reverse.mp hx))
  have hWhole : exitCarry ((2+r)::K).reverse 0=0 := by
    rw [List.reverse_cons,exit_append]
    change (2+r+u)/10=0
    omega
  have hOut : (V++[4]).headD 0=7 := by
    cases V with
    | nil =>
      have hbad : (0 : Nat)=7 := hVhead
      omega
    | cons v L =>
      simpa only [List.cons_append,List.headD_cons] using hVhead
  have hh := congrArg (fun X : List Nat => X.headD 0) hmap
  rw [hImage,padded_scan_cons,hWhole] at hh
  simp only [List.headD_cons,hOut] at hh
  have hMod : (2+r+1)%10=3+r := by omega
  rw [hMod] at hh
  omega

theorem reflected_eleven_head_tail_impossible
    (N F : List Nat) (hN : bounded N) (hF : bounded F)
    (hFr : exitCarry F.reverse 1=1)
    (hmap : paddedScan N 0 1 (1+exitCarry N.reverse 1) 4=11::F) :
    False := by
  cases N with
  | nil =>
    have hh := congrArg (fun X : List Nat => X.headD 0) hmap
    have hbad : (6 : Nat)=11 := by
      simpa only [paddedScan,digits,exitCarry,List.reverse_nil,List.nil_append,
        List.zipWith_cons_cons,List.zipWith_nil_left,List.headD_cons,
        Nat.reduceAdd] using hh
    omega
  | cons n L =>
    have hn : n≤18 := hN n List.mem_cons_self
    have hL : bounded L := fun x hx => hN x (List.mem_cons_of_mem n hx)
    let r := exitCarry L.reverse 1
    have hr : r≤1 := exit_bound L.reverse 1 (by decide)
      (fun x hx => hL x (List.mem_reverse.mp hx))
    have hRev : exitCarry (n::L).reverse 1=(n+r)/10 := by
      simp only [List.reverse_cons,exit_append,exitCarry,r]
    have hm := hmap
    rw [hRev,padded_scan_cons] at hm
    change (n%10+(1+(n+r)/10))::
      paddedScan L (n/10) 1 ((n+r)%10) 4=11::F at hm
    have hh := (List.cons.inj hm).1
    have ht := (List.cons.inj hm).2
    have hq : (n+r)/10≤1 := by omega
    have hmBound : n%10<10 := Nat.mod_lt n (by decide)
    have hq1 : (n+r)/10=1 := by omega
    have hm9 : n%10=9 := by omega
    have hn9 : n=9 := by omega
    have hr1 : r=1 := by omega
    have hCut : F=paddedScan L 0 1 0 4 := by
      simpa only [hn9,hr1,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using ht.symm
    exact padded_four_zero_scan_reverse_one_impossible L F hL hF hr1 hFr hCut

theorem high_seven_fourteen_sixteen_ten_impossible
    (C E V : List Nat) (d : Nat) (hC : bounded C) (hE : bounded E)
    (hH : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (14::16::10::C) 1 1))
    (hJ : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (3::6::E) 0 1))
    (hEr : exitCarry E.reverse 1=0)
    (hd : d=5 ∨ d=7) (hVnext : d=7 → V.headD 0=7)
    (h22 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (14::16::10::C) 1 1) 0 1
      (2+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (14::16::10::C) 1 1).reverse 1) 4=
      3::6::E)
    (h24 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (3::6::E) 0 1) 0 0
      (6+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (3::6::E) 0 1).reverse 0) 2=
      (12::9::d::V)++[4]) :
    False := by
  obtain ⟨hJE,hVcut⟩ := phase24_three_six_complete_cut E V d hE hJ hEr h24
  have hdUpper : d≤7 := by rcases hd with hd|hd <;> omega
  have hEupper := phase24_low_reverse_source_head_upper E V d hE hJE hEr
    hdUpper hVcut
  obtain ⟨_,hN,D,hEshape,hD,hDne,hDupper,hDmap⟩ :=
    phase22_fourteen_sixteen_ten_complete_cut C E hC hE hH hEupper h22
  obtain ⟨hd7,hDr,hK,hDcut⟩ := phase24_six_forces_seven_complete_cut D V d hD
    (by simpa only [hEshape] using hJE) hd (by simpa only [hEshape] using hVcut)
  have hVhead := hVnext hd7
  have hNotTen : ¬D.headD 0≤10 := fun hTen =>
    phase24_reverse_one_head_ten_not_seven D V hD hDne hK hDr hTen hVhead hDcut
  have hDhead : D.headD 0=11 := by omega
  cases D with
  | nil => exact hDne rfl
  | cons b F =>
    have hb11 : b=11 := by simpa only [List.headD_cons] using hDhead
    subst b
    have hF : bounded F := fun x hx => hD x (List.mem_cons_of_mem 11 hx)
    have hFr := phase24_eleven_forces_tail_reverse_one F V hF hK hVhead hDcut
    exact reflected_eleven_head_tail_impossible
      (N152CarrySeparation.NeutralRunInverse.aligned C 1 1) F hN hF hFr hDmap.symm

abbrev HighSevenFourteenTwelveWholeResult
    (Q : Nat → List Nat) (R0 : List Nat) : Prop :=
  HighSevenTwoRowsWholeResult Q R0 ∧ (Q 21).take 5≠[7,10,10,14,12]

theorem returning_high_three_head_seven_no_71010141610
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R0 : List Nat) (h29 : Q 29=highThreeTargetPrefix++R0)
    (h7 : (Q 23).headD 0=7) :
    HighSevenFourteenTwelveWholeResult Q R0 ∧
      (Q 21).take 6≠[7,10,10,14,16,10] := by
  have hPrior : HighSevenFourteenTwelveWholeResult Q R0 :=
    returning_high_three_head_seven_no_710101412 Q h R0 h29 h7
  refine ⟨hPrior,?_⟩
  intro hTake
  have hParent := hPrior.1
  let W := (Q 21).drop 6
  have hWword : Q 21=7::10::10::14::16::10::W := by
    have hb := (List.take_append_drop 6 (Q 21)).symm
    rw [hTake] at hb
    simpa only [List.cons_append,List.nil_append,W] using hb
  have hWhole : HighSevenWholeParent Q R0 := hParent.1.1.1
  have hData := hParent.1
  rcases hData with
    ⟨_,d,V,T,R,hd,h25,hTword,hRword,hT,hR,_,_,_,_,hH,hJ,
      _,_,h22,h24,b,C,a,D,hTrow,hRrow,_,_,hRows⟩
  have hTT : 7::10::10::T=7::10::10::14::16::10::W := hTword.symm.trans hWword
  have hTshape : T=14::16::10::W :=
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
    exact List.mem_cons_of_mem 14
      (List.mem_cons_of_mem 16 (List.mem_cons_of_mem 10 hx))
  obtain ⟨E,hE,hProws⟩ := hParent.2
  rcases hProws with ⟨hP36,hEr⟩|⟨hP711,_⟩
  · have hh : 7::3::R=7::3::3::6::E := hRword.symm.trans hP36
    have hRshape : R=3::6::E := (List.cons.inj (List.cons.inj hh).2).2
    exact high_seven_fourteen_sixteen_ten_impossible W E V d hW hE
      (by simpa only [hTshape] using hH)
      (by simpa only [hRshape] using hJ) hEr hd
      (fun hd7 => high_seven_phase25_seven_next Q R0 V d hWhole h25 hd7)
      (by simpa only [hTshape,hRshape] using h22)
      (by simpa only [hRshape] using h24)
  · have hh : 7::3::R=7::3::7::11::E := hRword.symm.trans hP711
    have hRshape : R=7::11::E := (List.cons.inj (List.cons.inj hh).2).2
    have hRhead7 : R.headD 0=7 := by simp only [hRshape,List.headD_cons]
    omega

#print axioms phase22_fourteen_sixteen_ten_complete_cut
#print axioms phase24_eleven_forces_tail_reverse_one
#print axioms reflected_eleven_head_tail_impossible
#print axioms high_seven_fourteen_sixteen_ten_impossible
#print axioms returning_high_three_head_seven_no_71010141610
end PhaseTwentyTwentyFourHighSevenFourteenSixteenTenExclusion
end UniformCapLeftTailDynamics
