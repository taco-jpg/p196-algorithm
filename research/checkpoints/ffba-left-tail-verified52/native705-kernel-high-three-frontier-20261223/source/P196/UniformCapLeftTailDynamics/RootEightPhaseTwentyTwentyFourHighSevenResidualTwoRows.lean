import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourHighSevenThreeOneExclusion

/-! Two correlated actual head7 residual rows, derived symbolically.
The terminal16 state and both complete maps remain on the same words.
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
open PhaseTwentyTwentyFourHighSevenThreeOneExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentyTwentyFourHighSevenResidualTwoRows

private theorem phase24_second_scalar
    (x r g u t : Nat) (hx : x≤18) (hr : r≤1) (hg : g≤18)
    (hu : u≤1) (ht : t≤1) (hrev : (x+r)/10=t)
    (hcell : g=x%10+(x+r)%10)
    (hhead : (g+t)%10+(6-t)+(g+u)/10=9) :
    (t=0 ∧ x=1 ∧ r=1) ∨ (t=0 ∧ x=6 ∧ r=0) ∨
      (t=1 ∧ x=11 ∧ r=1) ∨ (t=1 ∧ x=16 ∧ r=0) := by
  have hq : (g+u)/10≤1 := by omega
  have htb : t=0 ∨ t=1 := by omega
  rcases htb with rfl|rfl
  · simp only [Nat.add_zero,Nat.sub_zero] at hhead
    have hxr : x+r<10 := by omega
    have hxm : x%10=x := Nat.mod_eq_of_lt (by omega)
    have hxrm : (x+r)%10=x+r := Nat.mod_eq_of_lt hxr
    rw [hxm,hxrm] at hcell
    by_cases hsmall : g<10
    · have hgm : g%10=g := Nat.mod_eq_of_lt hsmall
      have hgu : g+u<10 := by omega
      have hq0 : (g+u)/10=0 := Nat.div_eq_of_lt hgu
      exact Or.inl ⟨rfl,by omega,by omega⟩
    · have hq1 : (g+u)/10=1 := by omega
      have hgm : g%10=g-10 := by omega
      exact Or.inr (Or.inl ⟨rfl,by omega,by omega⟩)
  · change (g+1)%10+5+(g+u)/10=9 at hhead
    have hxl : 9≤x := by omega
    by_cases hx9 : x=9
    · have hr1 : r=1 := by omega
      have hg9 : g=9 := by
        simpa only [hx9,hr1,Nat.reduceAdd,Nat.reduceMod] using hcell
      have hmod0 : (g+1)%10=0 := by
        simp only [hg9,Nat.reduceAdd,Nat.reduceMod]
      omega
    · have hx10 : 10≤x := by omega
      have hxm : x%10=x-10 := by omega
      have hxrm : (x+r)%10=x+r-10 := by omega
      rw [hxm,hxrm] at hcell
      by_cases hsmall : g<10
      · by_cases hg9 : g=9
        · have hmod0 : (g+1)%10=0 := by
            simp only [hg9,Nat.reduceAdd,Nat.reduceMod]
          omega
        · have hgu : g+u<10 := by omega
          have hq0 : (g+u)/10=0 := Nat.div_eq_of_lt hgu
          have hgm : (g+1)%10=g+1 := Nat.mod_eq_of_lt (by omega)
          exact Or.inr (Or.inr (Or.inl ⟨rfl,by omega,by omega⟩))
      · have hq1 : (g+u)/10=1 := by omega
        have hgm : (g+1)%10=g+1-10 := by omega
        exact Or.inr (Or.inr (Or.inr ⟨rfl,by omega,by omega⟩))

theorem phase24_second_source_rows
    (D V : List Nat) (t d : Nat) (hD : bounded D)
    (hJ : bounded (N152CarrySeparation.NeutralRunInverse.aligned D 0 1))
    (ht : t≤1) (hDr : exitCarry D.reverse 1=t)
    (hmap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned D 0 1) t 0
      (6-t+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned D 0 1).reverse 0) 2=
      9::((d::V)++[4])) :
    ∃ x E, D=x::E ∧ bounded E ∧
      ((t=0 ∧ x=1 ∧ exitCarry E.reverse 1=1) ∨
       (t=0 ∧ x=6 ∧ exitCarry E.reverse 1=0) ∨
       (t=1 ∧ x=11 ∧ exitCarry E.reverse 1=1) ∨
       (t=1 ∧ x=16 ∧ exitCarry E.reverse 1=0)) := by
  have hDne : D≠[] := by
    intro hz
    have hl := congrArg List.length hmap
    simp only [padded_scan_length,
      PhaseFourteenThirtySmallOnePrefixInverse.aligned_length,hz,
      List.length_cons,List.length_append,List.length_nil] at hl
    omega
  let J := N152CarrySeparation.NeutralRunInverse.aligned D 0 1
  obtain ⟨x,E,g,N,r,hDshape,hx,hE,hrDef,hr,hcell,hJshape,hg,hN,_⟩ :=
    aligned_first_cell D J 0 hD hJ rfl hDne
  have hrev : (x+r)/10=t := by
    simpa only [hDshape,List.reverse_cons,exit_append,exitCarry,←hrDef] using hDr
  let u := exitCarry N.reverse 0
  have hu : u≤1 := exit_bound N.reverse 0 (by decide)
    (fun y hy => hN y (List.mem_reverse.mp hy))
  have hJrev : exitCarry J.reverse 0=(g+u)/10 := by
    rw [hJshape,List.reverse_cons,exit_append]
    rfl
  have hh := congrArg (fun X : List Nat => X.headD 0) hmap
  change (paddedScan J t 0 (6-t+exitCarry J.reverse 0) 2).headD 0=
    (9::((d::V)++[4])).headD 0 at hh
  rw [hJrev,hJshape,padded_scan_cons] at hh
  simp only [List.headD_cons] at hh
  have hhead : (g+t)%10+(6-t)+(g+u)/10=9 := by omega
  have hRows := phase24_second_scalar x r g u t hx hr hg hu ht hrev
    (by simpa only [Nat.add_zero] using hcell) hhead
  exact ⟨x,E,hDshape,hE,by simpa only [hrDef] using hRows⟩

theorem phase22_seven_sixteen_impossible
    (T D V : List Nat) (d : Nat)
    (hT : bounded T) (hR : bounded (7::16::D))
    (hH : bounded (N152CarrySeparation.NeutralRunInverse.aligned T 1 1))
    (hJ : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (7::16::D) 0 1))
    (hTr : exitCarry T.reverse 1=1) (hRr : exitCarry (7::16::D).reverse 1=0)
    (h22 : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) 0 1
      (2+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1) 4=
      7::16::D)
    (h24 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (7::16::D) 0 1) 0 0
      (6+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (7::16::D) 0 1).reverse 0) 2=
      (12::9::d::V)++[4]) :
    False := by
  obtain ⟨_,b,C,a,L,hTshape,hRshape,hC,_,hRows⟩ :=
    high_seven_residual_head_rows T (7::16::D) V d hT hR hH hJ hTr hRr h22 h24
  have ha7 : a=7 := (List.cons.inj hRshape).1.symm
  have hChoice :
      (b=12 ∧ exitCarry C.reverse 1=0) ∨
        (b=16 ∧ exitCarry C.reverse 1=1) := by
    rcases hRows with ⟨_,_,ha,_⟩|⟨_,_,ha,_⟩|⟨hb,hr,_,_⟩|⟨hb,hr,_,_⟩
    · omega
    · omega
    · exact Or.inl ⟨hb,hr⟩
    · exact Or.inr ⟨hb,hr⟩
  let G := N152CarrySeparation.NeutralRunInverse.aligned C 1 1
  rcases hChoice with ⟨hb,hCr⟩|⟨hb,hCr⟩
  · have hImage : N152CarrySeparation.NeutralRunInverse.aligned T 1 1=5::G := by
      simp only [hTshape,hb,aligned_cons,hCr,G,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
    have hG : bounded G := by
      intro x hx
      apply hH x
      rw [hImage]
      exact List.mem_cons_of_mem 5 hx
    have hu : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
      (fun x hx => hG x (List.mem_reverse.mp hx))
    have hHr : exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1=0 := by
      rw [hImage,List.reverse_cons,exit_append]
      change (5+exitCarry G.reverse 1)/10=0
      omega
    have hMod : (5+exitCarry G.reverse 1)%10=5+exitCarry G.reverse 1 := by omega
    have hcut : paddedScan G 0 1 (5+exitCarry G.reverse 1) 4=16::D := by
      have hm := h22
      rw [hHr,hImage,padded_scan_cons] at hm
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,Nat.add_zero,hMod] at hm
      exact (List.cons.inj hm).2
    have hupp := (scan4_head_bounds G 0 1 (5+exitCarry G.reverse 1) (by decide)).2
    rw [hcut,List.headD_cons] at hupp
    omega
  · have hImage : N152CarrySeparation.NeutralRunInverse.aligned T 1 1=14::G := by
      simp only [hTshape,hb,aligned_cons,hCr,G,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
    have hG : bounded G := by
      intro x hx
      apply hH x
      rw [hImage]
      exact List.mem_cons_of_mem 14 hx
    have hu : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
      (fun x hx => hG x (List.mem_reverse.mp hx))
    have hHr : exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1=1 := by
      rw [hImage,List.reverse_cons,exit_append]
      change (14+exitCarry G.reverse 1)/10=1
      omega
    have hMod : (14+exitCarry G.reverse 1)%10=4+exitCarry G.reverse 1 := by omega
    have hcut : paddedScan G 1 1 (4+exitCarry G.reverse 1) 4=16::D := by
      have hm := h22
      rw [hHr,hImage,padded_scan_cons] at hm
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,Nat.add_zero,hMod] at hm
      exact (List.cons.inj hm).2
    have hupp := (scan4_head_bounds G 1 1 (4+exitCarry G.reverse 1) (by decide)).2
    rw [hcut,List.headD_cons] at hupp
    omega

theorem high_seven_residual_two_rows
    (T R V : List Nat) (d : Nat)
    (hT : bounded T) (hR : bounded R)
    (hH : bounded (N152CarrySeparation.NeutralRunInverse.aligned T 1 1))
    (hJ : bounded (N152CarrySeparation.NeutralRunInverse.aligned R 0 1))
    (hTr : exitCarry T.reverse 1=1) (hRr : exitCarry R.reverse 1=0)
    (hState : Terminal16State T 7) (hd : d=5 ∨ d=7)
    (h22 : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) 0 1
      (2+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1) 4=R)
    (h24 : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned R 0 1) 0 0
      (6+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned R 0 1).reverse 0) 2=
      (12::9::d::V)++[4]) :
    ∃ E, bounded E ∧
      ((R=3::6::E ∧ exitCarry E.reverse 1=0) ∨
       (R=7::11::E ∧ exitCarry E.reverse 1=1)) := by
  obtain ⟨_,b,C,a,D,_,hRshape,_,hD,hRows⟩ :=
    high_seven_residual_head_rows T R V d hT hR hH hJ hTr hRr h22 h24
  have hChoice : (a=3 ∧ exitCarry D.reverse 1=0) ∨
      (a=7 ∧ exitCarry D.reverse 1=1) := by
    rcases hRows with ⟨_,_,ha,hr⟩|⟨_,_,ha,hr⟩|⟨_,_,ha,hr⟩|⟨_,_,ha,hr⟩
    · exact Or.inl ⟨ha,hr⟩
    · exact Or.inl ⟨ha,hr⟩
    · exact Or.inr ⟨ha,hr⟩
    · exact Or.inr ⟨ha,hr⟩
  let J := N152CarrySeparation.NeutralRunInverse.aligned D 0 1
  rcases hChoice with ⟨ha,hDr⟩|⟨ha,hDr⟩
  · have hImage : N152CarrySeparation.NeutralRunInverse.aligned R 0 1=6::J := by
      simp only [hRshape,ha,aligned_cons,hDr,J,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
    have hJD : bounded J := by
      intro x hx
      apply hJ x
      rw [hImage]
      exact List.mem_cons_of_mem 6 hx
    have hu : exitCarry J.reverse 0≤1 := exit_bound J.reverse 0 (by decide)
      (fun x hx => hJD x (List.mem_reverse.mp hx))
    have hJrev : exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned R 0 1).reverse 0=0 := by
      rw [hImage,List.reverse_cons,exit_append]
      change (6+exitCarry J.reverse 0)/10=0
      omega
    have hMod : (6+exitCarry J.reverse 0)%10=6+exitCarry J.reverse 0 := by omega
    have hcut : paddedScan J 0 0 (6+exitCarry J.reverse 0) 2=
        9::((d::V)++[4]) := by
      have hm := h24
      rw [hJrev,hImage,padded_scan_cons] at hm
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,Nat.add_zero,hMod,
        List.cons_append] at hm
      exact (List.cons.inj hm).2
    obtain ⟨x,E,hDshape,hE,hNext⟩ :=
      phase24_second_source_rows D V 0 d hD hJD (by decide) hDr hcut
    rcases hNext with ⟨_,hx,hEr⟩|⟨_,hx,hEr⟩|⟨hz,_,_⟩|⟨hz,_,_⟩
    · have hR31 : R=3::1::E := by simpa only [ha,hDshape,hx] using hRshape
      exact False.elim (high_seven_three_one_impossible T E V d hT hE hH
        (by simpa only [hR31] using hJ) hTr hState hd
        (by simpa only [hR31] using h22) (by simpa only [hR31] using h24))
    · have hR36 : R=3::6::E := by simpa only [ha,hDshape,hx] using hRshape
      exact ⟨E,hE,Or.inl ⟨hR36,hEr⟩⟩
    · omega
    · omega
  · have hImage : N152CarrySeparation.NeutralRunInverse.aligned R 0 1=15::J := by
      simp only [hRshape,ha,aligned_cons,hDr,J,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
    have hJD : bounded J := by
      intro x hx
      apply hJ x
      rw [hImage]
      exact List.mem_cons_of_mem 15 hx
    have hu : exitCarry J.reverse 0≤1 := exit_bound J.reverse 0 (by decide)
      (fun x hx => hJD x (List.mem_reverse.mp hx))
    have hJrev : exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned R 0 1).reverse 0=1 := by
      rw [hImage,List.reverse_cons,exit_append]
      change (15+exitCarry J.reverse 0)/10=1
      omega
    have hMod : (15+exitCarry J.reverse 0)%10=5+exitCarry J.reverse 0 := by omega
    have hcut : paddedScan J 1 0 (5+exitCarry J.reverse 0) 2=
        9::((d::V)++[4]) := by
      have hm := h24
      rw [hJrev,hImage,padded_scan_cons] at hm
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,Nat.add_zero,hMod,
        List.cons_append] at hm
      exact (List.cons.inj hm).2
    obtain ⟨x,E,hDshape,hE,hNext⟩ :=
      phase24_second_source_rows D V 1 d hD hJD (by decide) hDr hcut
    rcases hNext with ⟨hz,_,_⟩|⟨hz,_,_⟩|⟨_,hx,hEr⟩|⟨_,hx,hEr⟩
    · omega
    · omega
    · have hR711 : R=7::11::E := by simpa only [ha,hDshape,hx] using hRshape
      exact ⟨E,hE,Or.inr ⟨hR711,hEr⟩⟩
    · have hR716 : R=7::16::E := by simpa only [ha,hDshape,hx] using hRshape
      exact False.elim (phase22_seven_sixteen_impossible T E V d hT
        (by simpa only [hR716] using hR) hH (by simpa only [hR716] using hJ)
        hTr (by simpa only [hR716] using hRr)
        (by simpa only [hR716] using h22) (by simpa only [hR716] using h24))

theorem returning_high_three_head_seven_symbolic_two_rows
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R0 : List Nat) (h29 : Q 29=highThreeTargetPrefix++R0)
    (h7 : (Q 23).headD 0=7) :
    HighSevenResidualWholeResult Q R0 ∧
      ∃ E, bounded E ∧
        ((Q 23=7::3::3::6::E ∧ exitCarry E.reverse 1=0) ∨
         (Q 23=7::3::7::11::E ∧ exitCarry E.reverse 1=1)) := by
  have hParent : HighSevenResidualWholeResult Q R0 :=
    returning_high_three_head_seven_residual Q h R0 h29 h7
  have hData := hParent
  rcases hData with
    ⟨_,d,V,T,R,hd,_,_,hPshape,hT,hR,hTr,_,hRr,_,hH,hJ,hState,_,h22,h24,_⟩
  obtain ⟨E,hE,hRows⟩ :=
    high_seven_residual_two_rows T R V d hT hR hH hJ hTr hRr hState hd h22 h24
  refine ⟨hParent,E,hE,?_⟩
  rcases hRows with ⟨hR36,hEr⟩|⟨hR711,hEr⟩
  · exact Or.inl ⟨by simpa only [hR36] using hPshape,hEr⟩
  · exact Or.inr ⟨by simpa only [hR711] using hPshape,hEr⟩

#print axioms phase24_second_scalar
#print axioms phase24_second_source_rows
#print axioms phase22_seven_sixteen_impossible
#print axioms high_seven_residual_two_rows
#print axioms returning_high_three_head_seven_symbolic_two_rows
end PhaseTwentyTwentyFourHighSevenResidualTwoRows
end UniformCapLeftTailDynamics
