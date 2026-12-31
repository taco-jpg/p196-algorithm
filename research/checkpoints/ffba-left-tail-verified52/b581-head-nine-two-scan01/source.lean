import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Complete following scans in the original D/head9 branch.
Both whole maps, literal borders and independent image carries are retained.
This raw implication has no orbit or terminal-state premise.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DHeadNineFollowingScanExclusion

private theorem reverse_one_zero_head (L : List Nat)
    (hReverse : exitCarry L.reverse 1=0) :
    L≠[] ∧ L.headD 0≤9 := by
  have hNe : L≠[] := by
    intro hNil
    have hBad : (1 : Nat)=0 := by
      simpa only [hNil,List.reverse_nil,exitCarry] using hReverse
    omega
  obtain ⟨x,U,hWord⟩ := List.exists_cons_of_ne_nil hNe
  have hQuotient : (x+exitCarry U.reverse 1)/10=0 := by
    simpa only [hWord,List.reverse_cons,exit_append,exitCarry] using hReverse
  have hx : x≤9 := by omega
  exact ⟨hNe,by simpa only [hWord,List.headD_cons] using hx⟩

private theorem first_source_cell (x r : Nat)
    (hx : x=12 ∨ x=13) (hr : r≤1) :
    (x+1)/10=1 ∧
      5≤(x+1)%10+(x+r)%10 ∧ (x+1)%10+(x+r)%10≤8 := by
  rcases hx with hx | hx <;> subst x <;>
    refine ⟨?_,?_,?_⟩ <;> omega

private theorem first_image_cell (g u : Nat)
    (hgLow : 5≤g) (hgHigh : g≤8) (hu : u≤1) :
    (g+u)/10=0 ∧ (g+1)%10+2=g+3 ∧
      8≤g+3 ∧ g+3≤11 := by
  refine ⟨?_,?_,?_,?_⟩ <;> omega

private theorem second_source_cell (c r : Nat)
    (hcLow : 8≤c) (hcHigh : c≤9) (hr : r≤1)
    (hZero : (c+r)/10=0) :
    c/10=0 ∧ c%10=c ∧ (c+r)%10=c+r ∧
      c+(c+r)=2*c+r ∧ 16≤2*c+r ∧ 2*c+r≤18 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> omega

private theorem second_image_cell (k v : Nat)
    (hkLow : 16≤k) (hkHigh : k≤18) (hv : v≤1) :
    (k+v)/10=1 ∧ 10≤(k+1)%10+3 ∧ (k+1)%10+3≤12 := by
  refine ⟨?_,?_,?_⟩ <;> omega

structure HeadNineFollowingScanData (A C D : List Nat) : Prop where
  source_bounded : bounded A
  first_image_bounded : bounded (aligned A 1 0)
  middle_bounded : bounded C
  second_image_bounded : bounded (aligned C 0 1)
  output_bounded : bounded D
  middle_reverse : exitCarry C.reverse 1=0
  output_reverse : exitCarry D.reverse 1=0
  map32 : paddedScan (aligned A 1 0) 1 0
    (2+exitCarry (aligned A 1 0).reverse 0) 8=C++[16]
  map34 : paddedScan (aligned C 0 1) 1 1
    (2+exitCarry (aligned C 0 1).reverse 1) 4=D++[10]
  middle_nonempty : C≠[]
  output_nonempty : D≠[]
  middle_head_upper : C.headD 0≤9
  output_head_upper : D.headD 0≤9
  source_head_not_twelve : A.headD 0≠12
  source_head_not_thirteen : A.headD 0≠13

theorem following_scans_exclude_twelve_thirteen
    (A C D : List Nat)
    (hA : bounded A) (hFirstImage : bounded (aligned A 1 0))
    (hC : bounded C) (hSecondImage : bounded (aligned C 0 1))
    (hD : bounded D)
    (hCReverse : exitCarry C.reverse 1=0)
    (hDReverse : exitCarry D.reverse 1=0)
    (hMap32 : paddedScan (aligned A 1 0) 1 0
      (2+exitCarry (aligned A 1 0).reverse 0) 8=C++[16])
    (hMap34 : paddedScan (aligned C 0 1) 1 1
      (2+exitCarry (aligned C 0 1).reverse 1) 4=D++[10]) :
    HeadNineFollowingScanData A C D := by
  obtain ⟨hCNe,hCUpper⟩ := reverse_one_zero_head C hCReverse
  obtain ⟨hDNe,hDUpper⟩ := reverse_one_zero_head D hDReverse
  have hNot : ¬(A.headD 0=12 ∨ A.headD 0=13) := by
    intro hHead
    have hANe : A≠[] := by
      intro hNil
      have hBad : (0 : Nat)=12 ∨ (0 : Nat)=13 := by
        simpa only [hNil,List.headD_nil] using hHead
      exact (by decide : ¬((0 : Nat)=12 ∨ (0 : Nat)=13)) hBad
    obtain ⟨x,R,hAWord⟩ := List.exists_cons_of_ne_nil hANe
    obtain ⟨c,V,hCWord⟩ := List.exists_cons_of_ne_nil hCNe
    obtain ⟨d,F,hDWord⟩ := List.exists_cons_of_ne_nil hDNe
    have hx : x=12 ∨ x=13 := by
      simpa only [hAWord,List.headD_cons] using hHead
    have hR : bounded R := fun y hy => hA y
      (by rw [hAWord]; exact List.mem_cons_of_mem x hy)
    let r := exitCarry R.reverse 0
    have hr : r≤1 := exit_bound R.reverse 0 (by decide)
      (fun y hy => hR y (List.mem_reverse.mp hy))
    obtain ⟨hForward,hgLow,hgHigh⟩ := first_source_cell x r hx hr
    let g := (x+1)%10+(x+r)%10
    let G := aligned R 1 0
    have hFirstWord : aligned A 1 0=g::G := by
      rw [hAWord,aligned_cons]
      change g::aligned R ((x+1)/10) 0=g::aligned R 1 0
      exact congrArg (fun i : Nat => g::aligned R i 0) hForward
    have hG : bounded G := fun y hy => hFirstImage y
      (by rw [hFirstWord]; exact List.mem_cons_of_mem g hy)
    let u := exitCarry G.reverse 0
    have hu : u≤1 := exit_bound G.reverse 0 (by decide)
      (fun y hy => hG y (List.mem_reverse.mp hy))
    obtain ⟨hFirstCarry,hFirstOut,hCLower,hCMax⟩ :=
      first_image_cell g u hgLow hgHigh hu
    have hFirstReverse : exitCarry (aligned A 1 0).reverse 0=0 := by
      simpa only [hFirstWord,List.reverse_cons,exit_append,exitCarry,u]
        using hFirstCarry
    have hFull32 : paddedScan (aligned A 1 0) 1 0 2 8=C++[16] := by
      simpa only [hFirstReverse,Nat.add_zero] using hMap32
    have hCHead : c=g+3 := by
      have hh := congrArg (fun L : List Nat => L.headD 0) hFull32
      simpa only [hFirstWord,padded_scan_cons,hCWord,
        List.cons_append,List.headD_cons,hFirstOut] using hh.symm
    have hcLow : 8≤c := by simpa only [hCHead] using hCLower
    have hcHigh : c≤9 := by
      simpa only [hCWord,List.headD_cons] using hCUpper
    have hV : bounded V := fun y hy => hC y
      (by rw [hCWord]; exact List.mem_cons_of_mem c hy)
    let rC := exitCarry V.reverse 1
    have hrC : rC≤1 := exit_bound V.reverse 1 (by decide)
      (fun y hy => hV y (List.mem_reverse.mp hy))
    have hCZero : (c+rC)/10=0 := by
      simpa only [hCWord,List.reverse_cons,exit_append,exitCarry,rC]
        using hCReverse
    obtain ⟨hcDiv,hcMod,hcrMod,hSum,hkLow,hkHigh⟩ :=
      second_source_cell c rC hcLow hcHigh hrC hCZero
    let k := 2*c+rC
    let K := aligned V 0 1
    have hSecondWord : aligned C 0 1=k::K := by
      rw [hCWord,aligned_cons]
      change ((c+0)%10+(c+rC)%10)::aligned V ((c+0)/10) 1=
        (2*c+rC)::aligned V 0 1
      simp only [Nat.add_zero,hcDiv,hcMod,hcrMod,hSum]
    have hK : bounded K := fun y hy => hSecondImage y
      (by rw [hSecondWord]; exact List.mem_cons_of_mem k hy)
    let v := exitCarry K.reverse 1
    have hv : v≤1 := exit_bound K.reverse 1 (by decide)
      (fun y hy => hK y (List.mem_reverse.mp hy))
    obtain ⟨hSecondCarry,hDLower,hDMax⟩ :=
      second_image_cell k v hkLow hkHigh hv
    have hSecondReverse : exitCarry (aligned C 0 1).reverse 1=1 := by
      simpa only [hSecondWord,List.reverse_cons,exit_append,exitCarry,v]
        using hSecondCarry
    have hFull34 : paddedScan (aligned C 0 1) 1 1 3 4=D++[10] := by
      simpa only [hSecondReverse,Nat.reduceAdd] using hMap34
    have hDHead : d=(k+1)%10+3 := by
      have hh := congrArg (fun L : List Nat => L.headD 0) hFull34
      simpa only [hSecondWord,padded_scan_cons,hDWord,
        List.cons_append,List.headD_cons] using hh.symm
    have hdLow : 10≤d := by simpa only [hDHead] using hDLower
    have hdHigh : d≤9 := by
      simpa only [hDWord,List.headD_cons] using hDUpper
    exact (by decide : ¬((10 : Nat)≤9)) (Nat.le_trans hdLow hdHigh)
  exact
    { source_bounded := hA
      first_image_bounded := hFirstImage
      middle_bounded := hC
      second_image_bounded := hSecondImage
      output_bounded := hD
      middle_reverse := hCReverse
      output_reverse := hDReverse
      map32 := hMap32
      map34 := hMap34
      middle_nonempty := hCNe
      output_nonempty := hDNe
      middle_head_upper := hCUpper
      output_head_upper := hDUpper
      source_head_not_twelve := fun h => hNot (Or.inl h)
      source_head_not_thirteen := fun h => hNot (Or.inr h) }

end B581DHeadNineFollowingScanExclusion
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581DHeadNineFollowingScanExclusion.following_scans_exclude_twelve_thirteen
