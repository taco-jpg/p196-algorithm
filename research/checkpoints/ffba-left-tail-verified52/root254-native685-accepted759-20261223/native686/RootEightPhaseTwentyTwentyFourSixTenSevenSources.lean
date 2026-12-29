import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySevenTenResidual
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyFourSixNineTenSources

/-! Complete same-word phase20/22/24 continuation of the second10 arm.
The actual phase20 terminal16 supplies the lower bound at V. The full
phase22 cut and phase24 terminal4 force C=6,7,7 followed by the SAME J.
All reflected inlets and full maps remain in the result.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTwentyPrefix PhaseTwentyFourPrefix PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentySevenTenResidual PhaseTwentyFourSixNineTenSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTwentyTwentyFourSixTenSevenSources

private theorem padded_head_lower (A : List Nat) (i j p t : Nat) :
    p≤(paddedScan A i j p t).headD 0 := by
  cases A with
  | nil =>
    simp only [paddedScan,digits,exitCarry,List.reverse_nil,List.nil_append,
      List.zipWith_cons_cons,List.zipWith_nil_left,List.headD_cons]
    exact Nat.le_add_left _ _
  | cons a A =>
    rw [padded_scan_cons]
    simp only [List.headD_cons]
    exact Nat.le_add_left _ _

private theorem padded_four_one_head_upper
    (A : List Nat) (j p : Nat) (hp : p≤2) :
    (paddedScan A 1 j p 4).headD 0≤11 := by
  cases A with
  | nil =>
    simp only [paddedScan,digits,exitCarry,List.reverse_nil,List.nil_append,
      List.zipWith_cons_cons,List.zipWith_nil_left,List.headD_cons]
    omega
  | cons a A =>
    rw [padded_scan_cons]
    simp only [List.headD_cons]
    have hm := Nat.mod_lt (a+1) (by decide : 0<10)
    omega

private theorem phase22_ten_cell_choices
    (v q s f y : Nat) (hv : 2≤v) (hq : q≤1) (hf : f≤1)
    (hsmall : v+q<10) (hs : s=(v+1)%10+(v+q)%10)
    (hy : s%10+(s+f)/10=y) (hchoice : y=2 ∨ y=7) :
    (y=2 ∧ v=5 ∧ q=0 ∧ s=11) ∨
    (y=7 ∧ ((v=3 ∧ q=0 ∧ s=7) ∨ (v=7 ∧ q=1 ∧ s=16))) := by
  have hv9 : v≤9 := by omega
  by_cases h9 : v=9
  · have hq0 : q=0 := by omega
    have hs9 : s=9 := by
      simpa only [h9,hq0,Nat.reduceAdd,Nat.reduceMod] using hs
    rw [hs9] at hy
    rcases hchoice with h2|h7 <;> omega
  · have hv8 : v≤8 := by omega
    have hm1 : (v+1)%10=v+1 := Nat.mod_eq_of_lt (by omega)
    have hm2 : (v+q)%10=v+q := Nat.mod_eq_of_lt hsmall
    have hslinear : s=2*v+q+1 := by
      rw [hm1,hm2] at hs
      omega
    have hs18 : s≤18 := by omega
    have hcarry : (s+f)/10=0 ∨ (s+f)/10=1 := by omega
    rcases hchoice with hy2|hy7
    · rcases hcarry with hc0|hc1
      · exfalso
        omega
      · exact Or.inl ⟨hy2,by omega,by omega,by omega⟩
    · rcases hcarry with hc0|hc1
      · exact Or.inr ⟨hy7,Or.inl ⟨by omega,by omega,by omega⟩⟩
      · exact Or.inr ⟨hy7,Or.inr ⟨by omega,by omega,by omega⟩⟩

theorem phase20_phase22_phase24_six_ten_seven_sources
    (W V D C E R : List Nat)
    (hW : bounded W) (hV : bounded V) (hD : bounded D)
    (hC : bounded C) (hE : bounded E)
    (hVr : exitCarry V.reverse 1=0)
    (h20 : phase20Prefix W=(7::10::V)++[16])
    (hDword : D=aligned (7::10::V) 0 1)
    (h22 : phase22Prefix D=10::C)
    (hChead : C.headD 0=6) (hCtail : exitCarry C.tail.reverse 1=0)
    (hEword : E=aligned C 1 1)
    (h24 : phase24Prefix E=(5::9::10::R)++[4]) :
    phase20Prefix W=(7::10::V)++[16] ∧
    D=aligned (7::10::V) 0 1 ∧ phase22Prefix D=10::C ∧
    E=aligned C 1 1 ∧ phase24Prefix E=(5::9::10::R)++[4] ∧
      ∃ v T J, V=v::T ∧ C=6::7::7::J ∧ bounded T ∧ bounded J ∧
        exitCarry J.reverse 1=0 ∧
        ((v=3 ∧ exitCarry T.reverse 1=0) ∨
         (v=7 ∧ exitCarry T.reverse 1=1)) := by
  obtain ⟨_,_,y,z,J,hCshape,hJ,h24choices⟩ :=
    phase24_six_nine_ten_sources C E R hC hE hChead hCtail hEword h24
  have hDlen : D.length=V.length+2 := by
    rw [hDword,aligned_length]
    simp only [List.length_cons]
    all_goals omega
  have h22len := congrArg List.length h22
  change (paddedScan D 0 1 (4+exitCarry D.reverse 1) 4).length=
    (10::C).length at h22len
  rw [padded_scan_length,hCshape] at h22len
  simp only [List.length_cons] at h22len
  have hVne : V≠[] := by
    intro hz
    rw [hz] at hDlen
    simp only [List.length_nil] at hDlen
    omega
  obtain ⟨v,T,hVshape⟩ : ∃ v T, V=v::T := by
    cases V with
    | nil => exact False.elim (hVne rfl)
    | cons v T => exact ⟨v,T,rfl⟩
  subst V
  have hv2 : 2≤v := by
    have h := phase20_seven_ten_third_lower W (v::T) hW h20
    simpa only [List.cons_append,List.headD_cons] using h
  have hT : bounded T := fun x hx => hV x (List.mem_cons_of_mem v hx)
  let q := exitCarry T.reverse 1
  have hq : q≤1 := exit_bound T.reverse 1 (by decide)
    (fun x hx => hT x (List.mem_reverse.mp hx))
  have hvquot : (v+q)/10=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry,q] using hVr
  have hvsmall : v+q<10 := by omega
  let S := aligned (v::T) 1 1
  have h10r : exitCarry (10::v::T).reverse 1=1 := by
    rw [List.reverse_cons,exit_append]
    change (10+exitCarry (v::T).reverse 1)/10=1
    rw [hVr]
    all_goals decide
  have hDshape : D=15::0::S := by
    simpa only [aligned_cons,h10r,hVr,Nat.reduceAdd,Nat.reduceMod,
      Nat.reduceDiv,S] using hDword
  have hS : bounded S := by
    intro x hx
    apply hD x
    rw [hDshape]
    exact List.mem_cons_of_mem 15 (List.mem_cons_of_mem 0 hx)
  have hSr : exitCarry S.reverse 1≤1 := exit_bound S.reverse 1 (by decide)
    (fun x hx => hS x (List.mem_reverse.mp hx))
  have h0r : exitCarry (0::S).reverse 1=0 := by
    rw [List.reverse_cons,exit_append]
    change (0+exitCarry S.reverse 1)/10=0
    omega
  have hDr : exitCarry D.reverse 1=1 := by
    rw [hDshape,List.reverse_cons,exit_append]
    change (15+exitCarry (0::S).reverse 1)/10=1
    rw [h0r]
    all_goals decide
  have h22scan : paddedScan (15::0::S) 0 1 5 4=10::6::y::z::J := by
    change paddedScan D 0 1 (4+exitCarry D.reverse 1) 4=10::C at h22
    rw [hDr,hDshape,hCshape] at h22
    exact h22
  have hSrmod : exitCarry S.reverse 1%10=exitCarry S.reverse 1 :=
    Nat.mod_eq_of_lt (by omega)
  have h22tail : paddedScan S 0 1 (exitCarry S.reverse 1) 4=y::z::J := by
    have hh := congrArg (fun L : List Nat => L.tail.tail) h22scan
    simpa only [padded_scan_cons,h0r,Nat.reduceAdd,Nat.reduceMod,
      Nat.reduceDiv,List.tail_cons,Nat.zero_add,hSrmod] using hh
  let s := (v+1)%10+(v+q)%10
  let Y := aligned T ((v+1)/10) 1
  have hSshape : S=s::Y := aligned_cons v T 1 1
  have hY : bounded Y := by
    intro x hx
    apply hS x
    rw [hSshape]
    exact List.mem_cons_of_mem s hx
  let f := exitCarry Y.reverse 1
  have hf : f≤1 := exit_bound Y.reverse 1 (by decide)
    (fun x hx => hY x (List.mem_reverse.mp hx))
  have hSrquot : exitCarry S.reverse 1=(s+f)/10 := by
    simp only [hSshape,List.reverse_cons,exit_append,exitCarry,f]
  have h22cells :
      (s%10+(s+f)/10)::paddedScan Y (s/10) 1 ((s+f)%10) 4=y::z::J := by
    have hh := h22tail
    rw [hSrquot,hSshape,padded_scan_cons] at hh
    simpa only [Nat.add_zero,f] using hh
  have hsy : s%10+(s+f)/10=y := (List.cons.inj h22cells).1
  have hYmap : paddedScan Y (s/10) 1 ((s+f)%10) 4=z::J :=
    (List.cons.inj h22cells).2
  have hychoice : y=2 ∨ y=7 := h24choices.elim
    (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hscalar := phase22_ten_cell_choices v q s f y hv2 hq hf hvsmall rfl hsy hychoice
  have hhigh : y=7 ∧ ((v=3 ∧ q=0 ∧ s=7) ∨ (v=7 ∧ q=1 ∧ s=16)) := by
    rcases hscalar with ⟨hy2,_,_,hs11⟩|hhigh
    · have hfmod : (11+f)%10=1+f := by omega
      have hYmap' : paddedScan Y 1 1 (1+f) 4=z::J := by
        simpa only [hs11,hfmod,Nat.reduceDiv] using hYmap
      have hupper := padded_four_one_head_upper Y 1 (1+f) (by omega)
      have hz11 : z≤11 := by
        simpa only [hYmap',List.headD_cons] using hupper
      rcases h24choices with ⟨_,_,hz12⟩|⟨hy7,_⟩
      · exact False.elim (by omega)
      · exact False.elim ((by decide : (2 : Nat)≠7) (hy2.symm.trans hy7))
    · exact hhigh
  have hp6 : 6≤(s+f)%10 := by
    rcases hhigh.2 with h7|h16
    · rw [h7.2.2]
      omega
    · rw [h16.2.2]
      omega
  have hLower := padded_head_lower Y (s/10) 1 ((s+f)%10) 4
  have hz6 : 6≤z := by
    have h := Nat.le_trans hp6 hLower
    simpa only [hYmap,List.headD_cons] using h
  have hzJ : z=7 ∧ exitCarry J.reverse 1=0 := by
    rcases h24choices with ⟨hy2,_⟩|⟨_,hzchoice⟩
    · exact False.elim ((by decide : (7 : Nat)≠2) (hhigh.1.symm.trans hy2))
    · rcases hzchoice with ⟨hz2,_⟩|h7
      · have hbad : 6≤(2 : Nat) := by simpa only [hz2] using hz6
        exact False.elim ((by decide : ¬(6 : Nat)≤2) hbad)
      · exact h7
  refine ⟨h20,hDword,h22,hEword,h24,v,T,J,rfl,?_,hT,hJ,hzJ.2,?_⟩
  · simpa only [hhigh.1,hzJ.1] using hCshape
  · exact hhigh.2.elim (fun h => Or.inl ⟨h.1,h.2.1⟩)
      (fun h => Or.inr ⟨h.1,h.2.1⟩)

#print axioms padded_head_lower
#print axioms padded_four_one_head_upper
#print axioms phase22_ten_cell_choices
#print axioms phase20_phase22_phase24_six_ten_seven_sources
end PhaseTwentyTwentyFourSixTenSevenSources
end UniformCapLeftTailDynamics
