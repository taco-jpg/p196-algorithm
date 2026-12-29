import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixFourteenExclusion
import Lean.PrivateName

/-! Generic complete phase24 consequences for an actual source beginning6
and actual output beginning5,9,10. The two existing scalar suppliers are
reused with their exact private identities. The remaining seven-source
case keeps the actual reflected carry and the complete terminal4 map.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTwentyFourPrefix PhaseFourteenThirtySmallOnePrefixInverse
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTwentyFourSixNineTenSources

macro "six_ten_phase24_second_choices" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixFourteenExclusion
    `UniformCapLeftTailDynamics.PhaseTwentyTwentyFourSixFourteenExclusion.phase24_second_nine_choices))
macro "six_ten_phase24_two_lower" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixFourteenExclusion
    `UniformCapLeftTailDynamics.PhaseTwentyTwentyFourSixFourteenExclusion.phase24_six_two_third_lower))

private theorem phase24_seven_third_choices
    (z q d e : Nat) (hq : q≤1) (hd : d≤1) (he : e≤1)
    (hsmall : z+q<10) (hquot : e=(2*z+q+d)/10)
    (hcell : (2*z+q+1)%10+4+e=10) :
    (z=2 ∧ q=1) ∨ (z=7 ∧ q=0) := by
  have hk18 : 2*z+q≤18 := by omega
  have hbits : e=0 ∨ e=1 := by omega
  rcases hbits with h0|h1
  · have hk9 : 2*z+q≤9 := by omega
    have hk5 : 2*z+q=5 := by omega
    exact Or.inl ⟨by omega,by omega⟩
  · have hk9 : 9≤2*z+q := by omega
    have hk14 : 2*z+q=14 := by omega
    exact Or.inr ⟨by omega,by omega⟩

theorem phase24_six_nine_ten_sources
    (C E R : List Nat) (hC : bounded C) (hE : bounded E)
    (hChead : C.headD 0=6) (hCtail : exitCarry C.tail.reverse 1=0)
    (hEword : E=aligned C 1 1)
    (h24 : phase24Prefix E=(5::9::10::R)++[4]) :
    E=aligned C 1 1 ∧ phase24Prefix E=(5::9::10::R)++[4] ∧
      ∃ y z J, C=6::y::z::J ∧ bounded J ∧
        ((y=2 ∧ exitCarry (z::J).reverse 1=1 ∧ 12≤z) ∨
         (y=7 ∧ ((z=2 ∧ exitCarry J.reverse 1=1) ∨
                 (z=7 ∧ exitCarry J.reverse 1=0)))) := by
  have hElen : E.length=C.length := by
    rw [hEword]
    exact aligned_length C 1 1
  have h24len := congrArg List.length h24
  change (paddedScan E 0 0 (1+exitCarry E.reverse 0) 2).length=
    ((5::9::10::R)++[4]).length at h24len
  rw [padded_scan_length] at h24len
  simp only [List.length_append,List.length_cons,List.length_nil] at h24len
  have hClen : 3≤C.length := by omega
  obtain ⟨y,z,J,hCshape⟩ : ∃ y z J, C=6::y::z::J := by
    cases C with
    | nil =>
      simp only [List.length_nil] at hClen
      omega
    | cons c U =>
      have hc : c=6 := by simpa only [List.headD_cons] using hChead
      subst c
      cases U with
      | nil =>
        simp only [List.length_cons,List.length_nil] at hClen
        omega
      | cons y U =>
        cases U with
        | nil =>
          simp only [List.length_cons,List.length_nil] at hClen
          omega
        | cons z J => exact ⟨y,z,J,rfl⟩
  subst C
  change exitCarry (y::z::J).reverse 1=0 at hCtail
  have hU : bounded (z::J) := by
    intro x hx
    exact hC x (List.mem_cons_of_mem 6 (List.mem_cons_of_mem y hx))
  have hJ : bounded J := fun x hx => hU x (List.mem_cons_of_mem z hx)
  let c := exitCarry (z::J).reverse 1
  have hc : c≤1 := exit_bound (z::J).reverse 1 (by decide)
    (fun x hx => hU x (List.mem_reverse.mp hx))
  have hsmall : y+c<10 := by
    have hq0 : (y+c)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,c] using hCtail
    omega
  have hym : y%10=y := Nat.mod_eq_of_lt (by omega)
  have hymc : (y+c)%10=y+c := Nat.mod_eq_of_lt hsmall
  have hyq : y/10=0 := Nat.div_eq_of_lt (by omega)
  let r := 2*y+c
  let K := aligned (z::J) 0 1
  have hEshape : E=13::r::K := by
    rw [hEword,aligned_cons,hCtail]
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
    rw [aligned_cons]
    change 13::(y%10+(y+c)%10)::aligned (z::J) (y/10) 1=13::r::K
    rw [hym,hymc,hyq]
    have hr : y+(y+c)=r := by dsimp only [r]; omega
    rw [hr]
    all_goals rfl
  have hr18 : r≤18 := hE r (by
    rw [hEshape]
    exact List.mem_cons_of_mem 13 List.mem_cons_self)
  have hK : bounded K := by
    intro x hx
    apply hE x
    rw [hEshape]
    exact List.mem_cons_of_mem 13 (List.mem_cons_of_mem r hx)
  let e := exitCarry K.reverse 0
  have he : e≤1 := exit_bound K.reverse 0 (by decide)
    (fun x hx => hK x (List.mem_reverse.mp hx))
  have hre : (r+e)/10≤1 := by omega
  have hrK : exitCarry (r::K).reverse 0=(r+e)/10 := by
    simp only [List.reverse_cons,exit_append,exitCarry,e]
  have hEr : exitCarry E.reverse 0=1 := by
    rw [hEshape,List.reverse_cons,exit_append]
    change (13+exitCarry (r::K).reverse 0)/10=1
    rw [hrK]
    all_goals omega
  have h24scan : paddedScan (13::r::K) 0 0 2 2=
      (5::9::10::R)++[4] := by
    change paddedScan E 0 0 (1+exitCarry E.reverse 0) 2=
      (5::9::10::R)++[4] at h24
    rw [hEr,hEshape] at h24
    exact h24
  have h24cells :
      ((r+1)%10+(13+(r+e)/10)%10)::
        paddedScan K ((r+1)/10) 0 ((r+e)%10) 2=9::10::(R++[4]) := by
    have hh := congrArg (fun L : List Nat => L.tail) h24scan
    simpa only [padded_scan_cons,hrK,Nat.reduceAdd,Nat.reduceMod,
      Nat.reduceDiv,List.cons_append,List.tail_cons,e] using hh
  have h9 : (r+1)%10+(13+(r+e)/10)%10=9 := (List.cons.inj h24cells).1
  have hKmap : paddedScan K ((r+1)/10) 0 ((r+e)%10) 2=10::(R++[4]) :=
    (List.cons.inj h24cells).2
  let q := exitCarry J.reverse 1
  have hq : q≤1 := exit_bound J.reverse 1 (by decide)
    (fun x hx => hJ x (List.mem_reverse.mp hx))
  have hzquot : (z+q)/10=c := by
    simp only [c,List.reverse_cons,exit_append,exitCarry,q]
  have hKshape : K=(z%10+(z+q)%10)::aligned J (z/10) 1 := by
    simp only [K,aligned_cons,Nat.add_zero,q]
  have hchoices := six_ten_phase24_second_choices y c r e hc he hsmall rfl h9
  refine ⟨hEword,h24,y,z,J,rfl,hJ,?_⟩
  rcases hchoices with ⟨hy2,hc1,hr5⟩|⟨hy7,hc0,hr14⟩
  · have hrmod : (5+e)%10=5+e := Nat.mod_eq_of_lt (by omega)
    have hthird : (z%10+(z+q)%10)%10+5+e=10 := by
      have hh := congrArg (fun L : List Nat => L.headD 0) hKmap
      simpa only [hr5,hrmod,hKshape,padded_scan_cons,List.headD_cons,
        Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero,Nat.add_assoc] using hh
    have hz1 : (z+q)/10=1 := hzquot.trans hc1
    have hz12 := six_ten_phase24_two_lower z q e hq he hz1 hthird
    exact Or.inl ⟨hy2,hc1,hz12⟩
  · have hz0 : (z+q)/10=0 := hzquot.trans hc0
    have hzsmall : z+q<10 := by omega
    have hzm : z%10=z := Nat.mod_eq_of_lt (by omega)
    have hzqm : (z+q)%10=z+q := Nat.mod_eq_of_lt hzsmall
    have hzdiv : z/10=0 := Nat.div_eq_of_lt (by omega)
    let L := aligned J 0 1
    have hKshape' : K=(2*z+q)::L := by
      rw [hKshape,hzm,hzqm,hzdiv]
      have heq : z+(z+q)=2*z+q := by omega
      rw [heq]
    have hL : bounded L := by
      intro x hx
      apply hK x
      rw [hKshape']
      exact List.mem_cons_of_mem (2*z+q) hx
    let d := exitCarry L.reverse 0
    have hd : d≤1 := exit_bound L.reverse 0 (by decide)
      (fun x hx => hL x (List.mem_reverse.mp hx))
    have heq : e=(2*z+q+d)/10 := by
      simp only [e,hKshape',List.reverse_cons,exit_append,exitCarry,d]
    have hrmod : (14+e)%10=4+e := by omega
    have hthird : (2*z+q+1)%10+4+e=10 := by
      have hh := congrArg (fun X : List Nat => X.headD 0) hKmap
      simpa only [hr14,hrmod,hKshape',padded_scan_cons,List.headD_cons,
        Nat.reduceAdd,Nat.reduceDiv,Nat.add_assoc] using hh
    exact Or.inr ⟨hy7,phase24_seven_third_choices z q d e hq hd he hzsmall heq hthird⟩

#print axioms phase24_seven_third_choices
#print axioms phase24_six_nine_ten_sources
end PhaseTwentyFourSixNineTenSources
end UniformCapLeftTailDynamics
