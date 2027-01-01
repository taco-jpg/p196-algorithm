import P196.Boundaries.UniformCaps.UniformCapGluing.Core

/-! The moving closing frame exposes a third output with only three true
source cap cells. The arbitrary prefix may be empty; no fourth source
cell or independently selected inlet is introduced. Full Accept retains
the physical head, both guards, and both attached uniform collar cells. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Exact moving third output on the actual closing frame. This displayed
source has three free cap cells even when P=[]; the earlier prefix inlet
is its actual forward exit with the physical low inlet1. -/
theorem phase227_moving_third_tail (P Z : List Nat)
    (w z x t z' x' : Nat)
    (h : Accept (leftFrame (tableFrame 75) 1 1 2)
      (P++[w,z,x,10,10]) (Z++[t,z',x',2,2])) :
    t=(z+(w+exitCarry P 1)/10)%10+(z+(x+1)/10)%10 := by
  have hp : bounded P := by
    intro y hy
    exact h.1 y (List.mem_append_left _ hy)
  have hwB : w≤18 := h.1 w (by simp)
  have hzB : z≤18 := h.1 z (by simp)
  have hxB : x≤18 := h.1 x (by simp)
  let a := exitCarry P 1
  let b := (w+a)/10
  let c := (z+b)/10
  let e := (x+c)/10
  have ha : a≤1 := exit_bound P 1 (by decide) hp
  have hb : b≤1 := by dsimp [b]; omega
  have hc : c≤1 := by dsimp [c]; omega
  have he : e≤1 := by dsimp [e]; omega
  have hreset : (10+e)/10=1 := by omega
  have hlo : (digits (P++[w,z,x,10,10]) 1).reverse =
      1::((10+e)%10)::((x+c)%10)::((z+b)%10)::((w+a)%10)::
        (digits P 1).reverse := by
    rw [digits_append]
    change (digits P 1 ++ [(w+a)%10,(z+b)%10,(x+c)%10,
      (10+e)%10,(10+(10+e)/10)%10]).reverse = _
    rw [hreset]
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,List.cons_append,List.append_nil]
  have hhi : digits (P++[w,z,x,10,10]).reverse 1 =
      1::1::((x+1)%10)::((z+(x+1)/10)%10)::
        ((w+(z+(x+1)/10)/10)%10)::
        digits P.reverse ((w+(z+(x+1)/10)/10)/10) := by
    simp [List.reverse_append,digits]
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.singleton_append,List.cons_append] at hhi
  have hl : (tableFrame 75).lowIn=1 := rfl
  have hH0 : (tableFrame 75).highLeft0=[] := rfl
  have hH1 : (tableFrame 75).highLeft1=[] := rfl
  have hR : (tableFrame 75).highRight0.length=1 := rfl
  have hTL : (tableFrame 75).targetLeft=[13] := rfl
  have hTR : (tableFrame 75).targetRight=[] := rfl
  have hwin : window (P++[w,z,x,10,10]) 1 1 [1] [] [1] =
      [13]++(Z++[t,z',x',2,2]) := by
    simpa only [frameWindow,leftFrame,hl,hH0,hH1,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,List.append_nil]
      using h.2.2.1
  have hh := congrArg (fun A : List Nat => A.reverse.take 5) hwin
  dsimp only at hh
  unfold window at hh
  rw [List.reverse_zipWith (by simp [digits_length])] at hh
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.reverse_reverse,List.singleton_append,List.append_nil,List.cons_append,
    hlo,hhi,List.take_succ_cons,List.take_zero,List.zipWith_cons_cons,
    List.cons.injEq] at hh
  exact hh.2.2.2.2.1.symm

/-- The actual minimal free width-three case of the same statement.
Its inlet is the physical1, not a default fourth coefficient or free bit. -/
theorem phase227_moving_third_width_three (w z x t z' x' : Nat)
    (h : Accept (leftFrame (tableFrame 75) 1 1 2)
      [w,z,x,10,10] [t,z',x',2,2]) :
    t=(z+(w+1)/10)%10+(z+(x+1)/10)%10 := by
  have hh := phase227_moving_third_tail [] [] w z x t z' x'
    (by simpa only [List.nil_append] using h)
  simpa only [exitCarry] using hh

#print axioms phase227_moving_third_tail
#print axioms phase227_moving_third_width_three
end UniformCapLeftTailDynamics
