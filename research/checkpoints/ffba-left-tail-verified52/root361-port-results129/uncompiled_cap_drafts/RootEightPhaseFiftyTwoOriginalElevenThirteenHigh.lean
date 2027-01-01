import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The exact zero-port state-eight branch of the original C11 phase52 map.
This source is pending native verification. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFiftyTwoOriginalElevenThirteenHigh

private theorem high_fifteen_scalar (x r q y : Nat)
    (hx : 7≤x) (hx9 : x≤9) (hr : r≤1) (hq : q≤1)
    (hport : (x+r)/10=0) (hbad : ¬(x=7 ∧ r=0))
    (hhead : (2*x+r+1)%10+(8+(2*x+r+q)/10)=y) : 15≤y := by
  have hxc : x=7 ∨ x=8 ∨ x=9 := by omega
  have hrc : r=0 ∨ r=1 := by omega
  have hqc : q=0 ∨ q=1 := by omega
  rcases hxc with rfl|rfl|rfl <;>
    rcases hrc with rfl|rfl <;>
    rcases hqc with rfl|rfl <;>
    simp only [Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      at hport hbad hhead <;> omega

theorem zero_port_state_eight_to_high_fifteen
    (X Y : List Nat)
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 1))
    (hr : exitCarry X.reverse 1=0)
    (hf : exitCarry X 0=1)
    (hstate : Terminal16State (X++[16,16]) 8)
    (hmap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned X 0 1)
      1 1 (8+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 0 1).reverse 1) 4=
          Y++[10]) :
    15≤Y.headD 0 := by
  have hXne : X≠[] := by
    intro hz
    have hh : (0:Nat)=1 := by simpa only [hz,exitCarry] using hf
    omega
  have hYne : Y≠[] := by
    intro hz
    have hl := congrArg List.length hmap
    rw [padded_scan_length,
      PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at hl
    simp only [hz,List.length_append,List.length_cons,List.length_nil] at hl
    exact hXne (List.length_eq_zero.mp (by omega))
  obtain ⟨x,U,hXword⟩ := List.exists_cons_of_ne_nil hXne
  obtain ⟨y,V,hYword⟩ := List.exists_cons_of_ne_nil hYne
  have hU : bounded U := by
    intro a ha
    apply hX a
    rw [hXword]
    exact List.mem_cons_of_mem x ha
  let r := exitCarry U.reverse 1
  have hR : r≤1 := exit_bound U.reverse 1 (by decide)
    (fun a ha => hU a (List.mem_reverse.mp ha))
  have hPort : (x+r)/10=0 := by
    simpa only [hXword,List.reverse_cons,exit_append,exitCarry,r] using hr
  have hx9 : x≤9 := by omega
  have hx7 : 7≤x := by
    have hh := (terminal16_head_bounds (X++[16,16]) 8 hstate).1
    simp only [hXword,List.cons_append,List.headD_cons] at hh
    omega
  have hBad : ¬(x=7 ∧ r=0) := by
    intro hh
    have hS : Terminal16State ((8-1)::(U++[16,16])) 8 := by
      simpa only [hXword,hh.1,List.cons_append,Nat.reduceSub] using hstate
    have hUr : exitCarry (U++[16,16]).reverse 1=0 := by
      have h0 : exitCarry U.reverse 1=0 := hh.2
      simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.cons_append,exit_append,exitCarry,
        Nat.reduceAdd,Nat.reduceDiv] using h0
    exact terminal16_deficit_reverse_zero_impossible (U++[16,16]) 8
      (by decide) hS hUr
  have hxLt : x<10 := by omega
  have hsumLt : x+r<10 := by omega
  have hdiv : x/10=0 := Nat.div_eq_of_lt hxLt
  have hcoeff : x%10+(x+r)%10=2*x+r := by
    rw [Nat.mod_eq_of_lt hxLt,Nat.mod_eq_of_lt hsumLt]
    omega
  let J := N152CarrySeparation.NeutralRunInverse.aligned U 0 1
  have hImageWord :
      N152CarrySeparation.NeutralRunInverse.aligned X 0 1=(2*x+r)::J := by
    rw [hXword,aligned_cons]
    change (x%10+(x+r)%10)::
      N152CarrySeparation.NeutralRunInverse.aligned U (x/10) 1=(2*x+r)::J
    rw [hcoeff,hdiv]
  have hJ : bounded J := by
    intro a ha
    apply hImage a
    rw [hImageWord]
    exact List.mem_cons_of_mem (2*x+r) ha
  let q := exitCarry J.reverse 1
  have hQ : q≤1 := exit_bound J.reverse 1 (by decide)
    (fun a ha => hJ a (List.mem_reverse.mp ha))
  have hHead : (2*x+r+1)%10+(8+(2*x+r+q)/10)=y := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hmap
    simpa only [hImageWord,padded_scan_cons,hYword,List.cons_append,
      List.headD_cons,List.reverse_cons,exit_append,exitCarry,q] using hh
  have hy := high_fifteen_scalar x r q y hx7 hx9 hR hQ hPort hBad hHead
  simpa only [hYword,List.headD_cons] using hy

#print axioms zero_port_state_eight_to_high_fifteen
end PhaseFiftyTwoOriginalElevenThirteenHigh
end UniformCapLeftTailDynamics
