import Lean
import P196.W20ScalarT240.Terminal0OneLargeFourthRefinedAlgebra
import P196.W20ScalarT240.Terminal0OneLargeFourthActual
import P196.W20ScalarT240.Terminal5NineLargeActual
import P196.W20ScalarT240.WidthFour

namespace W20ScalarT240.Terminal0OneLargeFourthRefined
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary
open PrefixNextBaseTransport ColumnNormalization Terminal0OneLargeFourth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

elab "p196BaseOneRefinedEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal5NineLargeActual
    `W20ScalarT240.Terminal5NineLarge.actual_edge)
private abbrev actual_edge := p196BaseOneRefinedEdge

private theorem extend_three (q : List Nat) (a b c : Nat)
    (hp : q.take 3=[a,b,c]) (hl : 4≤q.length) :
    q.take 4=[a,b,c,q.getD 3 0] := by
  cases q with
  | nil => simp at hl
  | cons x xs =>
    cases xs with
    | nil => simp at hl
    | cons y ys =>
      cases ys with
      | nil => simp at hl
      | cons z zs =>
        cases zs with
        | nil => simp at hl
        | cons w ws => simp_all

/-- This generic obstruction has no extra width or carry premise.
The phase4 fourth coefficient and cut4 are taken from the same actual edge. -/
theorem caps_phase4_seven_small_third_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (x : Nat) (hx : x=2 ∨ x=11)
    (entry : (Q rows base 4).take 3=[0,7,x]) : False := by
  have hw4 := caps_width_four width rows hc
  have ports := edge_ports width (base+4) _ _
    (actual_edge width rows hc (base+4) (by omega))
  let u := (Q rows base 4).getD 3 0
  have raw4 : (Q rows base 4).take 4=[0,7,x,u] :=
    extend_three _ 0 7 x entry (by rw [ports.1]; exact hw4)
  have ub : u≤18 := ports.2.2.1 u
    (List.mem_of_mem_take (by rw [raw4]; simp))
  obtain ⟨k,kcut,out4⟩ := caps_forward_prefix width rows hc base hb
    4 (by decide) 4 (by decide) hw4 3 (by decide)
  change k.val=highCarryAt (Q rows base 4) (scalarCarry (base+4)) 4 at kcut
  change (Q rows base 5).take 3=
    (step 4 ((Q rows base 4).take 4) k.val).take 3 at out4
  have kb : k.val≤1 := Nat.le_of_lt_succ k.isLt
  rcases hx with rfl | rfl
  · have q5 : (Q rows base 5).take 3=[7,9,u%10+2+(u+k.val)/10] := by
      simpa only [raw4,image_two u k.val ub kb] using out4
    have upper := third_upper_two u k.val ub kb
    have domain := Terminal5NineLarge.caps_phase5_nine_third_profile
      width rows hc base hb (by omega) _ q5
    omega
  · have q5 : (Q rows base 5).take 3=[7,9,(u+1)%10+1+(u+k.val)/10] := by
      simpa only [raw4,image_eleven u k.val ub kb] using out4
    have upper := third_upper_eleven u k.val ub kb
    have domain := Terminal5NineLarge.caps_phase5_nine_third_profile
      width rows hc base hb (by omega) _ q5
    omega

/-- The entire six-port predecessor is retained. Only its two phase5
second9 arms are removed by the generic phase4 next-column obstruction. -/
structure RefinedProfile (width : Nat) (rows : List (List Nat)) (base n : Nat)
    (e a b c d : Fin 2) : Prop where
  prior : Terminal0OneLargeFourth.ActualProfile width rows base n e a b c d
  phase4_not_two : third4 n a.val c.val≠2
  phase4_not_eleven : third4 n a.val c.val≠11
  selected : RefinedSelected n a.val c.val (second5 n a.val c.val d.val)
  phase1_cut3_one : highCarryAt (Q rows base 1) (scalarCarry (base+1)) 3=1
  phase5_second_values : second5 n a.val c.val d.val=10 ∨
    second5 n a.val c.val d.val=14

theorem caps_base_one_large_fourth_refined_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (n : Nat) (hn : 12≤n) (hn' : n≤18)
    (entry : (rows.getD base []).take 4=[17,3,1,n]) :
    ∃ e a b c d : Fin 2, RefinedProfile width rows base n e a b c d := by
  obtain ⟨e,a,b,c,d,prior⟩ :=
    caps_base_one_large_fourth_profile width rows hc base hb n hn hn' entry
  have notTwo : third4 n a.val c.val≠2 := by
    intro eq
    have q4 : (Q rows base 4).take 3=[0,7,2] := by
      simpa only [eq] using prior.q4
    exact caps_phase4_seven_small_third_excluded
      width rows hc base hb 2 (Or.inl rfl) q4
  have notEleven : third4 n a.val c.val≠11 := by
    intro eq
    have q4 : (Q rows base 4).take 3=[0,7,11] := by
      simpa only [eq] using prior.q4
    exact caps_phase4_seven_small_third_excluded
      width rows hc base hb 11 (Or.inr rfl) q4
  have selectedPort := refined_selected n a.val c.val
    (second5 n a.val c.val d.val) prior.selected notTwo notEleven
  have carry := refined_carry n a.val c.val
    (second5 n a.val c.val d.val) selectedPort
  have cutOne : highCarryAt (Q rows base 1) (scalarCarry (base+1)) 3=1 := by
    rw [←prior.acut]
    exact carry.1
  exact ⟨e,a,b,c,d,⟨prior,notTwo,notEleven,selectedPort,cutOne,carry.2⟩⟩

theorem caps_base_one_large_fourth_cut_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (n : Nat) (hn : 12≤n) (hn' : n≤18)
    (entry : (rows.getD base []).take 4=[17,3,1,n]) :
    highCarryAt (Q rows base 1) (scalarCarry (base+1)) 3=1 := by
  obtain ⟨e,a,b,c,d,p⟩ :=
    caps_base_one_large_fourth_refined_profile width rows hc base hb n hn hn' entry
  exact p.phase1_cut3_one

theorem caps_next_base_one_large_fourth_refined_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (n : Nat) (hn : 12≤n) (hn' : n≤18)
    (entry : (rows.getD ((base+80)%240) []).take 4=[17,3,1,n]) :
    ∃ e a b c d : Fin 2,
      RefinedProfile width rows ((base+80)%240) n e a b c d := by
  exact caps_base_one_large_fourth_refined_profile width rows hc
    (PrefixNextBaseTransport.nextBase base)
    (PrefixNextBaseTransport.nextBase_allowed base hb) n hn hn' entry

#print axioms caps_phase4_seven_small_third_excluded
#print axioms caps_base_one_large_fourth_refined_profile
#print axioms caps_base_one_large_fourth_cut_one
#print axioms caps_next_base_one_large_fourth_refined_profile
end W20ScalarT240.Terminal0OneLargeFourthRefined
