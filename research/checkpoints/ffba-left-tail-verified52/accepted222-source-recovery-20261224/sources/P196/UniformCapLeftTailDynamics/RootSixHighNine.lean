import P196.UniformCapLeftTailDynamics.ClosingMinimumWidth
import P196.UniformCapLeftTailDynamics.OpeningThirdPhysical
import P196.UniformCapLeftTailDynamics.Phase0ThirdTail
import P196.UniformCapLeftTailDynamics.OpeningFifth
import P196.UniformCapLeftTailDynamics.OpeningSixthProjection
import P196.UniformCapLeftTailDynamics.OpeningCommonObstruction

/-! A necessary actual root-six branch after the common phase-two obstruction.
All rows and prefix exits belong to the same returning family.  The final
length relation is an opening-edge identity, not a shorter returning cap. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open OpeningThirdInternal OpeningSixthInternal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- An actual fourth coefficient nine before the opening triple would
produce the already excluded common phase-two suffix. -/
theorem returning_left_opening_fourth_nine_rejected
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hwidth : 5≤(Q 0).length) (R : List Nat)
    (hs1 : Q 1=R++[9,6,12,8]) : False := by
  have hw := returning_left_constant_width 0 Q h
  have hw1 : 5≤(Q 1).length := by
    rw [hw 1 (by decide)]
    exact hwidth
  have hw2 : 5≤(Q 2).length := by
    rw [hw 2 (by decide)]
    exact hwidth
  have hs3 : Q 1=(R++[9])++[6,12,8] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hs1
  have hk3 := returning_left_opening_third_inlet_one
    Q h (by omega) (R++[9]) hs3
  have hA := h 1 (by decide)
  change Accept (leftFrame (tableFrame 1) 0 4 8)
    (Q 1++[4,4]) (Q 2++[8,8]) at hA
  have hP : bounded R := by
    intro x hx
    apply hA.1 x
    rw [hs1]
    exact List.mem_append_left _ (List.mem_append_left _ hx)
  have hk := exit_bound R (tableFrame 1).lowIn
    (table_shape 1 (by decide)).lowIn hP
  have hkcalc := hk3
  rw [exit_append] at hkcalc
  change (9+exitCarry R (tableFrame 1).lowIn)/10=1 at hkcalc
  have hk1 : exitCarry R (tableFrame 1).lowIn=1 := by omega
  have ht : tail3 (Q 1)=9 ∧ tail2 (Q 1)=6 ∧
      tail1 (Q 1)=12 ∧ tail0 (Q 1)=8 ∧ prefix4 (Q 1)=R := by
    rw [hs1]
    simp [tail3,prefix4,prefix3,tail2,tail1,tail0,
      List.getLastD_eq_getLast?,List.dropLast_append_cons]
  have hf := returning_four_tail 0 Q h hwidth 1 (by decide)
  change FourTailStep false false 4
    (tail4 (Q 1)) (tail3 (Q 1)) (tail2 (Q 1))
    (tail1 (Q 1)) (tail0 (Q 1))
    (exitCarry (prefix5 (Q 1)) (tableFrame 1).lowIn)
    (tail3 (Q 2)) (tail2 (Q 2)) (tail1 (Q 2)) (tail0 (Q 2)) at hf
  rw [ht.1,ht.2.1,ht.2.2.1,ht.2.2.2.1] at hf
  have hv2 := hf.2.2.2.2
  change tail3 (Q 2)=
    (9+(tail4 (Q 1)+exitCarry (prefix5 (Q 1)) (tableFrame 1).lowIn)/10)%10+9 at hv2
  rw [←prefix4_exit (Q 1) hw1 (tableFrame 1).lowIn,
    ht.2.2.2.2,hk1] at hv2
  change tail3 (Q 2)=9 at hv2
  have htriple := returning_phase1_triple Q h (by omega) (R++[9]) 6 hs3
  dsimp only at htriple
  rw [hk3] at htriple
  change tail2 (Q 2)=14 ∧ tail1 (Q 2)=4 ∧ tail0 (Q 2)=17 at htriple
  have hs2 := split_five (Q 2) hw2
  rw [hv2,htriple.1,htriple.2.1,htriple.2.2] at hs2
  exact returning_phase2_common_rejected Q h (prefix5 (Q 2)) (tail4 (Q 2)) hs2

/-- Root suffix [6,6,2] requires the actual fifth coefficient nine with
incoming carry one.  The next actual fourth coefficient is ten, and its
preceding prefix is one cell longer than the source prefix displayed here. -/
theorem returning_left_root_six_high_nine
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 : List Nat) (hs0 : Q 0=P0++[6,6,2]) :
    ∃ P R : List Nat,
      Q 0=P++[9,0,6,6,2] ∧
      exitCarry P (tableFrame 0).lowIn=1 ∧
      Q 1=R++[10,6,12,8] ∧ R.length=P.length+1 := by
  obtain ⟨R0,hs1⟩ := returning_left_root662_opens6128 Q h P0 hs0
  have hw7 := returning_left_closing_width_ge_seven Q h P0 R0 hs0 hs1
  have hw5 : 5≤(Q 0).length := by omega
  have hw := returning_left_constant_width 0 Q h
  have hw1 : 5≤(Q 1).length := by
    rw [hw 1 (by decide)]
    exact hw5
  have ht0 := opening_append_tails P0 6 6 2
  have ht1 := opening_append_tails R0 6 12 8
  have hw0 : tail2 (Q 0)=6 := by rw [hs0]; exact ht0.2.1
  have hz0 : tail1 (Q 0)=6 := by rw [hs0]; exact ht0.2.2.1
  have hx0 : tail0 (Q 0)=2 := by rw [hs0]; exact ht0.2.2.2
  have hw1third : tail2 (Q 1)=6 := by rw [hs1]; exact ht1.2.1
  have hz1 : tail1 (Q 1)=12 := by rw [hs1]; exact ht1.2.2.1
  have hx1 : tail0 (Q 1)=8 := by rw [hs1]; exact ht1.2.2.2
  have hs04 := split_four (Q 0) (by omega)
  rw [hw0,hz0,hx0] at hs04
  have hA0 := h 0 (by decide)
  change Accept (leftFrame (tableFrame 0) 0 2 4)
    (Q 0++[2,2]) (Q 1++[4,4]) at hA0
  have hzero : tail3 (Q 0)=0 := by
    apply phase0_fourth_zero (prefix4 (Q 0)) R0 (tail3 (Q 0))
    rw [hs04,hs1] at hA0
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hA0
  have hs05 := split_five (Q 0) hw5
  rw [hzero,hw0,hz0,hx0] at hs05
  have hn := returning_left_opening_fifth_domain
    Q h (prefix5 (Q 0)) R0 (tail4 (Q 0)) hs05 hs1
  have hs14 := split_four (Q 1) (by omega)
  rw [hw1third,hz1,hx1] at hs14
  have hnot9 : tail3 (Q 1)≠9 := by
    intro he
    have hs := hs14
    rw [he] at hs
    exact returning_left_opening_fourth_nine_rejected
      Q h hw5 (prefix4 (Q 1)) hs
  have hf := returning_four_tail 0 Q h hw5 0 (by decide)
  change FourTailStep true false 2
    (tail4 (Q 0)) (tail3 (Q 0)) (tail2 (Q 0))
    (tail1 (Q 0)) (tail0 (Q 0))
    (exitCarry (prefix5 (Q 0)) (tableFrame 0).lowIn)
    (tail3 (Q 1)) (tail2 (Q 1)) (tail1 (Q 1)) (tail0 (Q 1)) at hf
  rw [hzero,hw0,hz0,hx0] at hf
  have hnB := hf.1
  have ha := hf.2.1
  have hfour := hf.2.2.2.2
  change tail3 (Q 1)=
    (0+(tail4 (Q 0)+exitCarry (prefix5 (Q 0)) (tableFrame 0).lowIn)/10)%10+
      tail4 (Q 0)%10 at hfour
  have hn9 : tail4 (Q 0)=9 := by
    rcases hn with he | he
    · exact he
    · rw [he] at hfour
      have hv : tail3 (Q 1)=9 := by omega
      exact False.elim (hnot9 hv)
  have ha1 : exitCarry (prefix5 (Q 0)) (tableFrame 0).lowIn=1 := by
    rw [hn9] at hfour
    omega
  have hv10 : tail3 (Q 1)=10 := by
    rw [hn9,ha1] at hfour
    exact hfour
  rw [hn9] at hs05
  rw [hv10] at hs14
  have hlen := hw 1 (by decide)
  rw [hs05,hs14] at hlen
  simp only [List.length_append,List.length_cons,List.length_nil] at hlen
  exact ⟨prefix5 (Q 0),prefix4 (Q 1),hs05,ha1,hs14,by omega⟩

theorem checked_left_root_six_high_nine
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (P0 : List Nat) (hs0 : rowFn rows 0=P0++[6,6,2]) :
    ∃ P R : List Nat,
      rowFn rows 0=P++[9,0,6,6,2] ∧
      exitCarry P (tableFrame 0).lowIn=1 ∧
      rowFn rows 1=R++[10,6,12,8] ∧ R.length=P.length+1 := by
  exact returning_left_root_six_high_nine (rowFn rows)
    (returning_left_of_checked 0 rows h) P0 hs0

#print axioms returning_left_opening_fourth_nine_rejected
#print axioms returning_left_root_six_high_nine
#print axioms checked_left_root_six_high_nine
end UniformCapLeftTailDynamics
