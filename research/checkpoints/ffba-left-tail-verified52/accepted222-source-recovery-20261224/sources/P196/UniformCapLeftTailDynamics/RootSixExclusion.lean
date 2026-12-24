import P196.UniformCapLeftTailDynamics.RootSixHighNine
import P196.UniformCapLeftTailDynamics.OpeningNineCarry
import P196.UniformCapLeftTailDynamics.OpeningZeroFourthObstruction

/-! Exclude the root [6,6,2] branch of the same original returning family.
The first-edge prefix theorem fixes the actual next inward carry.  The
phase-two zero-fourth obstruction then applies without a shorter return. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open OpeningThirdInternal OpeningSixthInternal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

/-- The explicit root suffix is essential. This theorem does not infer
the root pair [6,2] for an arbitrary returning LEFT cap. -/
theorem returning_left_root_six_rejected
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 : List Nat) (hs0 : Q 0=P0++[6,6,2]) : False := by
  obtain ⟨P,R,hs0',hin0,hs1,_⟩ :=
    returning_left_root_six_high_nine Q h P0 hs0
  have hw : 5≤(Q 0).length := by rw [hs0']; simp
  have hwidth := returning_left_constant_width 0 Q h
  have hw1 : 5≤(Q 1).length := by
    rw [hwidth 1 (by decide)]
    exact hw
  have hw2 : 5≤(Q 2).length := by
    rw [hwidth 2 (by decide)]
    exact hw
  have hs3 : Q 1=(R++[10])++[6,12,8] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hs1
  have hz := returning_left_opening_nine_high_inlet_forces_zero
    Q h P (R++[10]) hs0' hs3 hin0
  have hzero : exitCarry R (tableFrame 1).lowIn=0 := by
    simpa [List.dropLast_append_cons] using hz
  have hin1 : exitCarry (R++[10]) (tableFrame 1).lowIn=1 := by
    rw [exit_append]
    change (10+exitCarry R (tableFrame 1).lowIn)/10=1
    rw [hzero]
  have htriple := returning_phase1_triple Q h (by omega) (R++[10]) 6 hs3
  dsimp only at htriple
  rw [hin1] at htriple
  change tail2 (Q 2)=14 ∧ tail1 (Q 2)=4 ∧ tail0 (Q 2)=17 at htriple
  have ht : tail3 (Q 1)=10 ∧ tail2 (Q 1)=6 ∧
      tail1 (Q 1)=12 ∧ tail0 (Q 1)=8 ∧ prefix4 (Q 1)=R := by
    rw [hs1]
    simp [tail3,prefix4,prefix3,tail2,tail1,tail0,
      List.getLastD_eq_getLast?,List.dropLast_append_cons]
  have hf := returning_four_tail 0 Q h hw 1 (by decide)
  change FourTailStep false false 4
    (tail4 (Q 1)) (tail3 (Q 1)) (tail2 (Q 1))
    (tail1 (Q 1)) (tail0 (Q 1))
    (exitCarry (prefix5 (Q 1)) (tableFrame 1).lowIn)
    (tail3 (Q 2)) (tail2 (Q 2)) (tail1 (Q 2)) (tail0 (Q 2)) at hf
  rw [ht.1,ht.2.1,ht.2.2.1,ht.2.2.2.1] at hf
  have hv2 := hf.2.2.2.2
  change tail3 (Q 2)=
    (10+(tail4 (Q 1)+exitCarry (prefix5 (Q 1)) (tableFrame 1).lowIn)/10)%10+0 at hv2
  rw [←prefix4_exit (Q 1) hw1 (tableFrame 1).lowIn,
    ht.2.2.2.2,hzero] at hv2
  change tail3 (Q 2)=0 at hv2
  have hs2 := split_five (Q 2) hw2
  rw [hv2,htriple.1,htriple.2.1,htriple.2.2] at hs2
  exact returning_phase2_zero_fourth_rejected Q h
    (prefix5 (Q 2)) (tail4 (Q 2)) hs2

theorem checked_left_root_six_rejected
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (P0 : List Nat) (hs0 : rowFn rows 0=P0++[6,6,2]) : False := by
  exact returning_left_root_six_rejected (rowFn rows)
    (returning_left_of_checked 0 rows h) P0 hs0

#print axioms returning_left_root_six_rejected
#print axioms checked_left_root_six_rejected
end UniformCapLeftTailDynamics
