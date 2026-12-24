import Lean.PrivateName
import P196.UniformCapLeftTailDynamics.RootEightFifthDomain
import P196.UniformCapLeftTailDynamics.RootEightClosingFifth

/-! The opening fourth-column equations retain the actual root fifth
and the actual inlets of rows one and two. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples OpeningSixthInternal OpeningThirdInternal
open RootEightOpeningArithmetic

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

/-- Reuse the two accepted numeric helpers from the exact imported domain proof. -/
macro "existingRootEightFifthDoubleBelowTen" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightFifthDomain
    `UniformCapLeftTailDynamics.fifth_double_below_ten))

macro "existingRootEightFifthOneDigitShift" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightFifthDomain
    `UniformCapLeftTailDynamics.fifth_one_digit_shift))

structure RootEightOpeningFourthData (Q : Nat → List Nat) : Prop where
  root_bound : tail4 (Q 0)≤8
  first_fourth : tail3 (Q 1)=tail4 (Q 0)
  pair : FourthPair (tail4 (Q 0))
    (exitCarry (prefix4 (Q 1)) (tableFrame 1).lowIn)
  second_fourth : tail3 (Q 2)=2*tail4 (Q 0)+
    exitCarry (prefix4 (Q 1)) (tableFrame 1).lowIn
  second_inlet_bound : exitCarry (prefix4 (Q 2)) (tableFrame 2).lowIn≤1
  third_third : tail2 (Q 3)=7+
    (tail3 (Q 2)+exitCarry (prefix4 (Q 2)) (tableFrame 2).lowIn)/10+
    (tail3 (Q 2)+1)%10

theorem returning_left_root_eight_opening_fourth_data
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 : List Nat) (hroot : Q 0=P0++[8,6,2]) :
    RootEightOpeningFourthData Q := by
  have hshape := returning_left_root_eight_shape Q h P0 hroot
  have hwidth := hshape.1
  obtain ⟨P,R,_,h0,h1⟩ := hshape.2
  have hv0 : tail3 (Q 0)=0 := by
    rw [h0]
    simp [tail3,prefix3,List.dropLast_append_cons]
  have ht0 := opening_append_tails P0 8 6 2
  have hw0 : tail2 (Q 0)=8 := by rw [hroot]; exact ht0.2.1
  have hz0 : tail1 (Q 0)=6 := by rw [hroot]; exact ht0.2.2.1
  have hx0 : tail0 (Q 0)=2 := by rw [hroot]; exact ht0.2.2.2
  have hn := returning_left_root_eight_fifth_le_eight Q h P0 hroot
  have hf0 := returning_four_tail 0 Q h hwidth 0 (by decide)
  change FourTailStep true false 2 (tail4 (Q 0)) (tail3 (Q 0))
    (tail2 (Q 0)) (tail1 (Q 0)) (tail0 (Q 0))
    (exitCarry (prefix5 (Q 0)) (tableFrame 0).lowIn)
    (tail3 (Q 1)) (tail2 (Q 1)) (tail1 (Q 1)) (tail0 (Q 1)) at hf0
  rw [hv0,hw0,hz0,hx0] at hf0
  dsimp only [FourTailStep] at hf0
  rcases hf0 with ⟨_,ha0,_,_,hv1eq⟩
  change tail3 (Q 1)=
    (0+(tail4 (Q 0)+exitCarry (prefix5 (Q 0)) (tableFrame 0).lowIn)/10)%10+
    tail4 (Q 0)%10 at hv1eq
  have hquot0 :
      (tail4 (Q 0)+exitCarry (prefix5 (Q 0)) (tableFrame 0).lowIn)/10=0 := by
    omega
  rw [hquot0] at hv1eq
  simp only [Nat.zero_add,Nat.zero_mod] at hv1eq
  change tail3 (Q 1)=tail4 (Q 0)%10 at hv1eq
  have hv1 : tail3 (Q 1)=tail4 (Q 0) := by omega
  have hpair := returning_left_root_eight_opening_fourth_pair Q h P0 hroot
  rw [hv1] at hpair
  have ht1 := opening_append_tails R 8 14 8
  have hw1 : tail2 (Q 1)=8 := by rw [h1]; exact ht1.2.1
  have hz1 : tail1 (Q 1)=14 := by rw [h1]; exact ht1.2.2.1
  have hx1 : tail0 (Q 1)=8 := by rw [h1]; exact ht1.2.2.2
  obtain ⟨_,hw2,hz2,hx2,_,_,_,_,_,_⟩ :=
    returning_left_root_eight_opening_seed Q h P0 hroot
  have hQ1 : 5≤(Q 1).length := by
    rw [returning_left_constant_width 0 Q h 1 (by decide)]
    exact hwidth
  have hf1 := returning_four_tail 0 Q h hwidth 1 (by decide)
  change FourTailStep false false 4 (tail4 (Q 1)) (tail3 (Q 1))
    (tail2 (Q 1)) (tail1 (Q 1)) (tail0 (Q 1))
    (exitCarry (prefix5 (Q 1)) (tableFrame 1).lowIn)
    (tail3 (Q 2)) (tail2 (Q 2)) (tail1 (Q 2)) (tail0 (Q 2)) at hf1
  rw [hw1,hz1,hx1,hw2,hz2,hx2] at hf1
  dsimp only [FourTailStep] at hf1
  rcases hf1 with ⟨_,_,_,htail1,hv2eq⟩
  rw [←prefix4_exit (Q 1) hQ1 (tableFrame 1).lowIn] at htail1 hv2eq
  have hb1 := htail1.2.1
  change tail3 (Q 2)=
    (tail3 (Q 1)+exitCarry (prefix4 (Q 1)) (tableFrame 1).lowIn)%10+
    tail3 (Q 1)%10 at hv2eq
  rw [hv1] at hv2eq
  have hv2 : tail3 (Q 2)=2*tail4 (Q 0)+
      exitCarry (prefix4 (Q 1)) (tableFrame 1).lowIn :=
    existingRootEightFifthDoubleBelowTen _ _ _
      (Nat.div_eq_of_lt (Nat.lt_of_le_of_lt
        (Nat.add_le_add hn hb1) (by decide : 8+1<10))) hv2eq
  have ht2 := returning_three_tail 0 Q h hwidth 2 (by decide)
  change ThreeTailStep true false 8 (tail3 (Q 2))
    (tail2 (Q 2)) (tail1 (Q 2)) (tail0 (Q 2))
    (exitCarry (prefix4 (Q 2)) (tableFrame 2).lowIn)
    (tail2 (Q 3)) (tail1 (Q 3)) (tail0 (Q 3)) at ht2
  rw [hw2,hz2,hx2] at ht2
  dsimp only [ThreeTailStep] at ht2
  rcases ht2 with ⟨hv2bound,hb2,_,_,hw3eq⟩
  change tail2 (Q 3)=
    (17+(tail3 (Q 2)+exitCarry (prefix4 (Q 2)) (tableFrame 2).lowIn)/10)%10+
    (tail3 (Q 2)+1)%10 at hw3eq
  have hquot2 :
      (tail3 (Q 2)+exitCarry (prefix4 (Q 2)) (tableFrame 2).lowIn)/10≤1 := by
    omega
  have hw3 : tail2 (Q 3)=7+
      (tail3 (Q 2)+exitCarry (prefix4 (Q 2)) (tableFrame 2).lowIn)/10+
      (tail3 (Q 2)+1)%10 := by
    rw [existingRootEightFifthOneDigitShift 17 _ (by decide) (by decide) hquot2] at hw3eq
    exact hw3eq
  exact ⟨hn,hv1,hpair,hv2,hb2,hw3⟩

#print axioms returning_left_root_eight_opening_fourth_data
end UniformCapLeftTailDynamics
