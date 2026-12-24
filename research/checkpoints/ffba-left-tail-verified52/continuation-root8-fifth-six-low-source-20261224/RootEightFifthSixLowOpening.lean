import P196.UniformCapLeftTailDynamics.RootEightOpeningBranches
import P196.UniformCapLeftTailDynamics.RootEightMinimumWidth
import P196.UniformCapLeftTailDynamics.RootEightFifthOneEdges
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiveGeneric
import P196.UniformCapLeftTailDynamics.RootEightFifthSixLowArithmetic

/-! The actual fifth-six branch with row-one prefix4 exit zero.
Every fifth, sixth, prefix inlet and later coefficient belongs to the SAME Q. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples OpeningSixthInternal OpeningThirdInternal
open RootEightOpeningBranches

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem returning_left_root_eight_fifth_six_low_opening
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 : List Nat) (hroot : Q 0=P0++[8,6,2])
    (hsix : tail4 (Q 0)=6)
    (hlow : exitCarry (prefix4 (Q 1)) (tableFrame 1).lowIn=0) :
    tail4 (Q 1)=9 ∧
    exitCarry (prefix5 (Q 1)) (tableFrame 1).lowIn=0 ∧
    tail4 (Q 2)=18 ∧ tail3 (Q 3)=12 ∧
    tail3 (Q 4)=5+exitCarry (prefix4 (Q 3)) (tableFrame 3).lowIn ∧
    ((prefix5 (Q 0)).getLastD 0=3 ∨ (prefix5 (Q 0)).getLastD 0=12) := by
  have hshape := returning_left_root_eight_shape Q h P0 hroot
  have hwidth := hshape.1
  have hwidth6 := returning_left_root_eight_width_ge_six Q h P0 hroot
  obtain ⟨P,R,_,hrow0,hrow1⟩ := hshape.2
  have hd := returning_left_root_eight_opening_fourth_data Q h P0 hroot
  have hb := returning_left_root_eight_opening_branches Q h P0 hroot
  rw [hsix,hlow] at hb
  have hfields :
      exitCarry (prefix3 (Q 3)) (tableFrame 3).lowIn=1 ∧
      tail2 (Q 4)=4 ∧ tail1 (Q 5)=9 := by
    simpa [Branch,Prod.mk.injEq] using hb
  have hb1 := hlow
  have hk3 := hfields.1
  have hv0 : tail3 (Q 0)=0 := by
    rw [hrow0]
    simp [tail3,prefix3,List.dropLast_append_cons]
  have ht0 := opening_append_tails P0 8 6 2
  have hw0 : tail2 (Q 0)=8 := by rw [hroot]; exact ht0.2.1
  have hz0 : tail1 (Q 0)=6 := by rw [hroot]; exact ht0.2.2.1
  have hx0 : tail0 (Q 0)=2 := by rw [hroot]; exact ht0.2.2.2
  have hv1 : tail3 (Q 1)=6 := by rw [hd.first_fourth,hsix]
  have ht1 := opening_append_tails R 8 14 8
  have hw1 : tail2 (Q 1)=8 := by rw [hrow1]; exact ht1.2.1
  have hz1 : tail1 (Q 1)=14 := by rw [hrow1]; exact ht1.2.2.1
  have hx1 : tail0 (Q 1)=8 := by rw [hrow1]; exact ht1.2.2.2
  have hQ1 : 5≤(Q 1).length := by
    rw [returning_left_constant_width 0 Q h 1 (by decide)]
    exact hwidth
  have hQ2 : 5≤(Q 2).length := by
    rw [returning_left_constant_width 0 Q h 2 (by decide)]
    exact hwidth
  have hQ3 : 4≤(Q 3).length := by
    rw [returning_left_constant_width 0 Q h 3 (by decide)]
    omega
  have hs0 := split_five (Q 0) hwidth
  rw [hsix,hv0,hw0,hz0,hx0] at hs0
  have hp5 : prefix5 (Q 0)≠[] := by
    intro he
    have hl := congrArg List.length he
    simp only [prefix5,prefix4,prefix3,List.length_dropLast,List.length_nil] at hl
    omega
  have hsplit := opening_split_last (prefix5 (Q 0)) hp5
  let A := (prefix5 (Q 0)).dropLast
  let m := (prefix5 (Q 0)).getLastD 0
  have hrow6 : Q 0=A++[m,6,0,8,6,2] := by
    rw [hsplit] at hs0
    simpa only [A,m,List.append_assoc,List.cons_append,List.nil_append] using hs0
  have hs1 := split_five (Q 1) hQ1
  rw [hv1,hw1,hz1,hx1] at hs1
  have hs2 := split_five (Q 2) hQ2
  have h0 := h 0 (by decide)
  change Accept (leftFrame (tableFrame 0) 0 2 4)
    (Q 0++[2,2]) (Q 1++[4,4]) at h0
  rw [hrow6,hs1] at h0
  have hn1 := phase0_root_eight_fifth_from_sixth
    A (prefix5 (Q 1)) m 6 (tail4 (Q 1)) 6 (by decide)
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h0)
  have hm : m≤18 := h0.1 m (by simp)
  have hA : bounded A := by
    intro x hx
    exact h0.1 x (List.mem_append_left _ (List.mem_append_left _ hx))
  have ha0 : exitCarry A 1≤1 := exit_bound A 1 (by decide) hA
  have he1 := prefix4_exit (Q 1) hQ1 (tableFrame 1).lowIn
  rw [hb1] at he1
  have hin1 : (tail4 (Q 1)+exitCarry (prefix5 (Q 1)) 1)/10=0 := he1.symm
  have h1 := h 1 (by decide)
  change Accept (leftFrame (tableFrame 1) 0 4 8)
    (Q 1++[4,4]) (Q 2++[8,8]) at h1
  rw [hs1,hs2] at h1
  have hP1 : bounded (prefix5 (Q 1)) := by
    intro x hx
    exact h1.1 x (List.mem_append_left _ (List.mem_append_left _ hx))
  have ha1 : exitCarry (prefix5 (Q 1)) 1≤1 :=
    exit_bound _ 1 (by decide) hP1
  have hn2 := phase1_small_fourth_fifth_output
    (prefix5 (Q 1)) (prefix5 (Q 2))
    (tail4 (Q 1)) 6 (tail4 (Q 2)) (tail3 (Q 2))
    (tail2 (Q 2)) (tail1 (Q 2)) (tail0 (Q 2)) (by decide)
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h1)
  have hv2 := hd.second_fourth
  rw [hsix,hb1] at hv2
  change tail3 (Q 2)=12 at hv2
  obtain ⟨_,hw2,hz2,hx2,hz3,hx3,_,hz4,hx4,_⟩ :=
    returning_left_root_eight_opening_seed Q h P0 hroot
  have hf2 := returning_four_tail 0 Q h hwidth 2 (by decide)
  change FourTailStep true false 8 (tail4 (Q 2)) (tail3 (Q 2))
    (tail2 (Q 2)) (tail1 (Q 2)) (tail0 (Q 2))
    (exitCarry (prefix5 (Q 2)) (tableFrame 2).lowIn)
    (tail3 (Q 3)) (tail2 (Q 3)) (tail1 (Q 3)) (tail0 (Q 3)) at hf2
  rw [hv2,hw2,hz2,hx2] at hf2
  dsimp only [FourTailStep] at hf2
  rcases hf2 with ⟨_,ha2,_,_,hv3⟩
  change tail3 (Q 3)=
    (12+(tail4 (Q 2)+exitCarry (prefix5 (Q 2)) (tableFrame 2).lowIn)/10)%10+
    (tail4 (Q 2)+1)%10 at hv3
  have ht3 := returning_three_tail 0 Q h hwidth 3 (by decide)
  have hb3 : exitCarry (prefix4 (Q 3)) (tableFrame 3).lowIn≤1 := ht3.2.1
  have he3 := prefix3_exit (Q 3) hQ3 (tableFrame 3).lowIn
  rw [hk3] at he3
  have hin3 :
      (tail3 (Q 3)+exitCarry (prefix4 (Q 3)) (tableFrame 3).lowIn)/10=1 := he3.symm
  have hw3 := hd.third_third
  rw [hv2] at hw3
  have hin2B := hd.second_inlet_bound
  have hin2q : (12+exitCarry (prefix4 (Q 2)) (tableFrame 2).lowIn)/10=1 := by omega
  rw [hin2q] at hw3
  change tail2 (Q 3)=11 at hw3
  have hQ3five : 5≤(Q 3).length := by
    rw [returning_left_constant_width 0 Q h 3 (by decide)]
    exact hwidth
  have hf3 := returning_four_tail 0 Q h hwidth 3 (by decide)
  change FourTailStep false false 16 (tail4 (Q 3)) (tail3 (Q 3))
    (tail2 (Q 3)) (tail1 (Q 3)) (tail0 (Q 3))
    (exitCarry (prefix5 (Q 3)) (tableFrame 3).lowIn)
    (tail3 (Q 4)) (tail2 (Q 4)) (tail1 (Q 4)) (tail0 (Q 4)) at hf3
  rw [hw3,hz3,hx3] at hf3
  dsimp only [FourTailStep] at hf3
  rw [←prefix4_exit (Q 3) hQ3five (tableFrame 3).lowIn] at hf3
  have hv4 := hf3.2.2.2.2
  change tail3 (Q 4)=(tail3 (Q 3)+
    exitCarry (prefix4 (Q 3)) (tableFrame 3).lowIn)%10+
    (tail3 (Q 3)+1)%10 at hv4
  have ht4 := returning_three_tail 0 Q h hwidth 4 (by decide)
  change ThreeTailStep true false 14 (tail3 (Q 4)) (tail2 (Q 4))
    (tail1 (Q 4)) (tail0 (Q 4))
    (exitCarry (prefix4 (Q 4)) (tableFrame 4).lowIn)
    (tail2 (Q 5)) (tail1 (Q 5)) (tail0 (Q 5)) at ht4
  rw [hfields.2.1,hz4,hx4] at ht4
  dsimp only [ThreeTailStep] at ht4
  rcases ht4 with ⟨_,hb4,_,_,hw5⟩
  change tail2 (Q 5)=(4+(tail3 (Q 4)+
    exitCarry (prefix4 (Q 4)) (tableFrame 4).lowIn)/10)%10+
    tail3 (Q 4)%10 at hw5
  have hp5 := returning_left_two_tail 0 Q h (by omega) 5 (by decide)
  change TwoTailStep false false 10 (tail1 (Q 5)) (tail0 (Q 5))
    (tail2 (Q 5)) (exitCarry (prefix3 (Q 5)) (tableFrame 5).lowIn)
    (tail1 (Q 6)) (tail0 (Q 6)) at hp5
  dsimp only [TwoTailStep] at hp5
  have hk5 := hp5.2.2.2.2.1
  have hout5 := (returning_phase4_fourteen_phase5 Q h (by omega) hz4 hx4).1
  exact RootEightFifthSixLowArithmetic.numeric m (exitCarry A 1)
    (tail4 (Q 1)) (exitCarry (prefix5 (Q 1)) 1)
    (tail4 (Q 2)) (exitCarry (prefix5 (Q 2)) (tableFrame 2).lowIn)
    (tail3 (Q 3)) (exitCarry (prefix4 (Q 3)) (tableFrame 3).lowIn)
    (tail3 (Q 4)) (exitCarry (prefix4 (Q 4)) (tableFrame 4).lowIn)
    (tail2 (Q 5)) (exitCarry (prefix3 (Q 5)) (tableFrame 5).lowIn)
    hm ha0 ha1 ha2 hb3 hb4 hk5 hn1 hin1 hn2 hv3 hin3 hv4 hw5 hout5

theorem checked_left_root_eight_fifth_six_low_opening
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (P0 : List Nat) (hroot : rowFn rows 0=P0++[8,6,2])
    (hsix : tail4 (rowFn rows 0)=6)
    (hlow : exitCarry (prefix4 (rowFn rows 1)) (tableFrame 1).lowIn=0) :
    tail4 (rowFn rows 1)=9 ∧
    exitCarry (prefix5 (rowFn rows 1)) (tableFrame 1).lowIn=0 ∧
    tail4 (rowFn rows 2)=18 ∧ tail3 (rowFn rows 3)=12 ∧
    tail3 (rowFn rows 4)=5+
      exitCarry (prefix4 (rowFn rows 3)) (tableFrame 3).lowIn ∧
    ((prefix5 (rowFn rows 0)).getLastD 0=3 ∨
      (prefix5 (rowFn rows 0)).getLastD 0=12) :=
  returning_left_root_eight_fifth_six_low_opening (rowFn rows)
    (returning_left_of_checked 0 rows h) P0 hroot hsix hlow

#print axioms returning_left_root_eight_fifth_six_low_opening
#print axioms checked_left_root_eight_fifth_six_low_opening
end UniformCapLeftTailDynamics
