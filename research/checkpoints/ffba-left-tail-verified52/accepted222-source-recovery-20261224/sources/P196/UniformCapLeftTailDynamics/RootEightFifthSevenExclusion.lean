import P196.UniformCapLeftTailDynamics.RootEightOpeningBranches
import P196.UniformCapLeftTailDynamics.RootEightOpeningFifthEdges

/-! The root-eight fifth-seven branch contradicts two actual prefix
outlets. Source and target fifth coefficients belong to the same Q. -/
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
set_option maxHeartbeats 3000000

private theorem seven_numeric_contradiction (n1 a1 n2 a2 v3 b3 : Nat)
    (hn1 : 7≤n1) (hzero1 : (n1+a1)/10=0)
    (h2 : n2=(n1+a1)%10+n1%10)
    (hn2 : n2≤18) (ha2 : a2≤1)
    (hv3 : v3=(14+(n2+a2)/10)%10+(n2+1)%10)
    (hzero3 : (v3+b3)/10=0) : False := by
  have hn1hi : n1≤9 := by omega
  have hn2lo : 14≤n2 := by omega
  have hquot2 : (n2+a2)/10=1 := by omega
  rw [hquot2] at hv3
  change v3=5+(n2+1)%10 at hv3
  have hv3lo : 10≤v3 := by omega
  omega

/-- The real root fifth cannot be seven. The proof keeps the actual
prefix5 inlets of rows one and two and the actual prefix4 inlet of row3. -/
theorem returning_left_root_eight_fifth_ne_seven
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 : List Nat) (hroot : Q 0=P0++[8,6,2]) :
    tail4 (Q 0)≠7 := by
  intro hn7
  have hshape := returning_left_root_eight_shape Q h P0 hroot
  have hwidth := hshape.1
  obtain ⟨P,R,_,hrow0,hrow1⟩ := hshape.2
  have hd := returning_left_root_eight_opening_fourth_data Q h P0 hroot
  have hb := returning_left_root_eight_opening_branches Q h P0 hroot
  rw [hn7] at hb
  have hfields :
      exitCarry (prefix4 (Q 1)) (tableFrame 1).lowIn=0 ∧
      exitCarry (prefix3 (Q 3)) (tableFrame 3).lowIn=0 ∧
      tail2 (Q 4)=7 ∧ tail1 (Q 5)=12 := by
    simpa [Branch,Prod.mk.injEq] using hb
  have hb1 := hfields.1
  have hk3 := hfields.2.1
  have hv0 : tail3 (Q 0)=0 := by
    rw [hrow0]
    simp [tail3,prefix3,List.dropLast_append_cons]
  have ht0 := opening_append_tails P0 8 6 2
  have hw0 : tail2 (Q 0)=8 := by rw [hroot]; exact ht0.2.1
  have hz0 : tail1 (Q 0)=6 := by rw [hroot]; exact ht0.2.2.1
  have hx0 : tail0 (Q 0)=2 := by rw [hroot]; exact ht0.2.2.2
  have hv1 : tail3 (Q 1)=7 := by
    rw [hd.first_fourth,hn7]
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
  rw [hn7,hv0,hw0,hz0,hx0] at hs0
  have hs1 := split_five (Q 1) hQ1
  rw [hv1,hw1,hz1,hx1] at hs1
  have hs2 := split_five (Q 2) hQ2
  have h0 := h 0 (by decide)
  change Accept (leftFrame (tableFrame 0) 0 2 4)
    (Q 0++[2,2]) (Q 1++[4,4]) at h0
  rw [hs0,hs1] at h0
  have hn1 := phase0_root_eight_fifth_lower
    (prefix5 (Q 0)) (prefix5 (Q 1)) 7 (tail4 (Q 1)) 7 (by decide)
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h0)
  have he1 := prefix4_exit (Q 1) hQ1 (tableFrame 1).lowIn
  rw [hb1] at he1
  have hin1 : (tail4 (Q 1)+exitCarry (prefix5 (Q 1)) 1)/10=0 := he1.symm
  have h1 := h 1 (by decide)
  change Accept (leftFrame (tableFrame 1) 0 4 8)
    (Q 1++[4,4]) (Q 2++[8,8]) at h1
  rw [hs1,hs2] at h1
  have hn2eq := phase1_root_seven_fifth_output
    (prefix5 (Q 1)) (prefix5 (Q 2))
    (tail4 (Q 1)) (tail4 (Q 2)) (tail3 (Q 2))
    (tail2 (Q 2)) (tail1 (Q 2)) (tail0 (Q 2)) hin1
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h1)
  have hv2 := hd.second_fourth
  rw [hn7,hb1] at hv2
  change tail3 (Q 2)=14 at hv2
  obtain ⟨_,hw2,hz2,hx2,_,_,_,_,_,_⟩ :=
    returning_left_root_eight_opening_seed Q h P0 hroot
  have hf2 := returning_four_tail 0 Q h hwidth 2 (by decide)
  change FourTailStep true false 8 (tail4 (Q 2)) (tail3 (Q 2))
    (tail2 (Q 2)) (tail1 (Q 2)) (tail0 (Q 2))
    (exitCarry (prefix5 (Q 2)) (tableFrame 2).lowIn)
    (tail3 (Q 3)) (tail2 (Q 3)) (tail1 (Q 3)) (tail0 (Q 3)) at hf2
  rw [hv2,hw2,hz2,hx2] at hf2
  dsimp only [FourTailStep] at hf2
  rcases hf2 with ⟨hn2,ha2,_,_,hv3eq⟩
  change tail3 (Q 3)=
    (14+(tail4 (Q 2)+exitCarry (prefix5 (Q 2)) (tableFrame 2).lowIn)/10)%10+
    (tail4 (Q 2)+1)%10 at hv3eq
  have he3 := prefix3_exit (Q 3) hQ3 (tableFrame 3).lowIn
  rw [hk3] at he3
  have hin3 :
      (tail3 (Q 3)+exitCarry (prefix4 (Q 3)) (tableFrame 3).lowIn)/10=0 := he3.symm
  exact seven_numeric_contradiction
    (tail4 (Q 1)) (exitCarry (prefix5 (Q 1)) 1)
    (tail4 (Q 2)) (exitCarry (prefix5 (Q 2)) (tableFrame 2).lowIn)
    (tail3 (Q 3)) (exitCarry (prefix4 (Q 3)) (tableFrame 3).lowIn)
    hn1 hin1 hn2eq hn2 ha2 hv3eq hin3

theorem checked_left_root_eight_fifth_ne_seven
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (P0 : List Nat) (hroot : rowFn rows 0=P0++[8,6,2]) :
    tail4 (rowFn rows 0)≠7 :=
  returning_left_root_eight_fifth_ne_seven (rowFn rows)
    (returning_left_of_checked 0 rows h) P0 hroot

#print axioms returning_left_root_eight_fifth_ne_seven
#print axioms checked_left_root_eight_fifth_ne_seven
end UniformCapLeftTailDynamics
