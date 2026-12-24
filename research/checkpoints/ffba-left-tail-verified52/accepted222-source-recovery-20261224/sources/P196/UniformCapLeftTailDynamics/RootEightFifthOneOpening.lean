import P196.UniformCapLeftTailDynamics.RootEightOpeningBranches
import P196.UniformCapLeftTailDynamics.RootEightMinimumWidth
import P196.UniformCapLeftTailDynamics.RootEightFifthOneEdges

/-! Actual fifth-one opening. All cells and inlets belong to the same Q. -/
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

private theorem fifth_one_sixth_preimage (m a : Nat)
    (hm : m≤18) (ha : a≤1)
    (he : 9=1+(m+a)/10+m%10) : m=8 ∨ m=17 := by
  have hq : (m+a)/10≤1 := by omega
  by_cases hlt : m<10
  · have hr : m%10=m := Nat.mod_eq_of_lt hlt
    rw [hr] at he
    have hm8 : m≤8 := by omega
    have hq0 : (m+a)/10=0 := by omega
    exact Or.inl (by omega)
  · have hq1 : (m+a)/10=1 := by omega
    have hd1 : m/10=1 := by omega
    exact Or.inr (by omega)

private theorem fifth_one_numeric (m a0 n1 a1 n2 a2 v3 b3 : Nat)
    (hm : m≤18) (ha0 : a0≤1) (ha1 : a1≤1) (ha2 : a2≤1) (hb3 : b3≤1)
    (h1 : n1=1+(m+a0)/10+m%10) (hb1 : (n1+a1)/10=1)
    (h2 : n2=(n1+a1)%10+n1%10)
    (h3 : v3=(3+(n2+a2)/10)%10+n2%10) (hk3 : (v3+b3)/10=1) :
    n1=9 ∧ a1=1 ∧ n2=9 ∧ (m=8 ∨ m=17) := by
  have hmrem : m%10<10 := Nat.mod_lt m (by decide)
  have hmq : (m+a0)/10≤1 := by omega
  have hn1lo : 9≤n1 := by omega
  have hn1hi : n1≤11 := by omega
  have hn1 : n1=9 := by
    by_cases he : n1=9
    · exact he
    · have hn2 : n2≤3 := by omega
      have hv3 : v3≤6 := by omega
      omega
  have ha11 : a1=1 := by omega
  have hn2 : n2=9 := by omega
  have hmcase : m=8 ∨ m=17 :=
    fifth_one_sixth_preimage m a0 hm ha0 (hn1.symm.trans h1)
  exact ⟨hn1,ha11,hn2,hmcase⟩

theorem returning_left_root_eight_fifth_one_opening
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 : List Nat) (hroot : Q 0=P0++[8,6,2])
    (hone : tail4 (Q 0)=1) :
    tail4 (Q 1)=9 ∧
    exitCarry (prefix5 (Q 1)) (tableFrame 1).lowIn=1 ∧
    tail4 (Q 2)=9 ∧
    ((prefix5 (Q 0)).getLastD 0=8 ∨ (prefix5 (Q 0)).getLastD 0=17) := by
  have hshape := returning_left_root_eight_shape Q h P0 hroot
  have hwidth := hshape.1
  have hwidth6 := returning_left_root_eight_width_ge_six Q h P0 hroot
  obtain ⟨P,R,_,hrow0,hrow1⟩ := hshape.2
  have hd := returning_left_root_eight_opening_fourth_data Q h P0 hroot
  have hb := returning_left_root_eight_opening_branches Q h P0 hroot
  rw [hone] at hb
  have hfields :
      exitCarry (prefix4 (Q 1)) (tableFrame 1).lowIn=1 ∧
      exitCarry (prefix3 (Q 3)) (tableFrame 3).lowIn=1 ∧
      tail2 (Q 4)=4 ∧ tail1 (Q 5)=9 := by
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
  have hv1 : tail3 (Q 1)=1 := by rw [hd.first_fourth,hone]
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
  rw [hone,hv0,hw0,hz0,hx0] at hs0
  have hp5 : prefix5 (Q 0)≠[] := by
    intro he
    have hl := congrArg List.length he
    simp only [prefix5,prefix4,prefix3,List.length_dropLast,List.length_nil] at hl
    omega
  have hsplit := opening_split_last (prefix5 (Q 0)) hp5
  let A := (prefix5 (Q 0)).dropLast
  let m := (prefix5 (Q 0)).getLastD 0
  have hrow6 : Q 0=A++[m,1,0,8,6,2] := by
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
    A (prefix5 (Q 1)) m 1 (tail4 (Q 1)) 1 (by decide)
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h0)
  have hm : m≤18 := h0.1 m (by simp)
  have hA : bounded A := by
    intro x hx
    exact h0.1 x (List.mem_append_left _ (List.mem_append_left _ hx))
  have ha0 : exitCarry A 1≤1 := exit_bound A 1 (by decide) hA
  have he1 := prefix4_exit (Q 1) hQ1 (tableFrame 1).lowIn
  rw [hb1] at he1
  have hin1 : (tail4 (Q 1)+exitCarry (prefix5 (Q 1)) 1)/10=1 := he1.symm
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
    (tail4 (Q 1)) 1 (tail4 (Q 2)) (tail3 (Q 2))
    (tail2 (Q 2)) (tail1 (Q 2)) (tail0 (Q 2)) (by decide)
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h1)
  have hv2 := hd.second_fourth
  rw [hone,hb1] at hv2
  change tail3 (Q 2)=3 at hv2
  obtain ⟨_,hw2,hz2,hx2,_,_,_,_,_,_⟩ :=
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
    (3+(tail4 (Q 2)+exitCarry (prefix5 (Q 2)) (tableFrame 2).lowIn)/10)%10+
    tail4 (Q 2)%10 at hv3
  have ht3 := returning_three_tail 0 Q h hwidth 3 (by decide)
  have hb3 : exitCarry (prefix4 (Q 3)) (tableFrame 3).lowIn≤1 := ht3.2.1
  have he3 := prefix3_exit (Q 3) hQ3 (tableFrame 3).lowIn
  rw [hk3] at he3
  have hin3 :
      (tail3 (Q 3)+exitCarry (prefix4 (Q 3)) (tableFrame 3).lowIn)/10=1 := he3.symm
  exact fifth_one_numeric m (exitCarry A 1)
    (tail4 (Q 1)) (exitCarry (prefix5 (Q 1)) 1)
    (tail4 (Q 2)) (exitCarry (prefix5 (Q 2)) (tableFrame 2).lowIn)
    (tail3 (Q 3)) (exitCarry (prefix4 (Q 3)) (tableFrame 3).lowIn)
    hm ha0 ha1 ha2 hb3 hn1 hin1 hn2 hv3 hin3

theorem checked_left_root_eight_fifth_one_opening
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (P0 : List Nat) (hroot : rowFn rows 0=P0++[8,6,2])
    (hone : tail4 (rowFn rows 0)=1) :
    tail4 (rowFn rows 1)=9 ∧
    exitCarry (prefix5 (rowFn rows 1)) (tableFrame 1).lowIn=1 ∧
    tail4 (rowFn rows 2)=9 ∧
    ((prefix5 (rowFn rows 0)).getLastD 0=8 ∨
      (prefix5 (rowFn rows 0)).getLastD 0=17) :=
  returning_left_root_eight_fifth_one_opening (rowFn rows)
    (returning_left_of_checked 0 rows h) P0 hroot hone

#print axioms returning_left_root_eight_fifth_one_opening
#print axioms checked_left_root_eight_fifth_one_opening
end UniformCapLeftTailDynamics
