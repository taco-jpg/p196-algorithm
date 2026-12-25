import P196.UniformCapLeftTailDynamics.RootEightFifthFourPrefixEdges
import P196.UniformCapLeftTailDynamics.RootEightFifthFourPhaseFive
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiveTenTenPrefix

/-! A same-return whole-prefix trace from phase three through phase six
in the fifth-four branch. The two later scalar/phase-five prefix imports
are separate reviewed source prerequisites, not replacement cap premises. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples OpeningSixthInternal OpeningThirdInternal
open OpeningSixthContinuationInternal FifthFourPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

structure FifthFourPrefixTrace (Q : Nat → List Nat) : Prop where
  width : 5≤(Q 0).length
  phase3_row : Q 3=prefix4 (Q 3)++[tail3 (Q 3),16,16,16]
  phase3_bounded : bounded (prefix4 (Q 3))
  phase3_outlet : exitCarry (prefix3 (Q 3)) 1=1
  phase3_reverse : exitCarry (prefix4 (Q 3)).reverse 1=1
  phase4_row : Q 4=prefix4 (Q 4)++[tail3 (Q 4),14,14,14]
  phase4_prefix : prefix4 (Q 4)=
    N152CarrySeparation.NeutralRunInverse.aligned (prefix4 (Q 3)) 1 1
  phase4_bounded : bounded (prefix4 (Q 4))
  phase5_row : Q 5=phase4Prefix (prefix4 (Q 4)) (tail3 (Q 4))++
    [tail2 (Q 5),10,10]
  phase5_prefix : prefix3 (Q 5)=phase4Prefix (prefix4 (Q 4)) (tail3 (Q 4))
  phase5_bounded : bounded (phase4Prefix (prefix4 (Q 4)) (tail3 (Q 4)))
  phase5_forward : exitCarry (phase4Prefix (prefix4 (Q 4)) (tail3 (Q 4))) 1=1
  phase5_reverse : exitCarry
    (phase4Prefix (prefix4 (Q 4)) (tail3 (Q 4))).reverse 1=0
  phase5_state : FifthFourPhaseFiveState
    (tail3 (Q 4)) (thirdInlet Q 4) (tail2 (Q 5))
  phase6_row : Q 6=N152CarrySeparation.NeutralRunInverse.aligned
    (phase4Prefix (prefix4 (Q 4)) (tail3 (Q 4))) 1 1++[tail2 (Q 6),2,2]
  phase6_prefix : prefix3 (Q 6)=N152CarrySeparation.NeutralRunInverse.aligned
    (phase4Prefix (prefix4 (Q 4)) (tail3 (Q 4))) 1 1

private theorem fifth_four_outlet_lower (v a : Nat) (ha : a≤1)
    (hout : (v+a)/10=1) : 9≤v := by omega

/-- Every prefix is the original actual row's prefix. The reverse guard
at phase three and both phase-five ports are retained simultaneously. -/
theorem returning_left_root_eight_fifth_four_prefix_trace
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 : List Nat) (hroot : Q 0=P0++[8,6,2])
    (hfour : tail4 (Q 0)=4) : FifthFourPrefixTrace Q := by
  have hw := (returning_left_root_eight_shape Q h P0 hroot).1
  have hfields := returning_left_root_eight_fifth_four_third_inlet Q h P0 hroot hfour
  have hd := returning_left_root_eight_opening_fourth_data Q h P0 hroot
  have hv2 := hd.second_fourth
  rw [hfour,hfields.1] at hv2
  change tail3 (Q 2)=8 at hv2
  have hw3 := hd.third_third
  rw [hv2] at hw3
  have hq2 : (8+exitCarry (prefix4 (Q 2)) (tableFrame 2).lowIn)/10=0 :=
    Nat.div_eq_of_lt (Nat.lt_of_le_of_lt
      (Nat.add_le_add_left hd.second_inlet_bound 8) (by decide : 8+1<10))
  rw [hq2] at hw3
  change tail2 (Q 3)=16 at hw3
  obtain ⟨_,_,_,_,hz3,hx3,_,hz4,hx4,hx5⟩ :=
    returning_left_root_eight_opening_seed Q h P0 hroot
  have hw4 := hfields.2.2.1
  have hz5 := hfields.2.2.2
  have hk3 : exitCarry (prefix3 (Q 3)) 1=1 := hfields.2.1
  have hQ3 : 4≤(Q 3).length := by
    rw [returning_left_constant_width 0 Q h 3 (by decide)]
    exact Nat.le_trans (by decide : 4≤5) hw
  have hQ4 : 4≤(Q 4).length := by
    rw [returning_left_constant_width 0 Q h 4 (by decide)]
    exact Nat.le_trans (by decide : 4≤5) hw
  let B := prefix4 (Q 3)
  let C := prefix4 (Q 4)
  let E := phase4Prefix C (tail3 (Q 4))
  have hs3 := split_four (Q 3) hQ3
  rw [hw3,hz3,hx3] at hs3
  have ht3 := returning_three_tail 0 Q h hw 3 (by decide)
  have hv3B : tail3 (Q 3)≤18 := ht3.1
  have hb3B : exitCarry B 1≤1 := ht3.2.1
  have he3 := prefix3_exit (Q 3) hQ3 1
  rw [hk3] at he3
  have hout3 : (tail3 (Q 3)+exitCarry B 1)/10=1 := he3.symm
  have hv3lo := fifth_four_outlet_lower (tail3 (Q 3)) (exitCarry B 1) hb3B hout3
  have h3 := h 3 (by decide)
  change Accept (leftFrame (tableFrame 3) 1 7 14)
    (Q 3++[16,16]) (Q 4++[14,14]) at h3
  rw [hs3] at h3
  have h3raw : Accept (leftFrame (tableFrame 3) 1 7 14)
      (B++[tail3 (Q 3),16,16,16,16,16]) (Q 4++[14,14]) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h3
  have hB : bounded B := by
    intro y hy
    exact h3raw.1 y (List.mem_append_left _ hy)
  have hr3 := FifthFourPrefix.phase3_sixteen_prefix B (Q 4) (tail3 (Q 3))
    hv3lo hv3B hout3 h3raw
  have hC : C=N152CarrySeparation.NeutralRunInverse.aligned B 1 1 := by
    change prefix4 (Q 4)=N152CarrySeparation.NeutralRunInverse.aligned B 1 1
    rw [hr3.1]
    simp only [prefix4,prefix3,List.dropLast_append_cons,
      List.dropLast_cons₂,List.dropLast_single,List.append_nil]
  have hs4 := split_four (Q 4) hQ4
  rw [hw4,hz4,hx4] at hs4
  have ht4 := returning_three_tail 0 Q h hw 4 (by decide)
  have hv4B : tail3 (Q 4)≤18 := ht4.1
  have h4 := h 4 (by decide)
  change Accept (leftFrame (tableFrame 4) 1 5 10)
    (Q 4++[14,14]) (Q 5++[10,10]) at h4
  rw [hs4] at h4
  have h4raw : Accept (leftFrame (tableFrame 4) 1 5 10)
      (C++[tail3 (Q 4),14,14,14,14,14]) (Q 5++[10,10]) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h4
  have hCb : bounded C := by
    intro y hy
    exact h4raw.1 y (List.mem_append_left _ hy)
  have hr4 := FifthFourPrefix.phase4_fourteen_prefix C (Q 5) (tail3 (Q 4))
    hv4B h4raw
  let w := 4+(tail3 (Q 4)+exitCarry C 0)/10+(tail3 (Q 4)+1)%10
  change Q 5=E++[w,10,10] at hr4
  have ht5 := opening_append_tails E w 10 10
  have hEp : prefix3 (Q 5)=E := by rw [hr4]; exact ht5.1
  have hw5 : tail2 (Q 5)=w := by rw [hr4]; exact ht5.2.1
  have hrow5 : Q 5=E++[tail2 (Q 5),10,10] := by
    rw [hw5]
    exact hr4
  have h5 := h 5 (by decide)
  change Accept (leftFrame (tableFrame 5) 1 1 2)
    (Q 5++[10,10]) (Q 6++[2,2]) at h5
  have hEb : bounded E := by
    intro y hy
    have hy5 : y∈Q 5 := by rw [hrow5]; exact List.mem_append_left _ hy
    exact h5.1 y (List.mem_append_left _ hy5)
  have hstate := returning_left_root_eight_fifth_four_phase5 Q h P0 hroot hfour
  have hEf : exitCarry (prefix3 (Q 5)) 1=1 := hstate.1
  rw [hEp] at hEf
  have h6 := returning_phase5_ten_ten_prefix Q h hw hz4 hx4 hz5 hx5
  rw [hEp] at h6
  exact {
    width := hw
    phase3_row := hs3
    phase3_bounded := hB
    phase3_outlet := hk3
    phase3_reverse := hr3.2
    phase4_row := hs4
    phase4_prefix := hC
    phase4_bounded := hCb
    phase5_row := hrow5
    phase5_prefix := hEp
    phase5_bounded := hEb
    phase5_forward := hEf
    phase5_reverse := h6.2.2
    phase5_state := hstate.2.2
    phase6_row := h6.1
    phase6_prefix := h6.2.1 }

theorem checked_left_root_eight_fifth_four_prefix_trace
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (P0 : List Nat) (hroot : rowFn rows 0=P0++[8,6,2])
    (hfour : tail4 (rowFn rows 0)=4) : FifthFourPrefixTrace (rowFn rows) :=
  returning_left_root_eight_fifth_four_prefix_trace (rowFn rows)
    (returning_left_of_checked 0 rows h) P0 hroot hfour

#print axioms returning_left_root_eight_fifth_four_prefix_trace
#print axioms checked_left_root_eight_fifth_four_prefix_trace
end UniformCapLeftTailDynamics

