import P196.UniformCapLeftTailDynamics.RootEightClosingSixEighteenEarlierInlet
import P196.UniformCapLeftTailDynamics.RootEightClosingSixEighteenSixthEdges
import P196.UniformCapLeftTailDynamics.RootEightClosingSixEighteenSeventhArithmetic

/-! Actual seventh-coefficient ports of the same original sixth-eighteen
return. Every coefficient and carry supplied to the scalar bridge is
extracted from Q; no return is assigned to a projected prefix. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples OpeningSixthInternal OpeningThirdInternal
open OpeningSixthContinuationInternal RootEightPhaseFiveArithmetic
open ClosingSixEighteenEarlier
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem returning_left_root_eight_fifth_six_eighteen_seventh_ports
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (j : Nat)
    (hroot : Q 0=P++[j,18,6,0,8,6,2]) :
    EarlierSixEighteenSeventhPorts j (exitCarry P 1)
      (exitCarry (prefix5 (Q 1)).dropLast 1)
      (exitCarry (prefix5 (Q 2)).dropLast 0) := by
  let P0 := P++[j]
  have hroot6 : Q 0=P0++[18,6,0,8,6,2] := by
    simpa only [P0,List.append_assoc,List.cons_append,List.nil_append] using hroot
  have hroot8 : Q 0=(P0++[18,6,0])++[8,6,2] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot6
  obtain ⟨hb1,hn1,ha1,hn2,_,hv3,hv4,hw4,_,_,_,_⟩ :=
    returning_left_root_eight_fifth_six_eighteen_opening Q h P0 hroot6
  change exitCarry (prefix5 (Q 1)) 1=1 at ha1
  have hb3 := returning_left_root_eight_fifth_six_eighteen_phase3_inlet_zero
    Q h P0 hroot6
  change tail3 (Q 4)=13+fourthInlet Q 3 at hv4
  rw [hb3,Nat.add_zero] at hv4
  have hw : 7≤(Q 0).length := by
    rw [hroot]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have hwidth : ∀ t, t<228 → 7≤(Q t).length := by
    intro t ht
    rw [returning_left_constant_width 0 Q h t ht]
    exact hw
  have hwidth5 : ∀ t, t<228 → 5≤(Q t).length := by
    intro t ht
    exact Nat.le_trans (by decide : 5≤7) (hwidth t ht)
  obtain ⟨_,hw2,hz2,hx2,hz3,hx3,_,hz4,hx4,_⟩ :=
    returning_left_root_eight_opening_seed Q h (P0++[18,6,0]) hroot8
  have hsix : tail4 (Q 0)=6 := by
    rw [hroot6]
    simp [tail4,prefix4,prefix3,List.dropLast_append_cons,
      List.dropLast_cons₂,List.dropLast_single,List.append_nil]
  have d := returning_left_root_eight_opening_fourth_data
    Q h (P0++[18,6,0]) hroot8
  have hv1 : tail3 (Q 1)=6 := d.first_fourth.trans hsix
  have hv2 := d.second_fourth
  rw [hsix,hb1] at hv2
  change tail3 (Q 2)=13 at hv2
  have hk2 := d.second_inlet_bound
  have hw3 := d.third_third
  rw [hv2] at hw3
  change tail2 (Q 3)=7+
    (13+exitCarry (prefix4 (Q 2)) (tableFrame 2).lowIn)/10+4 at hw3
  have hq2 : (13+exitCarry (prefix4 (Q 2)) (tableFrame 2).lowIn)/10=1 := by
    omega
  rw [hq2] at hw3
  change tail2 (Q 3)=12 at hw3

  have hnP1 : prefix5 (Q 1)≠[] := by
    intro he
    have hl := congrArg List.length he
    have hQ1 := hwidth 1 (by decide)
    simp only [prefix5,prefix4,prefix3,List.length_dropLast,List.length_nil] at hl
    omega
  have hnP2 : prefix5 (Q 2)≠[] := by
    intro he
    have hl := congrArg List.length he
    have hQ2 := hwidth 2 (by decide)
    simp only [prefix5,prefix4,prefix3,List.length_dropLast,List.length_nil] at hl
    omega
  let A := (prefix5 (Q 1)).dropLast
  let r := (prefix5 (Q 1)).getLastD 0
  let B := (prefix5 (Q 2)).dropLast
  let s := (prefix5 (Q 2)).getLastD 0
  have hsp1 : prefix5 (Q 1)=A++[r] := opening_split_last _ hnP1
  have hsp2 : prefix5 (Q 2)=B++[s] := opening_split_last _ hnP2
  have hshape := returning_left_root_eight_shape Q h (P0++[18,6,0]) hroot8
  obtain ⟨_,R,_,_,hrow1tail⟩ := hshape.2
  have ht1 := opening_append_tails R 8 14 8
  have hw1 : tail2 (Q 1)=8 := by rw [hrow1tail]; exact ht1.2.1
  have hz1 : tail1 (Q 1)=14 := by rw [hrow1tail]; exact ht1.2.2.1
  have hx1 : tail0 (Q 1)=8 := by rw [hrow1tail]; exact ht1.2.2.2
  have hs1 := split_five (Q 1) (hwidth5 1 (by decide))
  rw [hn1,hv1,hw1,hz1,hx1,hsp1] at hs1
  have hrow1 : Q 1=A++[r,15,6,8,14,8] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hs1
  have hs2 := split_five (Q 2) (hwidth5 2 (by decide))
  rw [hn2,hv2,hw2,hz2,hx2,hsp2] at hs2
  have hrow2 : Q 2=B++[s,11,13,17,8,17] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hs2
  have hin1 : (r+exitCarry A 1)/10=1 := by
    have hh := ha1
    rw [hsp1] at hh
    simpa only [exit_append,exitCarry] using hh

  have h0 := h 0 (by decide)
  change Accept (leftFrame (tableFrame 0) 0 2 4)
    (Q 0++[2,2]) (Q 1++[4,4]) at h0
  rw [hroot,hrow1] at h0
  have h0cap : Accept (leftFrame (tableFrame 0) 0 2 4)
      (P++[j,18,6,0,8,6,2,2,2]) (A++[r,15,6,8,14,8,4,4]) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h0
  have he0 := phase0_eighteen_sixth P A j r h0cap
  have h1 := h 1 (by decide)
  change Accept (leftFrame (tableFrame 1) 0 4 8)
    (Q 1++[4,4]) (Q 2++[8,8]) at h1
  rw [hrow1,hrow2] at h1
  have h1cap : Accept (leftFrame (tableFrame 1) 0 4 8)
      (A++[r,15,6,8,14,8,4,4]) (B++[s,11,13,17,8,17,8,8]) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h1
  have he1 := phase1_fifteen_sixth A B r s hin1 h1cap
  have hs3 := split_five (Q 3) (hwidth5 3 (by decide))
  have h2 := h 2 (by decide)
  change Accept (leftFrame (tableFrame 2) 0 8 16)
    (Q 2++[8,8]) (Q 3++[16,16]) at h2
  rw [hrow2,hs3] at h2
  have h2cap : Accept (leftFrame (tableFrame 2) 0 8 16)
      (B++[s,11,13,17,8,17,8,8])
      (prefix5 (Q 3)++[tail4 (Q 3),tail3 (Q 3),tail2 (Q 3),
        tail1 (Q 3),tail0 (Q 3),16,16]) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h2
  have he2 := phase2_eleven_fifth_exact B (prefix5 (Q 3)) s
    (tail4 (Q 3)) (tail3 (Q 3)) (tail2 (Q 3)) (tail1 (Q 3)) (tail0 (Q 3)) h2cap
  have hrow3 : Q 3=prefix5 (Q 3)++[tail4 (Q 3),6,12,16,16] := by
    simpa only [hv3,hw3,hz3,hx3] using hs3
  have hs4 := split_five (Q 4) (hwidth5 4 (by decide))
  have h3 := h 3 (by decide)
  change Accept (leftFrame (tableFrame 3) 1 7 14)
    (Q 3++[16,16]) (Q 4++[14,14]) at h3
  rw [hrow3,hs4] at h3
  have he3 := phase3_six_fifth_output (prefix5 (Q 3)) (prefix5 (Q 4))
    (tail4 (Q 3)) (tail4 (Q 4)) (tail3 (Q 4)) (tail2 (Q 4))
    (tail1 (Q 4)) (tail0 (Q 4))
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h3)
  have hc := (returning_four_tail 0 Q h (hwidth5 0 (by decide)) 3 (by decide)).2.1
  change exitCarry (prefix5 (Q 3)) 1≤1 at hc
  have hp3 := prefix4_exit (Q 3)
    (hwidth5 3 (by decide)) 1
  change fourthInlet Q 3=(tail4 (Q 3)+exitCarry (prefix5 (Q 3)) 1)/10 at hp3
  have hzero : (tail4 (Q 3)+exitCarry (prefix5 (Q 3)) 1)/10=0 :=
    hp3.symm.trans hb3

  have h4 := returning_four_tail 0 Q h (hwidth5 0 (by decide)) 4 (by decide)
  change FourTailStep true false 14 (tail4 (Q 4)) (tail3 (Q 4))
    (tail2 (Q 4)) (tail1 (Q 4)) (tail0 (Q 4))
    (exitCarry (prefix5 (Q 4)) (tableFrame 4).lowIn)
    (tail3 (Q 5)) (tail2 (Q 5)) (tail1 (Q 5)) (tail0 (Q 5)) at h4
  rw [hv4,hw4,hz4,hx4] at h4
  dsimp only [FourTailStep] at h4
  obtain ⟨_,he,_,_,hv5⟩ := h4
  change tail3 (Q 5)=
    (13+(tail4 (Q 4)+exitCarry (prefix5 (Q 4)) (tableFrame 4).lowIn)/10)%10+
    (tail4 (Q 4)+1)%10 at hv5
  have hk := (returning_three_tail 0 Q h (hwidth5 0 (by decide)) 5 (by decide)).2.1
  change fourthInlet Q 5≤1 at hk
  have hpred := returning_left_root_eight_fifth_six_eighteen_phase5_predecessor
    Q h P0 hroot6
  rw [hb3] at hpred
  have hj : j≤18 := h0cap.1 _ (by simp)
  have hP : bounded P := by
    intro x hx
    exact h0cap.1 x (List.mem_append_left _ hx)
  have hA : bounded A := by
    intro x hx
    exact h1cap.1 x (List.mem_append_left _ hx)
  have hB : bounded B := by
    intro x hx
    exact h2cap.1 x (List.mem_append_left _ hx)
  have hp := exit_bound P 1 (by decide) hP
  have ha := exit_bound A 1 (by decide) hA
  have hb := exit_bound B 0 (by decide) hB
  exact earlier_six_eighteen_seventh_numeric j (exitCarry P 1) r
    (exitCarry A 1) s (exitCarry B 0) (tail4 (Q 3))
    (exitCarry (prefix5 (Q 3)) 1) (tail4 (Q 4))
    (exitCarry (prefix5 (Q 4)) (tableFrame 4).lowIn)
    (tail3 (Q 5)) (fourthInlet Q 5)
    hj hp ha hb hc he hk he0 hin1 he1 he2 hzero he3 hv5 hpred

theorem checked_left_root_eight_fifth_six_eighteen_seventh_ports
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (P : List Nat) (j : Nat)
    (hroot : rowFn rows 0=P++[j,18,6,0,8,6,2]) :
    EarlierSixEighteenSeventhPorts j (exitCarry P 1)
      (exitCarry (prefix5 (rowFn rows 1)).dropLast 1)
      (exitCarry (prefix5 (rowFn rows 2)).dropLast 0) :=
  returning_left_root_eight_fifth_six_eighteen_seventh_ports
    (rowFn rows) (returning_left_of_checked 0 rows h) P j hroot

#print axioms returning_left_root_eight_fifth_six_eighteen_seventh_ports
#print axioms checked_left_root_eight_fifth_six_eighteen_seventh_ports
end UniformCapLeftTailDynamics
