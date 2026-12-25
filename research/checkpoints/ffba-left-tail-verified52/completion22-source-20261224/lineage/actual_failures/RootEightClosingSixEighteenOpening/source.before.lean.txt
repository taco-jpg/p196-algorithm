import P196.UniformCapLeftTailDynamics.RootEightFifthSixSixthDomain

/-! The actual root with sixth coefficient eighteen has one forced opening.
All inlets remain the actual prefix exits of the original returning Q. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples OpeningSixthInternal OpeningThirdInternal
open RootEightOpeningBranches RootEightFifthSixHighZeroArithmetic
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem returning_left_root_eight_fifth_six_eighteen_opening
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 : List Nat) (hroot : Q 0=P0++[18,6,0,8,6,2]) :
    exitCarry (prefix4 (Q 1)) (tableFrame 1).lowIn=1 ∧
    tail4 (Q 1)=15 ∧ exitCarry (prefix5 (Q 1)) (tableFrame 1).lowIn=1 ∧
    tail4 (Q 2)=11 ∧ exitCarry (prefix3 (Q 3)) (tableFrame 3).lowIn=0 ∧
    tail3 (Q 3)=6 ∧
    tail3 (Q 4)=13+exitCarry (prefix4 (Q 3)) (tableFrame 3).lowIn ∧
    tail2 (Q 4)=5 ∧ exitCarry (prefix4 (Q 3)) (tableFrame 3).lowIn≤1 ∧
    tail2 (Q 5)=9+exitCarry (prefix4 (Q 3)) (tableFrame 3).lowIn ∧
    tail1 (Q 5)=10 ∧ tail0 (Q 5)=10 := by
  have hroot8 : Q 0=(P0++[18,6,0])++[8,6,2] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  have hsix : tail4 (Q 0)=6 := by
    rw [hroot]
    simp [tail4,prefix4,prefix3,List.dropLast_append_cons,
      List.dropLast_cons₂,List.dropLast_single,List.append_nil]
  have hm : (prefix5 (Q 0)).getLastD 0=18 := by
    rw [hroot]
    simp [prefix5,prefix4,prefix3,List.dropLast_append_cons,
      List.dropLast_cons₂,List.dropLast_single,List.append_nil]
  have hshape := returning_left_root_eight_shape Q h (P0++[18,6,0]) hroot8
  have hw := hshape.1
  have hwidth : ∀ t, t<228 → 5≤(Q t).length := by
    intro t ht
    rw [returning_left_constant_width 0 Q h t ht]
    exact hw
  have hb1bound := (returning_three_tail 0 Q h hw 1 (by decide)).2.1
  have hb1 : exitCarry (prefix4 (Q 1)) (tableFrame 1).lowIn=1 := by
    by_cases he : exitCarry (prefix4 (Q 1)) (tableFrame 1).lowIn=0
    · have hd := returning_left_root_eight_fifth_six_low_opening
        Q h (P0++[18,6,0]) hroot8 hsix he
      have hx := hd.2.2.2.2.2
      rw [hm] at hx
      omega
    · omega
  have hpair3 := returning_left_two_tail 0 Q h (by omega) 3 (by decide)
  change TwoTailStep false false 16 (tail1 (Q 3)) (tail0 (Q 3))
    (tail2 (Q 3)) (exitCarry (prefix3 (Q 3)) (tableFrame 3).lowIn)
    (tail1 (Q 4)) (tail0 (Q 4)) at hpair3
  dsimp only [TwoTailStep] at hpair3
  have hk3bound := hpair3.2.2.2.2.1
  have hk3 : exitCarry (prefix3 (Q 3)) (tableFrame 3).lowIn=0 := by
    by_cases he : exitCarry (prefix3 (Q 3)) (tableFrame 3).lowIn=0
    · exact he
    · have hone : exitCarry (prefix3 (Q 3)) (tableFrame 3).lowIn=1 := by omega
      have hd := returning_left_root_eight_fifth_six_high_one_opening
        Q h (P0++[18,6,0]) hroot8 hsix hb1 hone
      have hx := hd.2.2.2.2.2.2
      rw [hm] at hx
      omega
  have hstate := (returning_left_root_eight_fifth_six_high_zero_opening
    Q h (P0++[18,6,0]) hroot8 hsix hb1 hk3).1
  have hopen := returning_left_root_eight_opening_fourth_data
    Q h (P0++[18,6,0]) hroot8
  have hv1 : tail3 (Q 1)=6 := by rw [hopen.first_fourth,hsix]
  obtain ⟨A,R,_,_,hrow1⟩ := hshape.2
  have ht1 := opening_append_tails R 8 14 8
  have hw1 : tail2 (Q 1)=8 := by rw [hrow1]; exact ht1.2.1
  have hz1 : tail1 (Q 1)=14 := by rw [hrow1]; exact ht1.2.2.1
  have hx1 : tail0 (Q 1)=8 := by rw [hrow1]; exact ht1.2.2.2
  have hs1 := split_five (Q 1) (hwidth 1 (by decide))
  rw [hv1,hw1,hz1,hx1] at hs1
  have h0 := h 0 (by decide)
  change Accept (leftFrame (tableFrame 0) 0 2 4)
    (Q 0++[2,2]) (Q 1++[4,4]) at h0
  rw [hroot,hs1] at h0
  have hP : bounded P0 := by
    intro x hx
    exact h0.1 x (List.mem_append_left _ (List.mem_append_left _ hx))
  have ha0 : exitCarry P0 1≤1 := exit_bound P0 1 (by decide) hP
  have hn1 := phase0_root_eight_fifth_from_sixth
    P0 (prefix5 (Q 1)) 18 6 (tail4 (Q 1)) 6 (by decide)
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h0)
  have hquot : (18+exitCarry P0 1)/10=1 := by omega
  rw [hquot] at hn1
  change tail4 (Q 1)=15 at hn1
  rw [hn1] at hstate
  have hdata :
      exitCarry (prefix5 (Q 1)) (tableFrame 1).lowIn=1 ∧
      tail4 (Q 2)=11 ∧ tail3 (Q 3)=6 ∧
      tail3 (Q 4)=13+exitCarry (prefix4 (Q 3)) (tableFrame 3).lowIn := by
    simpa [HighSixZeroState] using hstate
  have hbranch := returning_left_root_eight_opening_branches
    Q h (P0++[18,6,0]) hroot8
  rw [hsix,hb1,hk3] at hbranch
  have hfields : tail2 (Q 4)=5 ∧ tail1 (Q 5)=10 := by
    simpa [Branch,Prod.mk.injEq] using hbranch
  have hb3 := (returning_three_tail 0 Q h hw 3 (by decide)).2.1
  obtain ⟨_,_,_,_,_,_,_,hz4,hx4,hx5⟩ :=
    returning_left_root_eight_opening_seed Q h (P0++[18,6,0]) hroot8
  have h4 := returning_three_tail 0 Q h hw 4 (by decide)
  change ThreeTailStep true false 14 (tail3 (Q 4)) (tail2 (Q 4))
    (tail1 (Q 4)) (tail0 (Q 4))
    (exitCarry (prefix4 (Q 4)) (tableFrame 4).lowIn)
    (tail2 (Q 5)) (tail1 (Q 5)) (tail0 (Q 5)) at h4
  rw [hfields.1,hz4,hx4] at h4
  dsimp only [ThreeTailStep] at h4
  rcases h4 with ⟨_,hb4,_,_,hw5⟩
  change tail2 (Q 5)=(5+(tail3 (Q 4)+
    exitCarry (prefix4 (Q 4)) (tableFrame 4).lowIn)/10)%10+
    tail3 (Q 4)%10 at hw5
  rw [hdata.2.2.2] at hw5
  have hq4 : (13+exitCarry (prefix4 (Q 3)) (tableFrame 3).lowIn+
      exitCarry (prefix4 (Q 4)) (tableFrame 4).lowIn)/10=1 := by omega
  rw [hq4] at hw5
  have hmod : (13+exitCarry (prefix4 (Q 3)) (tableFrame 3).lowIn)%10=
      3+exitCarry (prefix4 (Q 3)) (tableFrame 3).lowIn := by omega
  rw [hmod] at hw5
  have hw5exact : tail2 (Q 5)=
      9+exitCarry (prefix4 (Q 3)) (tableFrame 3).lowIn := by omega
  exact ⟨hb1,hn1,hdata.1,hdata.2.1,hk3,hdata.2.2.1,hdata.2.2.2,
    hfields.1,hb3,hw5exact,hfields.2,hx5⟩

theorem checked_left_root_eight_fifth_six_eighteen_opening
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (P0 : List Nat) (hroot : rowFn rows 0=P0++[18,6,0,8,6,2]) :
    exitCarry (prefix4 (rowFn rows 1)) (tableFrame 1).lowIn=1 ∧
    tail4 (rowFn rows 1)=15 ∧
    exitCarry (prefix5 (rowFn rows 1)) (tableFrame 1).lowIn=1 ∧
    tail4 (rowFn rows 2)=11 ∧
    exitCarry (prefix3 (rowFn rows 3)) (tableFrame 3).lowIn=0 ∧
    tail3 (rowFn rows 3)=6 ∧
    tail3 (rowFn rows 4)=13+exitCarry (prefix4 (rowFn rows 3)) (tableFrame 3).lowIn ∧
    tail2 (rowFn rows 4)=5 ∧
    exitCarry (prefix4 (rowFn rows 3)) (tableFrame 3).lowIn≤1 ∧
    tail2 (rowFn rows 5)=9+exitCarry (prefix4 (rowFn rows 3)) (tableFrame 3).lowIn ∧
    tail1 (rowFn rows 5)=10 ∧ tail0 (rowFn rows 5)=10 :=
  returning_left_root_eight_fifth_six_eighteen_opening (rowFn rows)
    (returning_left_of_checked 0 rows h) P0 hroot

#print axioms returning_left_root_eight_fifth_six_eighteen_opening
#print axioms checked_left_root_eight_fifth_six_eighteen_opening
end UniformCapLeftTailDynamics
