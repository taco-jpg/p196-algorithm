import P196.UniformCapLeftTailDynamics.RootEightClosingSixEighteenOpening
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixSmallTwoSixteenPorts

/-! A single actual row-three inlet controls the remaining sixth-eighteen
phase-nine alternatives. The source cap and its original return are unchanged. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples OpeningSixthInternal
open OpeningSixthContinuationInternal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem returning_left_root_eight_fifth_six_eighteen_late_ports
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 : List Nat) (hroot : Q 0=P0++[18,6,0,8,6,2]) :
    thirdInlet Q 5=1 ∧ tail2 (Q 6)=2*fourthInlet Q 3 ∧
    thirdOutlet Q 7=0 ∧ thirdOutlet Q 8=0 ∧
    thirdOutlet Q 9=fourthInlet Q 3 ∧
    tail2 (Q 8)=4+4*fourthInlet Q 3 ∧
    tail1 (Q 9)=12+4*fourthInlet Q 3 ∧
    tail1 (Q 10)=5+9*fourthInlet Q 3 ∧
    tail0 (Q 9)=16 ∧ tail0 (Q 10)=14 ∧ tail0 (Q 11)=10 := by
  have ho := returning_left_root_eight_fifth_six_eighteen_opening Q h P0 hroot
  rcases ho with ⟨_,_,_,_,_,_,_,_,hb3,hw5,hz5,hx5⟩
  change fourthInlet Q 3≤1 at hb3
  change tail2 (Q 5)=9+fourthInlet Q 3 at hw5
  have hroot8 : Q 0=(P0++[18,6,0])++[8,6,2] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  have hw := (returning_left_root_eight_shape Q h (P0++[18,6,0]) hroot8).1
  have hw5width : 4≤(Q 5).length := by
    rw [returning_left_constant_width 0 Q h 5 (by decide)]
    omega
  obtain ⟨_,_,_,_,_,_,_,hz4,hx4,_⟩ :=
    returning_left_root_eight_opening_seed Q h (P0++[18,6,0]) hroot8
  have hout := (returning_phase4_fourteen_phase5 Q h (by omega) hz4 hx4).1
  change (tail2 (Q 5)+thirdInlet Q 5)/10=1 at hout
  have hin := prefix3_exit (Q 5) hw5width (tableFrame 5).lowIn
  change thirdInlet Q 5=(tail3 (Q 5)+fourthInlet Q 5)/10 at hin
  have h5 := returning_three_tail 0 Q h hw 5 (by decide)
  change ThreeTailStep false false 10 (tail3 (Q 5)) (tail2 (Q 5))
    (tail1 (Q 5)) (tail0 (Q 5)) (fourthInlet Q 5)
    (tail2 (Q 6)) (tail1 (Q 6)) (tail0 (Q 6)) at h5
  rw [hz5,hx5] at h5
  dsimp only [ThreeTailStep] at h5
  rw [←hin] at h5
  rcases h5 with ⟨_,_,_,hpair5,hw6⟩
  change tail2 (Q 6)=(tail2 (Q 5)+thirdInlet Q 5)%10+
    (tail2 (Q 5)+1)%10 at hw6
  dsimp only [TwoTailStep] at hpair5
  rcases hpair5 with ⟨_,_,_,_,hc5,_,_,_,hX6,hz6⟩
  change tail1 (Q 6)=(10+(tail2 (Q 5)+thirdInlet Q 5)/10)%10+1 at hz6
  rw [hout] at hz6
  change tail1 (Q 6)=2 at hz6
  have hx6 := hX6 rfl
  change tail0 (Q 6)=(10+(10+(tail2 (Q 5)+thirdInlet Q 5)/10)/10)%10+1 at hx6
  rw [hout] at hx6
  change tail0 (Q 6)=2 at hx6
  rw [hw5] at hout hw6
  have hu : tail2 (Q 6)≤2 := by omega
  have hp := returning_phase6_small_two_phase9_sixteen_ports Q h hw hu hz6 hx6
  rcases hp with ⟨hcases,ha7,ha8,hw8,_,hx9,hx10,hx11⟩
  have hu_cases : tail2 (Q 6)=0 ∨ tail2 (Q 6)=2 := by
    rcases hcases with he|he
    · exact Or.inl he.1
    · exact Or.inr he.1
  have hc51 : thirdInlet Q 5=1 := by omega
  have hu_exact : tail2 (Q 6)=2*fourthInlet Q 3 := by omega
  have hlate :
      thirdOutlet Q 9=fourthInlet Q 3 ∧
      tail1 (Q 9)=12+4*fourthInlet Q 3 ∧
      tail1 (Q 10)=5+9*fourthInlet Q 3 := by
    rcases hcases with he|he <;> rcases he with ⟨huv,ha9,hz9,hz10⟩ <;> omega
  exact ⟨hc51,hu_exact,ha7,ha8,hlate.1,by omega,
    hlate.2.1,hlate.2.2,hx9,hx10,hx11⟩

theorem checked_left_root_eight_fifth_six_eighteen_late_ports
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (P0 : List Nat) (hroot : rowFn rows 0=P0++[18,6,0,8,6,2]) :
    thirdInlet (rowFn rows) 5=1 ∧
    tail2 (rowFn rows 6)=2*fourthInlet (rowFn rows) 3 ∧
    thirdOutlet (rowFn rows) 7=0 ∧ thirdOutlet (rowFn rows) 8=0 ∧
    thirdOutlet (rowFn rows) 9=fourthInlet (rowFn rows) 3 ∧
    tail2 (rowFn rows 8)=4+4*fourthInlet (rowFn rows) 3 ∧
    tail1 (rowFn rows 9)=12+4*fourthInlet (rowFn rows) 3 ∧
    tail1 (rowFn rows 10)=5+9*fourthInlet (rowFn rows) 3 ∧
    tail0 (rowFn rows 9)=16 ∧ tail0 (rowFn rows 10)=14 ∧
    tail0 (rowFn rows 11)=10 :=
  returning_left_root_eight_fifth_six_eighteen_late_ports (rowFn rows)
    (returning_left_of_checked 0 rows h) P0 hroot

#print axioms returning_left_root_eight_fifth_six_eighteen_late_ports
#print axioms checked_left_root_eight_fifth_six_eighteen_late_ports
end UniformCapLeftTailDynamics
