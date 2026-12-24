import P196.UniformCapLeftTailDynamics.RootEightOpeningBranchSeed
import P196.UniformCapLeftTailDynamics.RootEightOpeningBranchesArithmetic
import P196.UniformCapLeftTailDynamics.RootEightPhaseFourNine

/-! Same-return opening branches. The phase-four fourth-nine/inlet-one
condition remains an explicit hypothesis of the refined endpoint. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples OpeningSixthInternal OpeningThirdInternal
open RootEightOpeningBranches RootEightPhaseFiveArithmetic

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

private theorem phase4_second_form (w l z : Nat)
    (hw : w≤18) (hl : l≤1)
    (hz : z=(14+(w+l)/10)%10+(w+1)%10) :
    z=4+(w+l)/10+(w+1)%10 := by
  have hquot : (w+l)/10≤1 := by omega
  omega

/-- The root fifth is paired with its actual row-one prefix4 inlet;
the retained k is the actual row-three prefix3 inlet. -/
theorem returning_left_root_eight_opening_branches
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 : List Nat) (hroot : Q 0=P0++[8,6,2]) :
    Branch (tail4 (Q 0))
      (exitCarry (prefix4 (Q 1)) (tableFrame 1).lowIn)
      (exitCarry (prefix3 (Q 3)) (tableFrame 3).lowIn)
      (tail2 (Q 4)) (tail1 (Q 5)) := by
  have hd := returning_left_root_eight_opening_fourth_data Q h P0 hroot
  have hwidth := (returning_left_root_eight_shape Q h P0 hroot).1
  obtain ⟨_,_,_,_,hz3,hx3,_,hz4,hx4,_⟩ :=
    returning_left_root_eight_opening_seed Q h P0 hroot
  have hQ3 : 4≤(Q 3).length := by
    rw [returning_left_constant_width 0 Q h 3 (by decide)]
    omega
  have ht3 := returning_three_tail 0 Q h hwidth 3 (by decide)
  change ThreeTailStep false false 16 (tail3 (Q 3)) (tail2 (Q 3))
    (tail1 (Q 3)) (tail0 (Q 3))
    (exitCarry (prefix4 (Q 3)) (tableFrame 3).lowIn)
    (tail2 (Q 4)) (tail1 (Q 4)) (tail0 (Q 4)) at ht3
  rw [hz3,hx3] at ht3
  dsimp only [ThreeTailStep] at ht3
  rw [←prefix3_exit (Q 3) hQ3 (tableFrame 3).lowIn] at ht3
  rcases ht3 with ⟨_,_,_,hp3,hw4⟩
  change tail2 (Q 4)=
    (tail2 (Q 3)+exitCarry (prefix3 (Q 3)) (tableFrame 3).lowIn)%10+
    (tail2 (Q 3)+1)%10 at hw4
  dsimp only [TwoTailStep] at hp3
  rcases hp3 with ⟨_,_,_,_,hk3,_,_,_,_,_⟩
  have hp4 := returning_left_two_tail 0 Q h (by omega) 4 (by decide)
  change TwoTailStep true false 14 (tail1 (Q 4)) (tail0 (Q 4))
    (tail2 (Q 4)) (exitCarry (prefix3 (Q 4)) (tableFrame 4).lowIn)
    (tail1 (Q 5)) (tail0 (Q 5)) at hp4
  rw [hz4,hx4] at hp4
  dsimp only [TwoTailStep] at hp4
  rcases hp4 with ⟨_,_,_,hw4bound,hk4,_,_,_,_,hz5eq⟩
  change tail1 (Q 5)=
    (14+(tail2 (Q 4)+exitCarry (prefix3 (Q 4)) (tableFrame 4).lowIn)/10)%10+
    (tail2 (Q 4)+1)%10 at hz5eq
  have hz5 := phase4_second_form _ _ _ hw4bound hk4 hz5eq
  have ht := (returning_phase4_fourteen_phase5 Q h (by omega) hz4 hx4).2
  simp only [PhaseFiveTuple,List.mem_cons,List.mem_nil_iff,or_false,
    Prod.mk.injEq] at ht
  have hzlo : 9≤tail1 (Q 5) := by omega
  have hzhi : tail1 (Q 5)≤12 := by omega
  exact opening_branch (tail4 (Q 0))
    (exitCarry (prefix4 (Q 1)) (tableFrame 1).lowIn)
    (exitCarry (prefix4 (Q 2)) (tableFrame 2).lowIn)
    (exitCarry (prefix3 (Q 3)) (tableFrame 3).lowIn)
    (exitCarry (prefix3 (Q 4)) (tableFrame 4).lowIn)
    (tail3 (Q 2)) (tail2 (Q 3)) (tail2 (Q 4)) (tail1 (Q 5))
    hd.root_bound hd.second_inlet_bound hk3 hk4 hd.pair
    hd.second_fourth hd.third_third hw4 hz5 hzlo hzhi

/-- This refinement is conditional on two genuine phase-four fields.
It does not assert that the opening pair alone forces those fields. -/
theorem returning_left_root_eight_opening_nine_branches
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 : List Nat) (hroot : Q 0=P0++[8,6,2])
    (hv4 : tail3 (Q 4)=9)
    (hb4 : exitCarry (prefix4 (Q 4)) (tableFrame 4).lowIn=1) :
    NineBranch (tail4 (Q 0))
      (exitCarry (prefix4 (Q 1)) (tableFrame 1).lowIn)
      (exitCarry (prefix3 (Q 3)) (tableFrame 3).lowIn)
      (tail2 (Q 4)) := by
  have hbranch := returning_left_root_eight_opening_branches Q h P0 hroot
  have hwidth := (returning_left_root_eight_shape Q h P0 hroot).1
  obtain ⟨_,_,_,_,_,_,_,hz4,hx4,_⟩ :=
    returning_left_root_eight_opening_seed Q h P0 hroot
  have hQ4 : 4≤(Q 4).length := by
    rw [returning_left_constant_width 0 Q h 4 (by decide)]
    omega
  have hs4 := split_four (Q 4) hQ4
  rw [hv4,hz4,hx4] at hs4
  have hin : exitCarry (prefix4 (Q 4)) 0=1 := hb4
  have hcut : tail2 (Q 4)≤8 → tail2 (Q 4)=5 ∨ tail2 (Q 4)=7 := by
    intro hw
    exact returning_phase4_nine_low_third_domain Q h hwidth
      (prefix4 (Q 4)) (tail2 (Q 4)) hw hin hs4
  have hp3 := returning_left_two_tail 0 Q h (by omega) 3 (by decide)
  have hk3 : exitCarry (prefix3 (Q 3)) (tableFrame 3).lowIn≤1 :=
    hp3.2.2.2.2.1
  exact opening_nine_branch _ _ _ _ _ hk3 hbranch hcut

#print axioms returning_left_root_eight_opening_branches
#print axioms returning_left_root_eight_opening_nine_branches
end UniformCapLeftTailDynamics
