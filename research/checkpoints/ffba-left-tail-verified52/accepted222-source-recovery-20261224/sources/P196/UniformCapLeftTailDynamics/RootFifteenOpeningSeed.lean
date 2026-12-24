import P196.UniformCapLeftTailDynamics.RootFifteenShapeArithmetic
import P196.UniformCapLeftTailDynamics.RootFifteenClosing
import P196.UniformCapLeftTailDynamics.RootFifteenOpening
import P196.UniformCapLeftTailDynamics.RootFifteenQFiveInlet
import P196.UniformCapLeftTailDynamics.RootFifteenQFive
import P196.UniformCapLeftTailDynamics.OpeningFifth

/-! A direct actual opening seed for root-third fifteen.
The same returning family and its actual prefix exits are retained.
This module factors the opening portion of the earlier source-only
RootFifteenShape draft, without importing that pending module or any
backward or finite-width classification. All reused premises come from
the actual family. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples OpeningSixthInternal OpeningThirdInternal
open RootFifteenShapeInternal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The actual row-one fourth coefficient is nine, with actual preceding
prefix exit one. The q=5 alternative uses its own forced zero inlet and
is excluded before the q=6 inlet theorem is applied. -/
theorem returning_left_root_fifteen_phase1_seed
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 : List Nat) (hroot : Q 0=P0++[15,6,2]) :
    tail3 (Q 1)=9 ∧ tail2 (Q 1)=6 ∧ tail1 (Q 1)=12 ∧ tail0 (Q 1)=8 ∧
      exitCarry (prefix4 (Q 1)) (tableFrame 1).lowIn=1 := by
  have hwidth := returning_left_root_fifteen_width_five Q h P0 hroot
  have hwidth4 : 4≤(Q 0).length := Nat.le_trans (by decide : 4≤5) hwidth
  have hw1 : 5≤(Q 1).length := by
    rw [returning_left_constant_width 0 Q h 1 (by decide)]
    exact hwidth
  have hw14 : 4≤(Q 1).length := Nat.le_trans (by decide : 4≤5) hw1
  let n0 := tail4 (Q 0)
  let v0 := tail3 (Q 0)
  let a0 := exitCarry (prefix5 (Q 0)) (tableFrame 0).lowIn
  let b0 := exitCarry (prefix4 (Q 0)) (tableFrame 0).lowIn
  let q := tail2 (Q 1)
  let v1 := tail3 (Q 1)
  let b1 := exitCarry (prefix4 (Q 1)) (tableFrame 1).lowIn
  have ht0 := opening_append_tails P0 15 6 2
  have hw0 : tail2 (Q 0)=15 := by rw [hroot]; exact ht0.2.1
  have hz0 : tail1 (Q 0)=6 := by rw [hroot]; exact ht0.2.2.1
  have hx0 : tail0 (Q 0)=2 := by rw [hroot]; exact ht0.2.2.2
  have hf0 := returning_four_tail 0 Q h hwidth 0 (by decide)
  change FourTailStep true false 2 n0 v0
    (tail2 (Q 0)) (tail1 (Q 0)) (tail0 (Q 0)) a0
    v1 q (tail1 (Q 1)) (tail0 (Q 1)) at hf0
  rw [hw0,hz0,hx0] at hf0
  dsimp only [FourTailStep] at hf0
  rcases hf0 with ⟨hn0,ha0,_,ht,hv1⟩
  rw [←prefix4_exit (Q 0) hwidth (tableFrame 0).lowIn] at ht hv1
  change ThreeTailStep true false 2 v0 15 6 2 b0 q
    (tail1 (Q 1)) (tail0 (Q 1)) at ht
  change v1=(v0+b0)%10+(n0+(v0+1)/10)%10 at hv1
  obtain ⟨hv0B,hb0,hz1,hx1,hq,hq5,hq16⟩ :=
    opening_triple v0 b0 q (tail1 (Q 1)) (tail0 (Q 1)) ht
  have hc := returning_left_root_fifteen_closing_data Q h P0 hroot
  have hv0pos : 1≤v0 := hc.2.2.2
  have hs1 : Q 1=prefix3 (Q 1)++[q,12,8] := by
    have hs := opening_split_three (Q 1) (Nat.le_trans (by decide : 3≤5) hw1)
    rw [hz1,hx1] at hs
    exact hs
  have hcases := returning_phase1_third_five_or_six
    Q h hwidth4 (prefix3 (Q 1)) q hs1 hq5 hq16
  obtain ⟨hv09,hqcarry⟩ := fourth_nine v0 b0 q hv0pos hv0B hb0 hq hcases
  have ht1 := returning_three_tail 0 Q h hwidth 1 (by decide)
  change ThreeTailStep false false 4 v1 q (tail1 (Q 1)) (tail0 (Q 1)) b1
    (tail2 (Q 2)) (tail1 (Q 2)) (tail0 (Q 2)) at ht1
  have hb1 : b1≤1 := ht1.2.1
  have hn5 : q≠5 := by
    intro he
    have hrow5 : Q 1=prefix3 (Q 1)++[5,12,8] := by
      simpa only [he] using hs1
    have hk1 := returning_phase1_five_inlet_zero
      Q h hwidth4 (prefix3 (Q 1)) hrow5
    have hb00 : b0=0 :=
      Nat.add_left_cancel (show 5+b0=5+0 by simpa only [he] using hqcarry.symm)
    have hout := hv1
    rw [hv09,hb00] at hout
    change v1=9+(n0+1)%10 at hout
    have hin : (v1+b1)/10=0 := by
      change (tail3 (Q 1)+exitCarry (prefix4 (Q 1)) (tableFrame 1).lowIn)/10=0
      rw [←prefix3_exit (Q 1) hw14 (tableFrame 1).lowIn]
      exact hk1
    obtain ⟨hv19,hb10⟩ := low_branch n0 v1 b1 hout hin
    exact returning_phase1_nine_five_rejected Q h hwidth hv19 he hz1 hx1 hb10
  have hq6 : q=6 := hcases.resolve_left hn5
  have hrow6 : Q 1=prefix3 (Q 1)++[6,12,8] := by
    simpa only [hq6] using hs1
  have hk1 := returning_left_opening_third_inlet_one
    Q h hwidth4 (prefix3 (Q 1)) hrow6
  have hb01 : b0=1 :=
    Nat.add_left_cancel (show 5+b0=5+1 by simpa only [hq6] using hqcarry.symm)
  have hout := hv1
  rw [hv09,hb01] at hout
  change v1=0+(n0+1)%10 at hout
  rw [Nat.zero_add] at hout
  have hin1 : (v1+b1)/10=1 := by
    change (tail3 (Q 1)+exitCarry (prefix4 (Q 1)) (tableFrame 1).lowIn)/10=1
    rw [←prefix3_exit (Q 1) hw14 (tableFrame 1).lowIn]
    exact hk1
  have hin0 : (n0+a0)/10=1 := by
    change (tail4 (Q 0)+exitCarry (prefix5 (Q 0)) (tableFrame 0).lowIn)/10=1
    rw [←prefix4_exit (Q 0) hwidth (tableFrame 0).lowIn]
    exact hb01
  obtain ⟨_,hv19,hb11⟩ := high_branch n0 a0 v1 b1 hn0 ha0 hb1 hin0 hout hin1
  exact ⟨hv19,hq6,hz1,hx1,hb11⟩

/-- Every actual root ending [15,6,2] reaches the common row-two suffix.
The fifth coefficient and its earlier prefix remain the actual cells of
Q 2; no replacement root or independent returning family is introduced. -/
theorem returning_left_root_fifteen_common_phase2
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 : List Nat) (hroot : Q 0=P0++[15,6,2]) :
    ∃ P : List Nat, ∃ n : Nat, Q 2=P++[n,9,14,4,17] := by
  have hwidth := returning_left_root_fifteen_width_five Q h P0 hroot
  have hw1 : 5≤(Q 1).length := by
    rw [returning_left_constant_width 0 Q h 1 (by decide)]
    exact hwidth
  have hw2 : 5≤(Q 2).length := by
    rw [returning_left_constant_width 0 Q h 2 (by decide)]
    exact hwidth
  obtain ⟨hv1,hw1tail,hz1,hx1,hb1⟩ :=
    returning_left_root_fifteen_phase1_seed Q h P0 hroot
  have hf1 := returning_four_tail 0 Q h hwidth 1 (by decide)
  change FourTailStep false false 4
    (tail4 (Q 1)) (tail3 (Q 1)) (tail2 (Q 1))
    (tail1 (Q 1)) (tail0 (Q 1))
    (exitCarry (prefix5 (Q 1)) (tableFrame 1).lowIn)
    (tail3 (Q 2)) (tail2 (Q 2)) (tail1 (Q 2)) (tail0 (Q 2)) at hf1
  rw [hv1,hw1tail,hz1,hx1] at hf1
  dsimp only [FourTailStep] at hf1
  rcases hf1 with ⟨_,_,_,ht1,hv2⟩
  rw [←prefix4_exit (Q 1) hw1 (tableFrame 1).lowIn,hb1] at ht1 hv2
  change tail3 (Q 2)=9 at hv2
  dsimp only [ThreeTailStep] at ht1
  rcases ht1 with ⟨_,_,_,hp1,hw2tail⟩
  change tail2 (Q 2)=14 at hw2tail
  dsimp only [TwoTailStep] at hp1
  rcases hp1 with ⟨_,_,_,_,_,_,_,_,hx2,hz2⟩
  have hx2' := hx2 rfl
  change tail0 (Q 2)=17 at hx2'
  change tail1 (Q 2)=4 at hz2
  have hs := split_five (Q 2) hw2
  rw [hv2,hw2tail,hz2,hx2'] at hs
  exact ⟨prefix5 (Q 2),tail4 (Q 2),hs⟩

#print axioms returning_left_root_fifteen_phase1_seed
#print axioms returning_left_root_fifteen_common_phase2
end UniformCapLeftTailDynamics
